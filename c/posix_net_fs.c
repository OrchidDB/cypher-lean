#include <lean/lean.h>

#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <netdb.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <unistd.h>

static lean_obj_res cl_make_errno_error(const char *fn, int errnum) {
    char buf[256];
    snprintf(buf, sizeof(buf), "%s: %s (errno=%d)", fn, strerror(errnum), errnum);
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(buf)));
}

static lean_obj_res cl_make_msg_error(const char *fn, const char *msg) {
    char buf[256];
    snprintf(buf, sizeof(buf), "%s: %s", fn, msg);
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(buf)));
}

static void cl_configure_tcp_socket(int fd) {
    int one = 1;
    (void)setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof(one));
#ifdef SO_NOSIGPIPE
    (void)setsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, &one, sizeof(one));
#endif
}

/* =========================================================================
 * POSIX File Page I/O & Durability
 * ========================================================================= */

LEAN_EXPORT lean_obj_res cl_posix_open_rw(b_lean_obj_arg path, lean_obj_arg w) {
    (void)w;
    const char *cpath = lean_string_cstr(path);
    int fd;
    do {
        fd = open(cpath, O_RDWR | O_CREAT, 0644);
    } while (fd < 0 && errno == EINTR);
    if (fd < 0) {
        return cl_make_errno_error("cl_posix_open_rw", errno);
    }
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)fd));
}

LEAN_EXPORT lean_obj_res cl_posix_close(uint32_t fd, lean_obj_arg w) {
    (void)w;
    int rc = close((int)fd);
    if (rc < 0 && errno != EINTR) {
        return cl_make_errno_error("cl_posix_close", errno);
    }
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res cl_posix_file_size(uint32_t fd, lean_obj_arg w) {
    (void)w;
    struct stat st;
    if (fstat((int)fd, &st) < 0) {
        return cl_make_errno_error("cl_posix_file_size", errno);
    }
    return lean_io_result_mk_ok(lean_box_uint64((uint64_t)st.st_size));
}

LEAN_EXPORT lean_obj_res cl_posix_pwrite(uint32_t fd, uint64_t offset, b_lean_obj_arg buf, lean_obj_arg w) {
    (void)w;
    size_t len = lean_sarray_size(buf);
    const uint8_t *data = lean_sarray_cptr(buf);
    size_t written = 0;
    while (written < len) {
        ssize_t n;
        do {
            n = pwrite((int)fd, data + written, len - written, (off_t)(offset + written));
        } while (n < 0 && errno == EINTR);
        if (n < 0) {
            return cl_make_errno_error("cl_posix_pwrite", errno);
        }
        if (n == 0) {
            return cl_make_msg_error("cl_posix_pwrite", "short write (0 bytes written)");
        }
        written += (size_t)n;
    }
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res cl_posix_pread(uint32_t fd, uint64_t offset, uint64_t len, lean_obj_arg w) {
    (void)w;
    size_t req = (size_t)len;
    lean_object *arr = lean_alloc_sarray(1, req, req);
    uint8_t *data = lean_sarray_cptr(arr);
    size_t total = 0;
    while (total < req) {
        ssize_t n;
        do {
            n = pread((int)fd, data + total, req - total, (off_t)(offset + total));
        } while (n < 0 && errno == EINTR);
        if (n < 0) {
            int err = errno;
            lean_dec_ref(arr);
            return cl_make_errno_error("cl_posix_pread", err);
        }
        if (n == 0) {
            break;
        }
        total += (size_t)n;
    }
    lean_sarray_set_size(arr, total);
    return lean_io_result_mk_ok(arr);
}

LEAN_EXPORT lean_obj_res cl_posix_fsync(uint32_t fd, lean_obj_arg w) {
    (void)w;
    int rc;
    do {
        rc = fsync((int)fd);
    } while (rc < 0 && errno == EINTR);
    if (rc < 0) {
        return cl_make_errno_error("cl_posix_fsync", errno);
    }
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res cl_posix_fsync_dir(b_lean_obj_arg dirPath, lean_obj_arg w) {
    (void)w;
    const char *cpath = lean_string_cstr(dirPath);
    int fd;
    do {
        fd = open(cpath, O_RDONLY);
    } while (fd < 0 && errno == EINTR);
    if (fd < 0) {
        return cl_make_errno_error("cl_posix_fsync_dir", errno);
    }
    int rc;
    do {
        rc = fsync(fd);
    } while (rc < 0 && errno == EINTR);
    int saved_errno = (rc < 0) ? errno : 0;
    (void)close(fd);
    if (rc < 0) {
        return cl_make_errno_error("cl_posix_fsync_dir", saved_errno);
    }
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res cl_posix_kill(uint32_t pid, uint32_t sig, lean_obj_arg w) {
    (void)w;
    if (kill((pid_t)pid, (int)sig) < 0) {
        return cl_make_errno_error("cl_posix_kill", errno);
    }
    return lean_io_result_mk_ok(lean_box(0));
}

/* =========================================================================
 * POSIX TCP Sockets (Length-Prefixed Framing)
 * ========================================================================= */

LEAN_EXPORT lean_obj_res cl_tcp_listen(uint32_t port, lean_obj_arg w) {
    (void)w;
    int fd = socket(AF_INET, SOCK_STREAM, 0);
    if (fd < 0) {
        return cl_make_errno_error("cl_tcp_listen", errno);
    }
    int one = 1;
    if (setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one)) < 0) {
        int err = errno;
        (void)close(fd);
        return cl_make_errno_error("cl_tcp_listen", err);
    }

    struct sockaddr_in addr;
    memset(&addr, 0, sizeof(addr));
    addr.sin_family = AF_INET;
    addr.sin_port = htons((uint16_t)port);
    addr.sin_addr.s_addr = htonl(INADDR_LOOPBACK);

    if (bind(fd, (struct sockaddr *)&addr, sizeof(addr)) < 0) {
        int err = errno;
        (void)close(fd);
        return cl_make_errno_error("cl_tcp_listen", err);
    }
    if (listen(fd, 128) < 0) {
        int err = errno;
        (void)close(fd);
        return cl_make_errno_error("cl_tcp_listen", err);
    }
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)fd));
}

LEAN_EXPORT lean_obj_res cl_tcp_accept(uint32_t listenFd, lean_obj_arg w) {
    (void)w;
    int cfd;
    do {
        cfd = accept((int)listenFd, NULL, NULL);
    } while (cfd < 0 && errno == EINTR);
    if (cfd < 0) {
        return cl_make_errno_error("cl_tcp_accept", errno);
    }
    cl_configure_tcp_socket(cfd);
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)cfd));
}

LEAN_EXPORT lean_obj_res cl_tcp_connect(b_lean_obj_arg host, uint32_t port, lean_obj_arg w) {
    (void)w;
    const char *chost = lean_string_cstr(host);

    struct sockaddr_in addr;
    memset(&addr, 0, sizeof(addr));
    addr.sin_family = AF_INET;
    addr.sin_port = htons((uint16_t)port);

    if (inet_pton(AF_INET, chost, &addr.sin_addr) != 1) {
        struct addrinfo hints;
        struct addrinfo *res = NULL;
        memset(&hints, 0, sizeof(hints));
        hints.ai_family = AF_INET;
        hints.ai_socktype = SOCK_STREAM;
        int gai = getaddrinfo(chost, NULL, &hints, &res);
        if (gai != 0 || res == NULL) {
            return cl_make_msg_error("cl_tcp_connect", gai_strerror(gai));
        }
        addr.sin_addr = ((struct sockaddr_in *)res->ai_addr)->sin_addr;
        freeaddrinfo(res);
    }

    int last_err = ECONNREFUSED;
    for (int attempt = 0; attempt < 20; attempt++) {
        int fd = socket(AF_INET, SOCK_STREAM, 0);
        if (fd < 0) {
            return cl_make_errno_error("cl_tcp_connect", errno);
        }
        int rc;
        do {
            rc = connect(fd, (struct sockaddr *)&addr, sizeof(addr));
        } while (rc < 0 && errno == EINTR);
        if (rc == 0) {
            cl_configure_tcp_socket(fd);
            return lean_io_result_mk_ok(lean_box_uint32((uint32_t)fd));
        }
        last_err = errno;
        (void)close(fd);
        if (last_err != ECONNREFUSED) {
            break;
        }
        usleep(25000);
    }
    return cl_make_errno_error("cl_tcp_connect", last_err);
}

static int cl_send_all(int fd, const uint8_t *buf, size_t len, int *err_out) {
    int flags = 0;
#ifdef MSG_NOSIGNAL
    flags = MSG_NOSIGNAL;
#endif
    size_t sent = 0;
    while (sent < len) {
        ssize_t n;
        do {
            n = send(fd, buf + sent, len - sent, flags);
        } while (n < 0 && errno == EINTR);
        if (n < 0) {
            *err_out = errno;
            return -1;
        }
        if (n == 0) {
            *err_out = EPIPE;
            return -1;
        }
        sent += (size_t)n;
    }
    return 0;
}

LEAN_EXPORT lean_obj_res cl_tcp_send_frame(uint32_t fd, b_lean_obj_arg payload, lean_obj_arg w) {
    (void)w;
    size_t len = lean_sarray_size(payload);
    if (len > UINT32_MAX) {
        return cl_make_msg_error("cl_tcp_send_frame", "payload exceeds uint32_t max length");
    }
    uint32_t ulen = (uint32_t)len;
    uint8_t hdr[4];
    hdr[0] = (uint8_t)(ulen & 0xFFu);
    hdr[1] = (uint8_t)((ulen >> 8) & 0xFFu);
    hdr[2] = (uint8_t)((ulen >> 16) & 0xFFu);
    hdr[3] = (uint8_t)((ulen >> 24) & 0xFFu);

    int err = 0;
    if (cl_send_all((int)fd, hdr, sizeof(hdr), &err) < 0) {
        return cl_make_errno_error("cl_tcp_send_frame", err);
    }
    if (len > 0) {
        const uint8_t *data = lean_sarray_cptr(payload);
        if (cl_send_all((int)fd, data, len, &err) < 0) {
            return cl_make_errno_error("cl_tcp_send_frame", err);
        }
    }
    return lean_io_result_mk_ok(lean_box(0));
}

/* Returns: 1 = full read, 0 = clean EOF at byte 0, -1 = error (err_out set), -2 = truncated EOF */
static int cl_recv_exact(int fd, uint8_t *buf, size_t len, int allow_clean_eof, int *err_out) {
    size_t got = 0;
    while (got < len) {
        ssize_t n;
        do {
            n = recv(fd, buf + got, len - got, 0);
        } while (n < 0 && errno == EINTR);
        if (n < 0) {
            *err_out = errno;
            return -1;
        }
        if (n == 0) {
            if (got == 0 && allow_clean_eof) {
                return 0;
            }
            return -2;
        }
        got += (size_t)n;
    }
    return 1;
}

LEAN_EXPORT lean_obj_res cl_tcp_recv_frame(uint32_t fd, lean_obj_arg w) {
    (void)w;
    uint8_t hdr[4];
    int err = 0;
    int hrc = cl_recv_exact((int)fd, hdr, sizeof(hdr), 1, &err);
    if (hrc == 0) {
        /* Clean EOF: Option.none */
        return lean_io_result_mk_ok(lean_box(0));
    }
    if (hrc == -1) {
        return cl_make_errno_error("cl_tcp_recv_frame", err);
    }
    if (hrc == -2) {
        return cl_make_msg_error("cl_tcp_recv_frame", "unexpected EOF in frame header");
    }

    uint32_t ulen = ((uint32_t)hdr[0])
                  | ((uint32_t)hdr[1] << 8)
                  | ((uint32_t)hdr[2] << 16)
                  | ((uint32_t)hdr[3] << 24);
    size_t len = (size_t)ulen;

    lean_object *arr = lean_alloc_sarray(1, len, len);
    if (len > 0) {
        uint8_t *data = lean_sarray_cptr(arr);
        int prc = cl_recv_exact((int)fd, data, len, 0, &err);
        if (prc == -1) {
            lean_dec_ref(arr);
            return cl_make_errno_error("cl_tcp_recv_frame", err);
        }
        if (prc != 1) {
            lean_dec_ref(arr);
            return cl_make_msg_error("cl_tcp_recv_frame", "unexpected EOF in frame payload");
        }
    }

    lean_object *opt = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(opt, 0, arr);
    return lean_io_result_mk_ok(opt);
}

LEAN_EXPORT lean_obj_res cl_tcp_close(uint32_t fd, lean_obj_arg w) {
    (void)w;
    int rc = close((int)fd);
    if (rc < 0 && errno != EINTR) {
        return cl_make_errno_error("cl_tcp_close", errno);
    }
    return lean_io_result_mk_ok(lean_box(0));
}
