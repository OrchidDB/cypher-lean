/-!
# POSIX File Page I/O, Durability, and TCP Socket FFI

Auditable Lean 4 FFI bindings to `c/posix_net_fs.c` providing:
- Real POSIX `open`/`close`/`fstat`/`pread`/`pwrite`/`fsync`/directory `fsync`/`kill`
- Real POSIX TCP sockets (`SO_REUSEADDR`, `TCP_NODELAY`, `SO_NOSIGPIPE`/`MSG_NOSIGNAL`)
  with 4-byte little-endian length-prefixed framing.
-/

namespace CypherLean.Distributed.Posix

/-! ## POSIX File Page I/O & Durability -/

/-- Open or create a file for read/write (`O_RDWR | O_CREAT`, mode `0644`). -/
@[extern "cl_posix_open_rw"]
opaque openRW (path : @& String) : IO UInt32

/-- Close a POSIX file descriptor. -/
@[extern "cl_posix_close"]
opaque close (fd : UInt32) : IO Unit

/-- Return the current byte size of an open file descriptor via `fstat`. -/
@[extern "cl_posix_file_size"]
opaque fileSize (fd : UInt32) : IO UInt64

/-- Write all bytes of `buf` at `offset` using a full `pwrite` loop. -/
@[extern "cl_posix_pwrite"]
opaque pwrite (fd : UInt32) (offset : UInt64) (buf : @& ByteArray) : IO Unit

/-- Read up to `len` bytes starting at `offset` using a full `pread` loop. -/
@[extern "cl_posix_pread"]
opaque pread (fd : UInt32) (offset : UInt64) (len : UInt64) : IO ByteArray

/-- Flush file data and metadata to durable storage via `fsync`. -/
@[extern "cl_posix_fsync"]
opaque fsync (fd : UInt32) : IO Unit

/-- Flush directory entries to durable storage by opening `dirPath` and calling `fsync`. -/
@[extern "cl_posix_fsync_dir"]
opaque fsyncDir (dirPath : @& String) : IO Unit

/-- Send a POSIX signal (e.g., `9` for `SIGKILL`) to process `pid`. -/
@[extern "cl_posix_kill"]
opaque kill (pid : UInt32) (sig : UInt32) : IO Unit

/-! ## POSIX TCP Sockets (Length-Prefixed Framing) -/

/-- Bind `127.0.0.1:port` with `SO_REUSEADDR` and `listen(..., 128)`. -/
@[extern "cl_tcp_listen"]
opaque tcpListen (port : UInt32) : IO UInt32

/-- Accept a client connection and enable `TCP_NODELAY`. -/
@[extern "cl_tcp_accept"]
opaque tcpAccept (listenFd : UInt32) : IO UInt32

/-- Connect to `host:port` (with brief `ECONNREFUSED` retry) and enable `TCP_NODELAY`. -/
@[extern "cl_tcp_connect"]
opaque tcpConnect (host : @& String) (port : UInt32) : IO UInt32

/-- Send a 4-byte little-endian length prefix followed by `payload` bytes. -/
@[extern "cl_tcp_send_frame"]
opaque tcpSendFrame (fd : UInt32) (payload : @& ByteArray) : IO Unit

/-- Receive a length-prefixed frame; returns `none` on clean EOF before the header. -/
@[extern "cl_tcp_recv_frame"]
opaque tcpRecvFrame (fd : UInt32) : IO (Option ByteArray)

/-- Close a TCP socket descriptor. -/
@[extern "cl_tcp_close"]
opaque tcpClose (fd : UInt32) : IO Unit

end CypherLean.Distributed.Posix
