#include <lean/lean.h>
#include <stdlib.h>
#include <string.h>

extern void lean_initialize_runtime_module(void);
extern lean_object *initialize_CypherLean_FFI(uint8_t, lean_object *);
extern lean_object *orchid_lean_compile(lean_object *);
extern lean_object *orchid_lean_compile_cypher(lean_object *);
extern lean_object *orchid_lean_spec(lean_object *);

int orchid_runtime_init(void) {
    lean_initialize_runtime_module();
    lean_object *res = initialize_CypherLean_FFI(1, lean_io_mk_world());
    int success = lean_io_result_is_ok(res);
    lean_dec(res);
    lean_io_mark_end_initialization();
    return success;
}

char *orchid_compile_text(const char *text) {
    lean_object *out = orchid_lean_compile(lean_mk_string(text));
    char *copy = strdup(lean_string_cstr(out));
    lean_dec(out);
    return copy;
}
char *orchid_compile_cypher_text(const char *text) {
    lean_object *out = orchid_lean_compile_cypher(lean_mk_string(text));
    char *copy = strdup(lean_string_cstr(out));
    lean_dec(out);
    return copy;
}
char *orchid_spec_text(const char *text) {
    lean_object *out = orchid_lean_spec(lean_mk_string(text));
    char *copy = strdup(lean_string_cstr(out));
    lean_dec(out);
    return copy;
}
void orchid_release_text(char *text) { free(text); }
