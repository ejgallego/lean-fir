/*
 * Native counterpart of resident-panic-source-client.mjs. Calls one function
 * of SourcePanicFixture, compiled by Lean and linked with Lean's runtime, and
 * prints what the call left behind. The runtime writes the panic messages to
 * stderr. Usage: panic-source-native FUNCTION ARGUMENT...
 */
#include <lean/lean.h>

/* Lean's bundled clang has no libc headers. */
extern int printf(char const *, ...);
extern int strcmp(char const *, char const *);
extern int atoi(char const *);

extern void lean_initialize_runtime_module(void);
extern void lean_io_mark_end_initialization(void);
extern lean_object * initialize_Fir_Fir_Wasm_Emit_SourcePanicFixture(uint8_t builtin);

extern lean_object * fir_panic_core(lean_object *, lean_object *, lean_object *);
extern uint32_t fir_panic_immediate(uint32_t);
extern lean_object * fir_panic_heap(lean_object *, uint32_t);
extern lean_object * fir_panic_update(lean_object *);
extern uint32_t fir_panic_several(uint32_t);
extern uint32_t fir_panic_repeated(uint32_t);

static int is(char const * left, char const * right) { return strcmp(left, right) == 0; }

/* The same texts as `messages` in the client, which has the byte counts. */
static lean_object * text(char const * name) {
    if (is(name, "empty")) return lean_mk_string_from_bytes("", 0);
    if (is(name, "unicode")) return lean_mk_string_from_bytes("\xce\xbb \xe2\x86\x92 \xf0\x9f\x98\x80", 11);
    if (is(name, "nul")) return lean_mk_string_from_bytes("a\0b\0", 4);
    return lean_mk_string_from_bytes("message", 7);
}

static void print_text(lean_object * string) {
    char const * bytes = lean_string_cstr(string);
    for (size_t i = 0; i + 1 < lean_string_size(string); i++) printf("%02x", (uint8_t)bytes[i]);
}

/* core DEFAULT TEXT OWNERSHIP. Ownership adds references held by this caller. */
static void core(char const * default_kind, char const * name, char const * ownership) {
    lean_object * message = text(name);
    if (is(ownership, "shared")) lean_inc(message);
    if (is(ownership, "persistent")) lean_mark_persistent(message);
    lean_object * fallback;
    if (is(default_kind, "immediate")) {
        fallback = lean_box(7);
    } else if (is(default_kind, "message")) {
        fallback = message;
        lean_inc(fallback);
    } else {
        fallback = lean_mk_string("fallback");
        lean_inc(fallback); /* still ours after the call */
    }
    lean_object * result = fir_panic_core(lean_box(0), fallback, message);
    printf("%d %d", result == fallback,
        lean_is_scalar(result) ? (int)lean_unbox(result) : result->m_rc);
    if (is(ownership, "unique")) printf(" -"); /* freed, unless it is the result */
    else printf(" %d", message->m_rc);
}

int main(int argc, char ** argv) {
    lean_initialize_runtime_module();
    lean_object * initialized = initialize_Fir_Fir_Wasm_Emit_SourcePanicFixture(1);
    if (!lean_io_result_is_ok(initialized) || argc < 3) return 1;
    lean_dec_ref(initialized);
    lean_io_mark_end_initialization();
    if (is(argv[1], "core") && argc == 5) core(argv[2], argv[3], argv[4]);
    else if (is(argv[1], "immediate")) printf("%u", fir_panic_immediate(atoi(argv[2])));
    else if (is(argv[1], "heap")) print_text(fir_panic_heap(lean_mk_string("fallback"), atoi(argv[2])));
    else if (is(argv[1], "update")) print_text(fir_panic_update(text(argv[2])));
    else if (is(argv[1], "several")) printf("%u", fir_panic_several(atoi(argv[2])));
    else if (is(argv[1], "repeated")) printf("%u", fir_panic_repeated(atoi(argv[2])));
    else return 1;
    return 0;
}
