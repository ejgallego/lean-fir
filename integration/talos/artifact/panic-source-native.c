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
extern int dprintf(int, char const *, ...);
extern void exit(int);

extern void lean_initialize_runtime_module(void);
extern void lean_io_mark_end_initialization(void);
extern lean_object * initialize_Fir_Fir_Wasm_Emit_SourcePanicFixture(uint8_t builtin);

extern lean_object * fir_panic_core(lean_object *, lean_object *, lean_object *);
extern uint32_t fir_panic_immediate(uint32_t);
extern lean_object * fir_panic_heap(lean_object *, uint32_t);
extern lean_object * fir_panic_update(lean_object *);
extern uint32_t fir_panic_several(uint32_t);
extern uint32_t fir_panic_repeated(uint32_t);
extern lean_object * fir_panic_array_get(lean_object *, lean_object *, lean_object *, lean_object *);
extern uint32_t fir_panic_array_read(lean_object *, lean_object *, lean_object *);
extern uint32_t fir_panic_array_sum(uint32_t);
extern lean_object * fir_panic_array_set(lean_object *, lean_object *, lean_object *, lean_object *);
extern uint32_t fir_panic_array_fill(uint32_t);
extern lean_object * fir_panic_array_mixed(lean_object *, lean_object *);

extern lean_object * fir_panic_host_alternate(lean_object *, lean_object *, uint32_t);
extern uint32_t fir_panic_host_bursts(uint32_t, uint32_t);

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

#define MAX_SIZE 3
static lean_object * elements[MAX_SIZE];

/* Element, default or new value: "" would be too short to tell them apart. */
static lean_object * item(char const * kind, int position) {
    static char const * const texts[] = {"zero", "first", "second", "fallback", "value"};
    if (is(kind, "immediate")) return lean_box(20 + position);
    lean_object * string = lean_mk_string(texts[position]);
    lean_inc(string); /* still ours after the call */
    return string;
}

/* An array that the callee consumes; `shared` keeps one more reference. */
static lean_object * array(char const * kind, int size, char const * ownership) {
    lean_object * values = lean_mk_empty_array_with_capacity(lean_box(size));
    for (int i = 0; i < size; i++) {
        elements[i] = item(kind, i);
        values = lean_array_push(values, elements[i]);
    }
    if (is(ownership, "shared")) lean_inc(values);
    if (is(ownership, "persistent")) lean_mark_persistent(values);
    return values;
}

static int references(lean_object * object) {
    return lean_is_scalar(object) ? -1 : object->m_rc;
}

static void print_item(lean_object * object) {
    if (lean_is_scalar(object)) printf("%d", (int)lean_unbox(object));
    else print_text(object);
    printf(":%d ", references(object));
}

/* A freed unique array is not inspected. */
static void print_rest(int size, lean_object * index, lean_object * values, char const * ownership) {
    for (int i = 0; i < size; i++) print_item(elements[i]);
    printf("%d", lean_is_scalar(index) || index->m_rc == 1);
    if (is(ownership, "unique")) printf(" -");
    else printf(" %d", values->m_rc);
}

/* An index that the callee consumes; a heap Nat keeps one more reference. */
static lean_object * natural(char const * digits) {
    lean_object * index = lean_cstr_to_nat(digits);
    lean_inc(index);
    return index;
}

/* arrayGet|arrayRead KIND SIZE INDEX OWNERSHIP */
static void array_get(int owned, char const * kind, int size, char const * digits, char const * ownership) {
    lean_object * values = array(kind, size, ownership);
    lean_object * index = natural(digits);
    lean_object * fallback = item(kind, 3);
    if (owned) print_item(fir_panic_array_get(lean_box(0), fallback, values, index));
    else printf("%u ", fir_panic_array_read(fallback, values, index));
    print_item(fallback);
    print_rest(size, index, values, ownership);
}

/* arraySet KIND SIZE INDEX OWNERSHIP */
static void array_set(char const * kind, int size, char const * digits, char const * ownership) {
    lean_object * values = array(kind, size, ownership);
    lean_object * index = natural(digits);
    lean_object * value = item(kind, 4);
    lean_object * result = fir_panic_array_set(lean_box(0), values, index, value);
    printf("%d %d ", result == values, result->m_rc);
    for (size_t i = 0; i < lean_array_size(result); i++) print_item(lean_array_get_core(result, i));
    print_item(value);
    print_rest(size, index, values, result == values ? "result" : ownership);
}

/* The host call that ends the program, counted from one, or none. */
static int stop_at = 0;

/* The host of the client: it logs each call among the panic messages. */
uint32_t fir_panic_host_step(uint32_t value) {
    dprintf(2, "host %u\n", value);
    if (--stop_at == 0) exit(0);
    return value + 1;
}

/* hostAlternate OWNERSHIP STOP */
static void host_alternate(char const * ownership, int stop) {
    lean_object * values = array("heap", 3, ownership);
    lean_object * spare = item("heap", 3);
    stop_at = stop;
    lean_object * result = fir_panic_host_alternate(values, spare, 1);
    printf("%d %d ", result == values, result->m_rc);
    for (size_t i = 0; i < lean_array_size(result); i++) print_item(lean_array_get_core(result, i));
    print_item(spare);
    print_rest(3, lean_box(0), values, result == values ? "result" : ownership);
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
    else if (is(argv[1], "arrayGet") && argc == 6) array_get(1, argv[2], atoi(argv[3]), argv[4], argv[5]);
    else if (is(argv[1], "arrayRead") && argc == 6) array_get(0, argv[2], atoi(argv[3]), argv[4], argv[5]);
    else if (is(argv[1], "arraySet") && argc == 6) array_set(argv[2], atoi(argv[3]), argv[4], argv[5]);
    else if (is(argv[1], "arrayFill")) printf("%u", fir_panic_array_fill(atoi(argv[2])));
    else if (is(argv[1], "arraySum")) printf("%u", fir_panic_array_sum(atoi(argv[2])));
    else if (is(argv[1], "arrayMixed")) print_text(fir_panic_array_mixed(array("heap", 3, "unique"), natural(argv[2])));
    else if (is(argv[1], "hostAlternate") && argc == 4) host_alternate(argv[2], atoi(argv[3]));
    else if (is(argv[1], "hostBursts") && argc == 4) printf("%u", fir_panic_host_bursts(atoi(argv[2]), atoi(argv[3])));
    else return 1;
    return 0;
}
