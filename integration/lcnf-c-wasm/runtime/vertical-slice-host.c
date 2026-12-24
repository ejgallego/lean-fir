#include <stdint.h>
#include <stdlib.h>

#ifndef __EMSCRIPTEN__
#include <setjmp.h>
#endif

#include <lean/lean.h>

#define FIR_SLICE_MAX_LOG 64U

static uint32_t g_pulse_limit = 0U;
static uint32_t g_pulse_count = 0U;
static uint64_t g_pulse_log[FIR_SLICE_MAX_LOG];
static uint32_t g_pulse_refused = 0U;
static uint64_t g_pulse_refused_arg = 0U;

#ifndef __EMSCRIPTEN__
jmp_buf fir_slice_host_refusal_jmp;
int fir_slice_host_refusal_armed = 0;
#endif

LEAN_EXPORT void fir_slice_host_reset(uint32_t limit) {
    uint32_t i;
    g_pulse_limit = limit;
    g_pulse_count = 0U;
    g_pulse_refused = 0U;
    g_pulse_refused_arg = 0U;
    for (i = 0U; i < FIR_SLICE_MAX_LOG; ++i) {
        g_pulse_log[i] = 0U;
    }
}

LEAN_EXPORT uint32_t fir_slice_host_count(uint32_t unused) {
    (void)unused;
    return g_pulse_count;
}

LEAN_EXPORT uint64_t fir_slice_host_log(uint32_t index) {
    if (index >= FIR_SLICE_MAX_LOG) {
        return 0U;
    }
    return g_pulse_log[index];
}

LEAN_EXPORT uint32_t fir_slice_host_refused(uint32_t unused) {
    (void)unused;
    return g_pulse_refused;
}

LEAN_EXPORT uint64_t fir_slice_host_refused_arg(uint32_t unused) {
    (void)unused;
    return g_pulse_refused_arg;
}

/* Host implementation of `@[extern "fir_slice_io"] opaque slicePulse (v : Nat) : Nat`.
 * Records each visible argument and returns `v + 1` up to `g_pulse_limit`, then
 * deterministically refuses the next call (trapping in Wasm32 so the JS harness
 * catches WebAssembly.RuntimeError while preserving linear memory trace state,
 * or unwinding via longjmp in the native 64-bit differential driver).
 */
LEAN_EXPORT lean_object * fir_slice_io(lean_object * v) {
    uint64_t val = lean_uint64_of_nat(v);
    if (g_pulse_count >= g_pulse_limit) {
        g_pulse_refused = 1U;
        g_pulse_refused_arg = val;
        lean_dec(v);
#ifdef __EMSCRIPTEN__
        __builtin_trap();
#else
        if (fir_slice_host_refusal_armed) {
            fir_slice_host_refusal_armed = 0;
            longjmp(fir_slice_host_refusal_jmp, 1);
        }
        abort();
#endif
    }
    if (g_pulse_count < FIR_SLICE_MAX_LOG) {
        g_pulse_log[g_pulse_count] = val;
    }
    g_pulse_count += 1U;
    lean_object * next = lean_nat_add(v, lean_box(1));
    lean_dec(v);
    return next;
}
