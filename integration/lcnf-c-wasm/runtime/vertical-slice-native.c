#include <inttypes.h>
#include <setjmp.h>
#include <stdint.h>
#include <stdio.h>

#include <lean/lean.h>

void lean_initialize_runtime_module(void);
void lean_io_mark_end_initialization(void);
lean_object * initialize_VerticalSliceBits32Smoke(uint8_t builtin);

extern jmp_buf fir_slice_host_refusal_jmp;
extern int fir_slice_host_refusal_armed;

void fir_slice_host_reset(uint32_t limit);
uint32_t fir_slice_host_count(uint32_t unused);
uint64_t fir_slice_host_log(uint32_t index);
uint32_t fir_slice_host_refused(uint32_t unused);
uint64_t fir_slice_host_refused_arg(uint32_t unused);

uint32_t fir_lcnf_c_vertical_slice_usize_bits(uint32_t unused);
uint32_t fir_lcnf_c_vertical_slice_normal_direct(uint32_t v);
uint64_t fir_lcnf_c_vertical_slice_normal_nat(uint32_t lo, uint32_t shift);
uint32_t fir_lcnf_c_vertical_slice_unwrap_empty(uint32_t fallback);
uint32_t fir_lcnf_c_vertical_slice_spin_non_silent(uint32_t mode_tag, uint32_t v);
uint32_t fir_lcnf_c_vertical_slice_reactive(uint32_t v);
uint64_t fir_lcnf_c_reuse_box_exclusive(
    uint32_t obj_lo,
    uint32_t obj_shift,
    uint32_t keep_u,
    uint32_t keep_delta_u,
    uint32_t keep_s,
    uint32_t old_mod,
    uint32_t new_mod);
uint64_t fir_lcnf_c_reuse_box_shared(
    uint32_t obj_lo,
    uint32_t obj_shift,
    uint32_t keep_u,
    uint32_t keep_delta_u,
    uint32_t keep_s,
    uint32_t old_mod,
    uint32_t new_mod);

struct nat_case {
    const char * label;
    uint32_t lo;
    uint32_t shift;
};

struct reactive_case {
    const char * label;
    uint32_t start;
    uint32_t limit;
};

struct reuse_box_case {
    const char * label;
    uint32_t obj_lo;
    uint32_t obj_shift;
    uint32_t keep_u;
    uint32_t keep_delta_u;
    uint32_t keep_s;
    uint32_t old_mod;
    uint32_t new_mod;
};

int main(void) {
    static const uint32_t direct_vals[] = {0U, 42U, 1073741823U};
    static const struct nat_case nat_cases[] = {
        {"imm-zero", 0U, 0U},
        {"imm-max30", 1073741823U, 0U},
        {"heap-bits32", 9U, 30U},
        {"heap-both65", 13U, 65U},
    };
    static const struct reactive_case reactive_cases[] = {
        {"refuse-immediate", 7U, 0U},
        {"pulse-4-then-refuse", 100U, 4U},
        {"pulse-boundary30", 1073741821U, 3U},
    };
    static const struct reuse_box_case reuse_cases[] = {
        {"imm-small", 42U, 0U, 11U, 0U, 100U, 200U, 999U},
        {"imm-max30-highbit", 1073741823U, 0U, 0x80000001U, 0U, 0xdeadbeefU, 17U, 0xcafebabeU},
        {"heap32-nat", 7U, 30U, 0x12345678U, 5U, 0x01020304U, 0x55555555U, 0xaaaaaaaaU},
        {"heap65-nat", 19U, 65U, 0x70000000U, 0x0fffffffU, 0xfeedfaceU, 1U, 2U},
        {"usize-wrap32", 55U, 0U, 0xffffffffU, 1U, 0x13572468U, 10U, 20U},
    };
    lean_object * result;
    size_t i;

    lean_initialize_runtime_module();
    result = initialize_VerticalSliceBits32Smoke(/* builtin */ 1);
    lean_io_mark_end_initialization();
    if (lean_io_result_is_error(result)) {
        lean_io_result_show_error(result);
        lean_dec(result);
        return 1;
    }
    lean_dec(result);

    printf("usize_bits %" PRIu32 "\n", fir_lcnf_c_vertical_slice_usize_bits(0U));

    for (i = 0; i < sizeof(direct_vals) / sizeof(direct_vals[0]); ++i) {
        uint32_t v = direct_vals[i];
        fir_slice_host_reset(0U);
        uint32_t out = fir_lcnf_c_vertical_slice_normal_direct(v);
        printf(
            "normal_direct %" PRIu32 " %" PRIu32 " %" PRIu32 "\n",
            v,
            out,
            fir_slice_host_count(0U));
    }

    for (i = 0; i < sizeof(nat_cases) / sizeof(nat_cases[0]); ++i) {
        const struct nat_case * c = &nat_cases[i];
        fir_slice_host_reset(0U);
        uint64_t h = fir_lcnf_c_vertical_slice_normal_nat(c->lo, c->shift);
        printf(
            "normal_nat %s %" PRIu64 " %" PRIu32 "\n",
            c->label,
            h,
            fir_slice_host_count(0U));
    }

    printf(
        "unwrap_empty %" PRIu32 "\n",
        fir_lcnf_c_vertical_slice_unwrap_empty(12345U));
    printf(
        "spin_non_silent %" PRIu32 " %" PRIu32 "\n",
        fir_lcnf_c_vertical_slice_spin_non_silent(0U, 77U),
        fir_lcnf_c_vertical_slice_spin_non_silent(2U, 88U));

    for (i = 0; i < sizeof(reactive_cases) / sizeof(reactive_cases[0]); ++i) {
        const struct reactive_case * c = &reactive_cases[i];
        uint32_t count;
        uint32_t j;
        fir_slice_host_reset(c->limit);
        fir_slice_host_refusal_armed = 1;
        if (setjmp(fir_slice_host_refusal_jmp) == 0) {
            (void)fir_lcnf_c_vertical_slice_reactive(c->start);
            fprintf(stderr, "reactive case %s unexpectedly returned\n", c->label);
            return 2;
        }
        count = fir_slice_host_count(0U);
        printf(
            "reactive %s %" PRIu32 " %" PRIu32 " %" PRIu64,
            c->label,
            fir_slice_host_refused(0U),
            count,
            fir_slice_host_refused_arg(0U));
        for (j = 0U; j < count; ++j) {
            printf(" %" PRIu64, fir_slice_host_log(j));
        }
        printf("\n");
    }

    for (i = 0; i < sizeof(reuse_cases) / sizeof(reuse_cases[0]); ++i) {
        const struct reuse_box_case * c = &reuse_cases[i];
        printf(
            "reuse_box %s %" PRIu64 " %" PRIu64 "\n",
            c->label,
            fir_lcnf_c_reuse_box_exclusive(
                c->obj_lo, c->obj_shift, c->keep_u, c->keep_delta_u,
                c->keep_s, c->old_mod, c->new_mod),
            fir_lcnf_c_reuse_box_shared(
                c->obj_lo, c->obj_shift, c->keep_u, c->keep_delta_u,
                c->keep_s, c->old_mod, c->new_mod));
    }

    return 0;
}
