#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>

#include <lean/lean.h>

void lean_initialize_runtime_module(void);
void lean_io_mark_end_initialization(void);
lean_object * initialize_ExpandResetReuseSmoke(uint8_t builtin);

uint32_t fir_lcnf_c_expand_reset_reuse_usize_bits(uint32_t unused);
uint64_t fir_lcnf_c_expand_reset_reuse_obj_exclusive(uint32_t seed);
uint64_t fir_lcnf_c_expand_reset_reuse_obj_shared(uint32_t seed);
uint64_t fir_lcnf_c_expand_reset_reuse_mixed_exclusive(
    uint32_t kept_u,
    uint32_t mut_u,
    uint32_t d_u,
    uint32_t kept_s,
    uint32_t mut_s,
    uint32_t d_s);
uint64_t fir_lcnf_c_expand_reset_reuse_mixed_shared(
    uint32_t kept_u,
    uint32_t mut_u,
    uint32_t d_u,
    uint32_t kept_s,
    uint32_t mut_s,
    uint32_t d_s);

struct mixed_case {
    const char * label;
    uint32_t kept_u;
    uint32_t mut_u;
    uint32_t d_u;
    uint32_t kept_s;
    uint32_t mut_s;
    uint32_t d_s;
};

int main(void) {
    static const uint32_t obj_seeds[] = {0, 7, 42, 0x7fffffffU};
    static const struct mixed_case mixed_cases[] = {
        {"portable-small", 11U, 22U, 33U, 100U, 200U, 55U},
        {"portable-highbit", 0x80000001U, 0x70000000U, 0x0fffffffU, 0xdeadbeefU, 0xfffffffeU, 5U},
        {"usize-wrap32", 0x12345678U, 0xffffffffU, 1U, 0xfeedfaceU, 10U, 20U},
    };
    lean_object * result;
    size_t i;

    lean_initialize_runtime_module();
    result = initialize_ExpandResetReuseSmoke(/* builtin */ 1);
    lean_io_mark_end_initialization();
    if (lean_io_result_is_error(result)) {
        lean_io_result_show_error(result);
        lean_dec(result);
        return 1;
    }
    lean_dec(result);

    printf("usize_bits %" PRIu32 "\n", fir_lcnf_c_expand_reset_reuse_usize_bits(0));
    for (i = 0; i < sizeof(obj_seeds) / sizeof(obj_seeds[0]); ++i) {
        uint32_t seed = obj_seeds[i];
        printf(
            "obj %" PRIu32 " %" PRIu64 " %" PRIu64 "\n",
            seed,
            fir_lcnf_c_expand_reset_reuse_obj_exclusive(seed),
            fir_lcnf_c_expand_reset_reuse_obj_shared(seed));
    }
    for (i = 0; i < sizeof(mixed_cases) / sizeof(mixed_cases[0]); ++i) {
        const struct mixed_case * c = &mixed_cases[i];
        printf(
            "mixed %s %" PRIu64 " %" PRIu64 "\n",
            c->label,
            fir_lcnf_c_expand_reset_reuse_mixed_exclusive(
                c->kept_u, c->mut_u, c->d_u, c->kept_s, c->mut_s, c->d_s),
            fir_lcnf_c_expand_reset_reuse_mixed_shared(
                c->kept_u, c->mut_u, c->d_u, c->kept_s, c->mut_s, c->d_s));
    }
    return 0;
}
