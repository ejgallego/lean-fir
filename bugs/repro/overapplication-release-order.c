/* The program of OverapplicationReleaseOrder.lean on Lean's runtime:
   leanc -o oversat overapplication-release-order.c && ./oversat */
#include <lean/lean.h>
int printf(const char *, ...);

static lean_object *last(lean_object *flag, lean_object *b) { lean_dec(b); return flag; }

static lean_object *inner(lean_object *x, lean_object *g, lean_object *n) {
  if (n == lean_box(0)) {
    uint8_t shared = !lean_is_exclusive(x);
    lean_dec(x); lean_dec(g);
    lean_object *c = lean_alloc_closure((void *)last, 2, 1);
    lean_closure_set(c, 0, lean_box(shared));
    return c;
  }
  lean_dec(x);
  return lean_apply_2(g, lean_box(0), lean_box(0));
}

int main(void) {
  lean_object *x = lean_alloc_ctor(0, 1, 0);
  lean_ctor_set(x, 0, lean_box(7));
  lean_object *f = lean_alloc_closure((void *)inner, 3, 1);
  lean_closure_set(f, 0, x);
  lean_inc(f);
  lean_object *r = lean_apply_3(f, f, lean_box(1), lean_box(1));
  printf("over-application: isShared x = %zu\n", lean_unbox(r));
  return 0;
}
