module

/-! Real imported roots and compiler-only boxed wrappers for the RC1 reset guard. -/

namespace FirSourceEvictionFixture

@[expose, noinline] public def selected (value : UInt64) : UInt64 :=
  value + 1

@[expose, noinline] public def selected.nested (value : UInt64) : UInt64 :=
  value + 2

end FirSourceEvictionFixture
