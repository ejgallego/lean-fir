module

public import FirTalos.Binary.ExternalOracleBridge

/-!
# Argument guards for the hosted intermediate machine

Some scalar helpers require their narrow arguments to occupy only the low
bits of an i32. The concrete adapter accepts any i32, including values no
well-formed source request supplies. A guard can restrict this intermediate
machine if every related request passes it. The binary runs unchanged.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalOracleBridge

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap

abbrev ArgumentGuard := Name → Array ConcreteValue → Bool

def ValidGuard (m : Spec.Module) (check : ArgumentGuard) : Prop :=
  ∀ (q : Spec.Request .bits32) (am : AddrMap) (args : Array ConcreteValue),
    q.wellFormed m → TraceRel (SpecValueRel am) args q.args → check q.name args = true

def guardedTarget (check : ArgumentGuard) (tgt : TargetOracle) : TargetOracle :=
  fun name args mem world =>
    if check name args then tgt name args mem world
    else .refuse "noncanonical scalar argument"

/-- Apply one upper bound to all physical i32 arguments of the declaration.
`none` leaves the arguments unrestricted. -/
def boundedArgs (limit : Name → Option Nat) : ArgumentGuard :=
  fun name args =>
    match limit name with
    | none => true
    | some k => args.all fun
      | .word32 w => decide (w.value < k)
      | _ => true

end FirTalos.Binary.ExternalOracleBridge
