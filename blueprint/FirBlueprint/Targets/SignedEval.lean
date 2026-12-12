import FirBlueprint.Targets.SignedValue

/-! The four production integer-result names have one shared
operand domain and a representation-sensitive response. -/

open private validationExternals externalNat externalInt intOfNatExternal intNegExternal
  intAddExternal intSubExternal intBinaryExternal encodeIntValue from Fir.Validation.LCNF
open private FirBlueprint.Targets.NatArgument.decode FirBlueprint.Targets.NatArgument.of_decode
  from FirBlueprint.Targets.NatAdd

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete

namespace FirBlueprint.Targets.Signed

variable {rt : RuntimeState} {req : ExternalRequest} {res : ExternalResponse}
  {val : Value} {z : Int} {n : Nat} {payload : UInt64}


inductive Op
  | ofNat | neg | add | sub
  deriving Repr

def Op.name : Op → Name
  | .ofNat => ``Int.ofNat
  | .neg => ``Int.neg
  | .add => ``Int.add
  | .sub => ``Int.sub

def Op.calc {α ε : Type} (op : Op) (nat : α → Except ε Nat)
    (int : α → Except ε Int) (arity : Nat → ε) (args : List α) : Except ε Int :=
  match op, args with
  | .ofNat, [x] => do return .ofNat (← nat x)
  | .neg, [x] => do return -(← int x)
  | .add, [x,y] => do return (← int x) + (← int y)
  | .sub, [x,y] => do return (← int x) - (← int y)
  | .ofNat, _ | .neg, _ => .error (arity 1)
  | .add, _ | .sub, _ => .error (arity 2)

def Op.eval (op : Op) (req : ExternalRequest) (rt : RuntimeState) : Except RuntimeFault Int :=
  op.calc (externalNat req rt) (externalInt req rt)
    (fun expected => .arityMismatch expected req.args.size) req.args.toList

inductive Inputs (rt : RuntimeState) : Op → List Value → Int → Prop
  | ofNat {n : Nat} (x : NatArgument rt v n) : Inputs rt .ofNat [v] (.ofNat n)
  | neg (x : Argument rt v i) : Inputs rt .neg [v] (-i)
  | add (x : Argument rt u i) (y : Argument rt v j) : Inputs rt .add [u,v] (i + j)
  | sub (x : Argument rt u i) (y : Argument rt v j) : Inputs rt .sub [u,v] (i - j)

variable {op : Op}

theorem eval_iff :
    op.eval req rt = .ok z ↔ Inputs rt op req.args.toList z := by
  unfold Op.eval
  generalize req.args.toList = args
  constructor
  · intro done
    unfold Op.calc at done
    split at done
    · rename_i x
      cases h : externalNat req rt x <;>
        simp [h, Bind.bind, Except.bind, Pure.pure, Except.pure] at done
      subst z
      exact .ofNat (FirBlueprint.Targets.NatArgument.of_decode req h)
    · rename_i x
      cases h : externalInt req rt x <;>
        simp [h, Bind.bind, Except.bind, Pure.pure, Except.pure] at done
      subst z
      exact .neg ((decode req).mp h)
    · rename_i x y
      cases a : externalInt req rt x <;> cases b : externalInt req rt y <;>
        simp [a, b, Bind.bind, Except.bind, Pure.pure, Except.pure] at done
      subst z
      exact .add ((decode req).mp a) ((decode req).mp b)
    · rename_i x y
      cases a : externalInt req rt x <;> cases b : externalInt req rt y <;>
        simp [a, b, Bind.bind, Except.bind, Pure.pure, Except.pure] at done
      subst z
      exact .sub ((decode req).mp a) ((decode req).mp b)
    all_goals contradiction
  · intro ok
    cases ok with
    | ofNat x =>
      simp [Op.calc, FirBlueprint.Targets.NatArgument.decode req x, Bind.bind, Except.bind,
        Pure.pure, Except.pure]
    | neg x => simp [Op.calc, (decode req).mpr x, Bind.bind, Except.bind, Pure.pure, Except.pure]
    | add x y | sub x y =>
      simp [Op.calc, (decode req).mpr x, (decode req).mpr y, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem dispatcher (name : req.name = op.name) (rt : RuntimeState) :
    validationExternals.call req rt =
      (do return response rt (← op.eval req rt)) := by
  cases op <;>
    simp [validationExternals, name, Op.name, intOfNatExternal, intNegExternal, intAddExternal,
      intSubExternal, intBinaryExternal, Op.eval] <;>
    generalize req.args.toList = args
  all_goals
    cases args with
    | nil => rfl
    | cons x tail =>
      cases tail with
      | nil =>
        cases h : externalNat req rt x <;> cases g : externalInt req rt x <;>
          simp [Op.calc, h, g, Bind.bind, Except.bind, Pure.pure, Except.pure, Functor.map, Except.map] <;>
              first | rfl | exact encode _ _
      | cons y tail =>
        cases tail with
        | cons => rfl
        | nil =>
          cases h : externalInt req rt x <;> cases g : externalInt req rt y <;>
            simp [Op.calc, h, g, Bind.bind, Except.bind, Pure.pure, Except.pure, Functor.map, Except.map] <;>
              first | rfl | exact encode _ _

theorem validation_iff (name : req.name = op.name) :
    validationExternals.call req rt = .ok res ↔
      ∃ z, Inputs rt op req.args.toList z ∧ response rt z = res := by
  rw [dispatcher name]
  simp only [← eval_iff (req := req)]
  cases op.eval req rt <;> simp [Bind.bind, Except.bind, Pure.pure, Except.pure]

end FirBlueprint.Targets.Signed
