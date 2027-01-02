module

public import FirTalos.HostedValidate.StackLaws
public import FirTalos.Binary.RuntimeDecrementAdapt.ReleaseValidation
import all FirTalos.HostedValidate.StackLaws
import all Fir.Wasm.Emit.ResidentRelease

/-!
# Deleting checked decrements preserves strict stack flow

The specialized instructions remove a tagged local read followed by a
checked release. Their physical signatures cancel. The resulting flow
can be transported to the smaller runtime import table independently.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.RuntimeDecrementAdapt

open Fir.Wasm
open Fir.Wasm.Emit.ResidentRelease
open FirTalos.DecrementPass FirTalos.HostedValidate
open private strictFlow_congr from FirTalos.HostedValidate.StackLaws

variable {m : Fir.Wasm.Module} {f : Function} {ls : LabelContext}
  {stk out : List Wasm.ValueType} {p q : List Instruction}

private theorem drop_call {a : Nat} {o : Option Nat} {before : List Wasm.ValueType}
    (flow : StrictFlow m f ls before (.call (checked a o) :: p) out)
    (stack : before = stk ++ [.i32]) : StrictFlow m f ls stk p out := by
  cases flow with
  | @flat _ _ _ pre ins outs _ sig tail =>
    simp only [physSig?, Fir.Wasm.Module.callSignature?] at sig
    split at sig
    · have e : some (([.i32], []) : List Wasm.ValueType × List Wasm.ValueType) =
          some (ins, outs) := sig
      cases e
      have same : pre = stk := List.append_cancel_right stack
      subst pre
      simpa using tail
    · cases sig

private theorem drop_read_call {v : Lean.FVarId} {a : Nat} {o : Option Nat}
    (kind : findLocalKind? (f.params.toList ++ f.locals.toList) v = some .tagged)
    (flow : StrictFlow m f ls stk (.localGet v :: .call (checked a o) :: p) out) :
    StrictFlow m f ls stk p out := by
  cases flow with
  | @flat _ _ _ pre ins outs _ sig tail =>
    simp only [physSig?, kind, Option.map_some, Option.some.injEq, Prod.mk.injEq] at sig
    rcases sig with ⟨rfl, rfl⟩
    exact drop_call tail (by simp; rfl)

private theorem strictFlow_of_spec
    (spec : Spec (f.params.toList ++ f.locals.toList) p q)
    (flow : StrictFlow m f ls stk p out) :
    StrictFlow m f ls stk q out := by
  induction spec generalizing ls stk out with
  | nil => exact flow
  | drop kind _ ih => exact ih (drop_read_call kind flow)
  | keep flat _ ih =>
    cases flow with
    | flat sig tail => exact .flat sig (ih tail)
    | br ok tail => exact .br ok (ih tail)
    | ret tail => exact .ret (ih tail)
    | unreachable tail => exact .unreachable (ih tail)
    | block _ _ | loop _ _ | ifElse _ _ _ => exact (flat trivial).elim
  | block _ _ bodyIH restIH =>
    cases flow with
    | flat sig _ => cases sig
    | block body tail => exact .block (bodyIH body) (restIH tail)
  | loop _ _ bodyIH restIH =>
    cases flow with
    | flat sig _ => cases sig
    | loop body tail => exact .loop (bodyIH body) (restIH tail)
  | ifElse _ _ _ thenIH elseIH restIH =>
    cases flow with
    | flat sig _ => cases sig
    | ifElse th el tail => exact .ifElse (thenIH th) (elseIH el) (restIH tail)

theorem specialized_body (flow : StrictFlow m f [] [] f.body []) :
    let g := specializeCheckedDecrementFunction f
    StrictFlow m g [] [] g.body [] := by
  exact strictFlow_congr (m₁ := m) (fn₁ := f) rfl rfl (fun _ _ h => h) rfl rfl
    (fun _ h => h) (strictFlow_of_spec (spec_function f) flow)

end FirTalos.Binary.RuntimeDecrementAdapt
