module

public import FirTalos.Adapter

@[expose] public section

namespace FirTalos.HostedSteps

open Fir.Wasm
open FirTalos

private theorem directReturnCheckTypes (m : Wasm.Module)
    (params : List Wasm.ValueType) (i : Nat) (resultType : Wasm.ValueType)
    (defaultable : resultType.isDefaultable = true)
    (compatible : m.vtCompat resultType resultType = true)
    (found : params[i]? = some resultType) :
    Wasm.Program.checkTypes m params [resultType]
      [(1, some [resultType])] [.localGet i, .ret]
      (Wasm.CheckState.mk [] false [] (List.range params.length)) =
        .ok (some (Wasm.CheckState.mk [] true [0] (List.range params.length))) := by
  rw [Wasm.Program.checkTypes]
  simp only [found, defaultable, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false]
  change Wasm.Program.checkTypes m params [resultType] [(1, some [resultType])] [.ret]
    (Wasm.CheckState.mk [some resultType] false [] (List.range params.length)) = _
  rw [Wasm.Program.checkTypes]
  have pop : (Wasm.CheckState.mk [some resultType] false [] (List.range params.length)).applySig m
      ([resultType], []) = .ok (Wasm.CheckState.mk [] false [] (List.range params.length)) := by
    simp [Wasm.CheckState.applySig, Wasm.CheckState.popExpected, Wasm.checkedCompat,
      compatible, bind, Except.bind, pure, Except.pure]
  simp only [List.reverse_singleton, pop, bind, Except.bind, pure, Except.pure]
  rw [Wasm.Program.checkTypes]
  rfl

/-- A direct local return satisfies Talos's straight-line function checker
for every module when its selected parameter and declared result have the
same ABI kind and the function has no additional locals. -/
theorem checkReturnTypes (m : Wasm.Module) (f : Wasm.Function) (i : Nat)
    (k : Fir.Wasm.AbiKind)
    (body : f.body = [.localGet i, .ret])
    (locals : f.locals = [])
    (found : f.params[i]? = some (FirTalos.abiKind k))
    (res : f.results = [FirTalos.abiKind k]) :
    m.checkFuncStraight f = .ok () := by
  have defaultable : (FirTalos.abiKind k).isDefaultable = true := by cases k <;> rfl
  have compatible : m.vtCompat (FirTalos.abiKind k) (FirTalos.abiKind k) = true :=
    by cases k <;> rfl
  have checked := directReturnCheckTypes m f.params i (FirTalos.abiKind k)
    defaultable compatible found
  have flat : Wasm.Program.allInstrs [.localGet i, .ret] = [.localGet i, .ret] := by
    rw [Wasm.Program.allInstrs]
    rfl
  unfold Wasm.Module.checkFuncStraight
  simp only [body, flat, List.forIn_cons, List.forIn_nil, Wasm.Instruction.checkDefaultInit,
    bind, Except.bind, pure, Except.pure, locals, List.append_nil, res, List.length_singleton, checked]
  rfl

end FirTalos.HostedSteps
