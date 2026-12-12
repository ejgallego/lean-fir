import FirBlueprint.Targets.NatFragmentSlots

/-! No caller needs to replace an unused word. Equality of the actual
Wasm results transports a proof for a chosen representative back to the
supplied words, for arbitrary fuel and initial store. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.NatFragment
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.NatFragment

variable {program : Fir.LeanIR.ImpureProgram} {entryName : Name}
  {borrowed produced : FirBlueprint.Contracts.NatFragment.Scope}
  {code : LCNF.Code .impure} {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module}
  {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
  {rt : RuntimeState} {env : Env} {obs : Observation} {answer : Value}

variable {x y x' y' : Wasm.Value}

theorem EntryProfile.aligned (p : EntryProfile program entryName) (body : Wasm.Program)
    (left : p.left.fvarId.name ∈ reads p.code → x = x')
    (right : p.right.fvarId.name ∈ reads p.code → y = y') :
    Slots.Aligned p.bindings (reads p.code)
      ((p.physicalFunction body).toLocals [x, y]) ((p.physicalFunction body).toLocals [x', y']) := by
  refine ⟨?_, ?_, rfl, ?_⟩
  · simp [EntryProfile.physicalFunction, Wasm.Function.toLocals, objectRows]
    omega
  · simp [EntryProfile.physicalFunction, Wasm.Function.toLocals, objectRows]
    omega
  intro id i read found
  cases i with
  | zero =>
    have slot : FirTalos.findFVar? p.bindings p.left.fvarId = some 0 := by
      simp [objectRows, FirTalos.findFVar?]
    have same : p.left.fvarId.name = id.name := by
      by_contra diff
      exact findFVar?_ne_of_name_ne _ diff slot found rfl
    exact congrArg some (left (same.symm ▸ read))
  | succ i =>
    cases i with
    | zero =>
      have slot : FirTalos.findFVar? p.bindings p.right.fvarId = some 1 := by
        simp [objectRows, FirTalos.findFVar?, Ne.symm p.different]
      have same : p.right.fvarId.name = id.name := by
        by_contra diff
        exact findFVar?_ne_of_name_ne _ diff slot found rfl
      exact congrArg some (right (same.symm ▸ read))
    | succ i =>
      simp [Wasm.Function.toLocals, Wasm.Locals.get]

theorem EntryProfile.sameExport (p : EntryProfile program entryName)
    (lower : lowerSupported program = .ok sym)
    (adapt : FirTalos.adapt sym = .ok target)
    {idx : Nat} (found : target.wasmModule.findExport entryName.toString = some idx)
    (left : p.left.fvarId.name ∈ reads p.code → x = x')
    (right : p.right.fvarId.name ∈ reads p.code → y = y')
    {α : Type} (st : Wasm.Store α) (host : Wasm.HostEnv α) (gas : Nat) (tail : List Wasm.Value) :
    Wasm.run gas target.wasmModule idx st (y :: x :: tail) host =
      Wasm.run gas target.wasmModule idx st (y' :: x' :: tail) host := by
  obtain ⟨k, compatible, lowered⟩ := p.lowered
  cases Except.ok.inj (lower.symm.trans lowered)
  obtain ⟨other, body, adapted, eq, layout⟩ := p.adapted k compatible
  cases Except.ok.inj (adapt.symm.trans adapted)
  rw [eq] at found ⊢
  let m := p.physicalModule k body
  have length : m.imports.length = idx := by
    simpa [m, EntryProfile.physicalModule, Wasm.Module.findExport] using found
  have absent : m.imports[idx]? = none := List.getElem?_eq_none (by rw [length])
  have defined : m.funcs[idx - m.imports.length]? = some (p.physicalFunction body) := by
    rw [length, Nat.sub_self]
    rfl
  have same := Slots.bodyIndependent layout gas m host st (p.aligned body left right)
  change Wasm.run gas m idx st _ host = Wasm.run gas m idx st _ host
  rw [Wasm.run_eq absent, Wasm.run_eq absent, defined]
  simp only [show (p.physicalFunction body).numParams = 2 from rfl,
    show (p.physicalFunction body).body = body from rfl, List.take_succ_cons, List.take_zero,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
    List.drop_succ_cons, List.drop_zero]
  generalize Wasm.exec gas m st ((p.physicalFunction body).toLocals [x, y]) body host = a at same ⊢
  generalize Wasm.exec gas m st ((p.physicalFunction body).toLocals [x', y']) body host = b at same ⊢
  cases same <;> rfl

end FirBlueprint.Targets.NatFragment
