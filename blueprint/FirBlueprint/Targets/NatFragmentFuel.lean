import FirBlueprint.Targets.NatFragmentTrap

/-! Talos fuel bounds recursive interpreter nesting. These bodies have
local reads and writes, host calls and a return at a single depth. -/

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

private def Flat (m : Wasm.Module) (body : Wasm.Program) : Prop :=
  ∀ (st : Wasm.Store Host) ls (env : Wasm.HostEnv Host) fuel,
    Wasm.exec (fuel + 1) m st ls body env = Wasm.exec 1 m st ls body env

private theorem Flat.cons {m : Wasm.Module} {body : Wasm.Program} {i : Wasm.Instruction}
    (head : ∀ (st : Wasm.Store Host) ls (env : Wasm.HostEnv Host) fuel,
      Wasm.execOne (fuel + 1) m st ls i env = Wasm.execOne 1 m st ls i env)
    (tail : Flat m body) : Flat m (i :: body) := by
  intro st ls env fuel
  simp only [Wasm.exec, head]
  split <;> first | apply tail | rfl

private theorem Flat.imported {m : Wasm.Module} {body : Wasm.Program}
    {idx : Nat} {imp : Wasm.ImportDecl}
    (found : m.imports[idx]? = some imp) (tail : Flat m body) :
    Flat m (.call idx :: body) := by
  apply Flat.cons _ tail
  intro st ls env fuel
  simp only [Wasm.execOne.eq_def, Wasm.run, found]

private theorem flatBody (p : EntryProfile program entryName) (k : AbiKind)
    {body : Wasm.Program} (entryBody : Wasm.Program)
    (layout : CodeLayout p.bindings (p.symbolic k) borrowed produced code body) :
    Flat (p.physicalModule k entryBody) body := by
  induction layout with
  | ret =>
    apply Flat.cons (by intros; simp only [Wasm.execOne.eq_def])
    apply Flat.cons (by intros; simp only [Wasm.execOne.eq_def])
    intro st ls env fuel
    simp [Wasm.exec]
  | literal _ _ imported _ ih =>
    exact Flat.imported (p.physicalImport k entryBody imported)
      (Flat.cons (by intros; simp only [Wasm.execOne.eq_def]) ih)
  | add _ _ _ _ _ _ imported _ ih =>
    apply Flat.cons (by intros; simp only [Wasm.execOne.eq_def])
    apply Flat.cons (by intros; simp only [Wasm.execOne.eq_def])
    exact Flat.imported (p.physicalImport k entryBody imported)
      (Flat.cons (by intros; simp only [Wasm.execOne.eq_def]) ih)

private def NoTail (m : Wasm.Module) (body : Wasm.Program) : Prop :=
  ∀ (st : Wasm.Store Host) ls (env : Wasm.HostEnv Host) idx next args,
    Wasm.exec 1 m st ls body env ≠ .ReturnCall idx next args

private theorem NoTail.cons {m : Wasm.Module} {body : Wasm.Program} {i : Wasm.Instruction}
    (head : ∀ (st : Wasm.Store Host) ls (env : Wasm.HostEnv Host) idx next args,
      Wasm.execOne 1 m st ls i env ≠ .ReturnCall idx next args)
    (tail : NoTail m body) : NoTail m (i :: body) := by
  intro st ls env idx next args
  rw [Wasm.exec]
  cases h : Wasm.execOne 1 m st ls i env
  all_goals first | exact tail _ _ _ _ _ _ | exact (head _ _ _ _ _ _ h).elim | simp

private theorem NoTail.get {m : Wasm.Module} {body : Wasm.Program} {slot : Nat}
    (tail : NoTail m body) : NoTail m (.localGet slot :: body) := by
  apply NoTail.cons _ tail
  intros
  simp only [Wasm.execOne.eq_def]
  split <;> simp

private theorem NoTail.callSet {m : Wasm.Module} {body : Wasm.Program} {slot idx : Nat}
    (tail : NoTail m body) : NoTail m (.call idx :: .localSet slot :: body) := by
  apply NoTail.cons
  · intros
    simp only [Wasm.execOne.eq_def]
    split <;> simp
  · apply NoTail.cons _ tail
    intros
    simp only [Wasm.execOne.eq_def]
    split
    · split <;> simp
    · simp

private theorem noTail {bindings body m}
    (layout : CodeLayout bindings sym borrowed produced code body) : NoTail m body := by
  induction layout with
  | ret =>
    apply NoTail.get
    unfold NoTail
    intros
    simp [Wasm.exec, Wasm.execOne.eq_def]
  | literal _ _ _ _ ih => exact NoTail.callSet ih
  | add _ _ _ _ _ _ _ _ ih => exact NoTail.get (NoTail.get (NoTail.callSet ih))

theorem EntryProfile.oneFuel (p : EntryProfile program entryName)
    (lower : lowerSupported program = .ok sym)
    (adapt : FirTalos.adapt sym = .ok target)
    {idx : Nat} (found : target.wasmModule.findExport entryName.toString = some idx)
    (st : Wasm.Store Host) (args : List Wasm.Value) (env : Wasm.HostEnv Host) (fuel : Nat) :
    Wasm.run (fuel + 1) target.wasmModule idx st args env =
      Wasm.run 1 target.wasmModule idx st args env ∧
    ∀ values last, Wasm.run 0 target.wasmModule idx st args env ≠ .Success values last := by
  obtain ⟨k, compatible, lowered⟩ := p.lowered
  cases Except.ok.inj (lower.symm.trans lowered)
  obtain ⟨other, body, adapted, eq, layout⟩ := p.adapted k compatible
  cases Except.ok.inj (adapt.symm.trans adapted)
  rw [eq] at found ⊢
  have length : (p.physicalModule k body).imports.length = idx := by
    simpa [EntryProfile.physicalModule, Wasm.Module.findExport] using found
  have absent : (p.physicalModule k body).imports[idx]? = none :=
    List.getElem?_eq_none (by rw [length])
  have defined : (p.physicalModule k body).funcs[idx - (p.physicalModule k body).imports.length]? =
      some (p.physicalFunction body) := by rw [length, Nat.sub_self]; rfl
  constructor
  · rw [Wasm.run_eq absent, Wasm.run_eq absent, defined]
    have flat := flatBody p k body layout
    unfold Flat at flat
    simp only [show (p.physicalFunction body).body = body by rfl, flat]
    cases run : Wasm.exec 1 (p.physicalModule k body) st
      ((p.physicalFunction body).toLocals (List.take (p.physicalFunction body).numParams args).reverse)
      body env <;> try rfl
    · rename_i depth _ _
      cases depth <;> rfl
    · exact (noTail (m := p.physicalModule k body) layout _ _ _ _ _ _ run).elim
  · intro values last
    rw [Wasm.run_eq absent, defined]
    simp only [show (p.physicalFunction body).body = body by rfl]
    generalize p.code = code at layout
    cases layout <;> simp [Wasm.exec, Wasm.execOne.eq_def]

end FirBlueprint.Targets.NatFragment
