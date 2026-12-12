import FirBlueprint.Targets.UnifiedScalarFlowRetention
import FirBlueprint.Targets.NumericBodyDepth

/-! No internal call occurs in the compiled box, increment and unbox
fragment. The number of rounds and the amounts do not affect call depth. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Targets.ScalarFragment (scalarBoxAllocationBytes)

open FirTalos FirBlueprint.Targets.NumericBody
open private declarationAbi from FirBlueprint.Targets.UnifiedFragmentPreservation

namespace FirBlueprint.Targets.UnifiedFragment.ScalarFlow

inductive Shallow : LCNF.Code .impure → Prop where
  | ret {id : FVarId} : Shallow (.return id)
  | inc {id : FVarId} (rest : Shallow tail) : Shallow (.inc id n true false tail)
  | bind {decl : LCNF.LetDecl .impure}
      (unary : (∃ ty id, decl.value = .box ty id) ∨ ∃ id, decl.value = .unbox id)
      (rest : Shallow tail) : Shallow (.let decl tail)

private theorem unary_layout {ctx : Context} {d : LCNF.LetDecl .impure} {raw}
    (unary : (∃ ty id, d.value = .box ty id) ∨ ∃ id, d.value = .unbox id)
    (compiled : compileLetValue ctx d = .ok raw) :
    ∃ id op, raw = [.localGet id, .call (.runtime op)] := by
  cases ty : letValueKind d with
  | error err => simp [compileLetValue, ty, Bind.bind, Except.bind] at compiled
  | ok kind =>
    rcases unary with ⟨ann, id, box⟩ | ⟨id, unbox⟩
    · cases slot : findLocalKind? ctx.localKinds id <;> cases abi : checkedAbiKind ann <;>
        simp [compileLetValue, ty, box, getLocal, slot, abi, Bind.bind, Except.bind,
          Pure.pure, Except.pure] at compiled
      split at compiled
      · contradiction
      · exact ⟨_, _, (Except.ok.inj compiled).symm⟩
    · cases slot : findLocalKind? ctx.localKinds id <;>
        simp [compileLetValue, ty, unbox, getLocal, slot, Bind.bind, Except.bind,
          Pure.pure, Except.pure] at compiled
      exact ⟨_, _, compiled.symm⟩

theorem Shallow.layout {p ctx sym fn labels body tape target hosts result scope}
    (simpleBody : Shallow body)
    (ready : PreparedBody p ctx scope [] result body)
    (layout : LocalLayoutAligned ctx fn)
    (calls : ConcreteRuntimeCallsAligned sym target hosts)
    (ad : CodeAdapted ctx sym fn labels body tape) :
    singleDepth target.wasmModule tape = true := by
  induction simpleBody generalizing scope tape with
  | ret =>
    obtain ⟨_, _, _, _, _, rfl⟩ := CodeAdapted.return_eq layout ad
    rfl
  | inc rest ih =>
    obtain ⟨_, read, _, prepared⟩ := ready.incParts
    obtain ⟨_, _, _, _, _, called, compiled, rfl⟩ :=
      CodeAdapted.inc_eq layout (ready.aligned read) ad
    obtain ⟨_, imported, _⟩ := calls called
    have later := (Bool.and_eq_true_iff.mp (ih prepared compiled)).2
    simp [singleDepth, simple, imported, later]
  | bind unary rest ih =>
    obtain ⟨_, _, _, _, _, _, prepared⟩ := ready.letParts
    obtain ⟨_, _, _, _, _, rc, tc, ra, ta, _, rfl⟩ := CodeAdapted.let_eq ad
    obtain ⟨id, op, rfl⟩ := unary_layout unary rc
    obtain ⟨slots, idx, indexed, called, rfl⟩ :=
      instructions_localGets_call_eq (fvarIds := [id]) (operation := op) ra
    obtain ⟨_, imported, _⟩ := calls called
    have later := (Bool.and_eq_true_iff.mp (ih prepared ⟨_, tc, ta⟩)).2
    cases indexed with | cons a t =>
      cases t
      simp [singleDepth, simple, imported, later]

theorem shallow_of_chain {f : Fact} {code : LCNF.Code .impure} {count : Nat}
    (ok : chain f code = some count) : Shallow code := by
  cases code <;> try contradiction
  case «return» => exact .ret
  case «let» decl tail =>
    rw [chain] at ok
    split at ok
    · rename_i ty id eq
      obtain ⟨_, pass, _⟩ := Option.map_eq_some_iff.mp ok
      exact .bind (.inl ⟨_, _, eq⟩) (shallow_of_chain pass)
    · rename_i id eq
      split at ok <;> try contradiction
      exact .bind (.inr ⟨_, eq⟩) (shallow_of_chain ok)
    · contradiction
  case inc id n check persist tail _ =>
    cases check <;> cases persist <;> try contradiction
    rw [chain] at ok
    split at ok <;> try contradiction
    exact .inc (shallow_of_chain ok)

theorem Family.shallow (k : BoxedScalarKind) (rounds : List (List Nat)) :
    Shallow (Family.body k rounds) := by
  induction rounds with
  | nil => exact .ret
  | cons ns more ih =>
    refine .bind (.inl ⟨_, _, rfl⟩) ?_
    induction ns with
    | nil => exact .bind (.inr ⟨_, rfl⟩) ih
    | cons h t next => exact .inc next

theorem Shallow.depth {p entry decl body c}
    (src : UnifiedProgram p entry)
    (found : p.findDecl? entry = some decl) (source : decl.value = .code body)
    (flat : Shallow body) (checked : checkUnifiedCompilation p = .ok c) :
    ∃ idx, c.target.wasmModule.findExport entry.toString = some idx ∧
    ∀ (st : Wasm.Store Host) args env fuel,
      Wasm.run (fuel+1) c.target.wasmModule idx st args env =
        Wasm.run 1 c.target.wasmModule idx st args env ∧
      Wasm.run 0 c.target.wasmModule idx st args env = .OutOfFuel := by
  obtain ⟨_, _, _, _, sym, target, hosts, lowered, _, adapted, resolved⟩ :=
    unifiedCompilerAcceptance_sourceOnly src
  have eq : checkUnifiedCompilation p = .ok ⟨sym, target, hosts⟩ := by
    simp [checkUnifiedCompilation, lowered, adapted, resolved, Except.mapError, Bind.bind, Except.bind]
    rfl
  cases Except.ok.inj (checked.symm.trans eq)
  have name : decl.name = entry := beq_iff_eq.mp (Array.find?_some
    (p := fun d : LCNF.Decl .impure => d.name == entry) found)
  subst entry
  obtain ⟨_, abi⟩ := declarationAbi src (Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some found))
  obtain ⟨_, _, root, _, _⟩ := ConcreteSupportedExport.exists_ofSupportedPipeline
    ((wasmSupported_iff_closureFlowSafe_of_lowerSupported lowered).mp src.supported)
      lowered adapted resolved found source abi
  let caller : Context := {program := p, localKinds := [], cachedDeclarations := cachedDeclarationNames p}
  obtain ⟨_, fn, _, ⟨row⟩⟩ := ConcreteGeneratedInternalDeclaration.exists_ofSupportedPipeline
    (caller := caller) rfl rfl src.namesUnique lowered adapted found source abi
  obtain ⟨scope, ready⟩ := PreparedBody.entry src (row.toSupportedFunction root)
  have depth := flat.layout ready row.localsAligned root.runtimeCallsAligned row.bodyAdapted
  refine ⟨_, row.canonicalExport src.namesUnique lowered adapted, ?_⟩
  apply singleDepth_run row.notImport row.targetFunctionFound
  rw [row.targetBodyEq]
  have term : (functionTerminal sym fn).all (simple target.wasmModule) = true := by
    simp only [functionTerminal]
    repeat' first | rfl | split
  simp [singleDepth, term] at depth ⊢
  exact ⟨.inl depth.1, depth.2⟩


end FirBlueprint.Targets.UnifiedFragment.ScalarFlow
