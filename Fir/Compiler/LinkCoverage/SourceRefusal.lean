import Fir.Compiler.LinkCoverage.SourceDescriptors
import Fir.Compiler.LinkCoverage.PartialRefusal

/-! # Source evidence available before the first binary linker step -/

namespace Fir.Compiler.LinkCoverageGeneral.FirstFailure
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.Contract Fir.Compiler.GeneralCoverage Fir.Compiler.LinkCoverage Internal
open CoreCoverage

private def pap (l : LCNF.LetDecl .impure) : Bool := l.value matches .pap ..

private def allCandidates (p : ImpureProgram) (d : LCNF.Decl .impure) : List (Array AbiKind) :=
  let kinds := (declarationParameterKinds? p d).getD #[]
  ((List.range d.params.size).map fun i => kinds.extract 0 i) ++
    ((declLets d).filter pap).filterMap (direct? p d)

/-- Count the empty prefix only when the declaration is non-nullary.
A source PAP is charged to its own site even if it shares a descriptor. -/
private theorem candidateBound (p : ImpureProgram) :
    (p.decls.toList.flatMap (allCandidates p)).length ≤ BinarySource.candidateCount p := by
  unfold BinarySource.candidateCount
  induction p.decls.toList with
  | nil => simp
  | cons d ds ih =>
    rw [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    refine Nat.add_le_add ?_ ih
    simp only [allCandidates, List.length_append, List.length_map, List.length_range]
    exact Nat.add_le_add_left (List.length_filterMap_le _ _) _

private theorem fromSite {p : ImpureProgram} {d : LCNF.Decl .impure}
    {l : LCNF.LetDecl .impure} {fields : Array AbiKind}
    (src : direct? p d l = some fields) : pap l = true := by
  unfold direct? at src
  cases e : l.value <;> simp only [e] at src <;> try contradiction
  simp [pap,e]

variable {m : Spec.Module} {entry : Name} {raw lowered : Fir.Wasm.Module}

theorem descriptorsBound (acc : Accepted m entry) (sup : ValidatedProgram m.program)
    (low : Fir.Wasm.lower m.program = .ok raw) :
    raw.closureDescriptors.size ≤ BinarySource.candidateCount m.program := by
  obtain ⟨uniq, src⟩ := descriptorSources acc sup low
  have incl : raw.closureDescriptors.toList ⊆ m.program.decls.toList.flatMap (allCandidates m.program) := by
    intro fields mem
    rcases src fields (Array.mem_toList_iff.mp mem) with pref | direct
    · obtain ⟨d,hd,ks,eq,n,lt,rfl⟩ := pref
      refine List.mem_flatMap.mpr ⟨d,Array.mem_toList_iff.mpr hd,List.mem_append_left _ ?_⟩
      exact List.mem_map.mpr ⟨n,List.mem_range.mpr lt,by rw [eq]; rfl⟩
    obtain ⟨d,hd,l,hl,hf⟩ := direct
    refine List.mem_flatMap.mpr ⟨d,Array.mem_toList_iff.mpr hd,List.mem_append_right _ ?_⟩
    exact List.mem_filterMap.mpr ⟨l,List.mem_filter.mpr ⟨hl,fromSite hf⟩,hf⟩
  simpa using Nat.le_trans (uniq.length_le_of_subset incl) (candidateBound m.program)

theorem rawSources (acc : Accepted m entry) (sup : ValidatedProgram m.program)
    (low : Fir.Wasm.lower m.program = .ok raw) : Sources m.program raw := by
  have valid := validateModule_ok_of_validated sup (Coverage.accepted_program_names_unique acc) low
  have parts := (moduleShapeFacts_iff _).mp (ecValidateModuleParts valid).1
  have ops : ∀ op ∈ raw.runtimeOperations, SourceOp m.program op := by
    intro op mem
    have abi := ((validateOperations_iff _ _).mp parts.rtOpsValid op (Array.mem_toList_iff.mpr mem)).1
    have orig := (operations_validated acc sup low op mem).1
    cases op with
    | literal => exact (traced_validated acc sup low _ mem).1
    | closureMatches | closureProj | partialApply =>
      obtain ⟨d,hd,_,arity⟩ := orig
      refine ⟨⟨d,hd,arity⟩,?_⟩
      simp only [RuntimeOp.abiWellFormed, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at abi
      all_goals first | exact abi | exact abi.1 | exact abi.1.2.symm ▸ abi.1.1
    | _ => trivial
  refine ⟨ops,dispatchSize acc sup low,descriptorsBound acc sup low,?_⟩
  intro fields mem
  obtain ⟨op,mo,eq⟩ := descriptorHit low mem
  have src := ops op mo
  cases op <;> simp only [RuntimeOp.closureDescriptor?] at eq <;> cases eq
  obtain ⟨⟨d,hd,arity⟩,lt⟩ := src
  exact ⟨d,hd,by omega⟩

theorem preparedSources (acc : Accepted m entry) (sup : ValidatedProgram m.program)
    (tail : lowerWithTailCalls m.program = .ok lowered) :
    Sources m.program (BinaryNames.prepare lowered) := by
  obtain ⟨raw,low⟩ := lower_ok_of_validated sup
  have valid := validateModule_ok_of_validated sup (Coverage.accepted_program_names_unique acc) low
  have src := rawSources acc sup low
  have pre : Sources m.program lowered := by
    rw [Coverage.lowerWithTailCalls_eq_of_valid low valid] at tail
    cases tail
    exact ⟨src.ops,src.dispatch,src.descriptors,src.captures⟩
  unfold BinaryNames.prepare
  dsimp only
  split
  · exact pre
  refine ⟨?_,?_,pre.descriptors,pre.captures⟩
  · intro op mem
    simp only [BinaryNames.rewrite, Array.mem_map] at mem
    obtain ⟨orig,mo,rfl⟩ := mem
    have h := pre.ops orig mo
    cases orig <;> exact h
  · simpa only [BinaryNames.rewrite, Array.size_map] using pre.dispatch

end Fir.Compiler.LinkCoverageGeneral.FirstFailure
