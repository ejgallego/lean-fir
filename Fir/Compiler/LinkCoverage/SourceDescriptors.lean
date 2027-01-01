import Fir.Compiler.LinkCoverage.CoreTable

/-!
# Bounding closure descriptor tables from source alone

A nonempty descriptor can be charged either to a nonempty partial application
in a source let or to a nonempty proper prefix of a declaration signature.
All zero-capture closures share one descriptor. The bound counts possible
sites and prefixes without enumerating the runtime calls or their descriptors.
-/

namespace Fir.Compiler.LinkCoverageGeneral.CoreCoverage
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.Contract Fir.Compiler.GeneralCoverage Fir.Compiler.LinkCoverage Internal

def captures (l : LCNF.LetDecl .impure) : Bool :=
  match l.value with
  | .pap _ args => !args.isEmpty
  | _ => false

def descriptorAllowance (d : LCNF.Decl .impure) : Nat :=
  d.params.size - 1 + ((declLets d).filter captures).length

def descriptorBound (p : ImpureProgram) : Nat :=
  1 + (p.decls.toList.map descriptorAllowance).sum

private def candidates (p : ImpureProgram) (d : LCNF.Decl .impure) : List (Array AbiKind) :=
  let kinds := (declarationParameterKinds? p d).getD #[]
  ((List.range (d.params.size - 1)).map fun i => kinds.extract 0 (i + 1)) ++
    ((declLets d).filter captures).filterMap (direct? p d)

private theorem candidates_length (p : ImpureProgram) (ds : List (LCNF.Decl .impure)) :
    (ds.flatMap (candidates p)).length ≤ (ds.map descriptorAllowance).sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    refine Nat.add_le_add ?_ ih
    simp only [candidates, descriptorAllowance, List.length_append, List.length_map, List.length_range]
    exact Nat.add_le_add_left (List.length_filterMap_le _ _) _

variable {p : ImpureProgram} {fields : Array AbiKind}

private theorem fromPrefix (src : Prefix p fields) (ne : fields ≠ #[]) :
    fields ∈ p.decls.toList.flatMap (candidates p) := by
  obtain ⟨d,mem,ks,eq,n,lt,rfl⟩ := src
  refine List.mem_flatMap.mpr ⟨d,Array.mem_toList_iff.mpr mem,List.mem_append_left _ ?_⟩
  cases n with
  | zero => exact (ne (by simp)).elim
  | succ i =>
    have ok : i ∈ List.range (d.params.size - 1) := List.mem_range.mpr (by omega)
    exact List.mem_map.mpr ⟨i,ok,by rw [eq]; rfl⟩

private theorem fromDirect {d : LCNF.Decl .impure} {l : LCNF.LetDecl .impure}
    (src : direct? p d l = some fields) (ne : fields ≠ #[]) : captures l = true := by
  unfold direct? at src
  cases e : l.value <;> simp only [e] at src <;> try contradiction
  rename_i name args _
  simp only [captures, e]
  cases empty : args.isEmpty
  · rfl
  have zero : args = #[] := by simpa using empty
  subst args
  cases f : p.findDecl? name <;> simp only [f, Bind.bind, Option.bind] at src
  · contradiction
  rename_i target
  cases g : globals? p d <;> simp only [g] at src
  · contradiction
  unfold compilePartialArguments at src
  simp only [Array.size_empty, Nat.not_lt_zero, ↓reduceIte] at src
  cases h : checkedDeclarationParameterKinds p target <;>
    simp [h, Bind.bind, Except.bind, pure, Except.pure, Except.toOption] at src
  exact (ne src).elim

theorem descriptorSize {m : Spec.Module} {entry : Name} {raw : Fir.Wasm.Module}
    (acc : Accepted m entry) (sup : ValidatedProgram m.program)
    (low : Fir.Wasm.lower m.program = .ok raw) :
    raw.closureDescriptors.size ≤ descriptorBound m.program := by
  obtain ⟨uniq, src⟩ := descriptorSources acc sup low
  let possible := m.program.decls.toList.flatMap (candidates m.program)
  have incl : raw.closureDescriptors.toList ⊆ #[] :: possible := by
    intro fields mem
    by_cases zero : fields = #[]
    · exact List.mem_cons.mpr (.inl zero)
    apply List.mem_cons_of_mem
    rcases src fields (Array.mem_toList_iff.mp mem) with pref | direct
    · exact fromPrefix pref zero
    obtain ⟨d,hd,l,hl,hf⟩ := direct
    refine List.mem_flatMap.mpr ⟨d,Array.mem_toList_iff.mpr hd,List.mem_append_right _ ?_⟩
    exact List.mem_filterMap.mpr ⟨l,List.mem_filter.mpr ⟨hl,fromDirect hf zero⟩,hf⟩
  have bound := uniq.length_le_of_subset incl
  have small := candidates_length m.program m.program.decls.toList
  simp only [Array.length_toList, List.length_cons, possible] at bound
  unfold descriptorBound
  omega

end Fir.Compiler.LinkCoverageGeneral.CoreCoverage
