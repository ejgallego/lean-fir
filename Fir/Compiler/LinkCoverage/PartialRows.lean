import Fir.Compiler.LinkCoverage.PartialSource

/-!
# Closure rows do not introduce tag or sharing rewrites

These facts select the first resident plan when a source uses only closure
creation and invocation. They apply also to the generated apply functions.
-/

namespace Fir.Compiler.LinkCoverageGeneral.PartialRequirements
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.Contract Fir.Compiler.GeneralCoverage Fir.Compiler.LinkCoverage Internal
open CoreCoverage TableLimit

def ClosureOp : RuntimeOp → Prop
  | .closureMatches .. | .closureProj .. | .partialApply .. => True
  | _ => False

private abbrev Code := List Instruction
private abbrev Row := Code × Code
private abbrev Only (code : Code) := InstrsOps ClosureOp code

private theorem fixed (closure : FVarId) (d : LCNF.Decl .impure) (ks : Array AbiKind) (n : Nat) :
    Only (compileFixedClosureFields closure d ks.size n ks) := by
  apply opsFlatMap
  intro i _
  unfold compileFixedClosureField
  cases ks[i]? with
  | none => trivial
  | some k =>
    cases k <;> simp [InstrsOps, InstrOps, ClosureOp]

private theorem row {x y : FVarId} {k : AbiKind} {args : Code} {actual ks : Array AbiKind}
    {d : LCNF.Decl .impure} {i : Nat} {r : Row}
    (valid : Only args) (ok : compileClosureCandidateAt x y k args actual d ks i = some r) :
    Only r.1 ∧ Only r.2 := by
  have starts := opsAppend.mpr ⟨fixed y d ks i,valid⟩
  unfold compileClosureCandidateAt at ok
  dsimp only at ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  split at ok
  · split at ok
    · cases ok
    cases ok
    exact ⟨⟨trivial,trivial,trivial⟩,opsAppend.mpr ⟨starts,trivial,trivial,trivial⟩⟩
  · cases h : effectiveDeclarationResultKind? d with
    | none => rw [h] at ok; cases ok
    | some res =>
      simp only [h,Bind.bind,Option.bind] at ok
      split at ok <;> cases ok
      exact ⟨⟨trivial,trivial,trivial⟩,opsAppend.mpr ⟨starts,trivial,trivial,trivial⟩⟩

private theorem rows {last : Code} {rs : List Row} (fallback : Only last)
    (each : ∀ r ∈ rs, Only r.1 ∧ Only r.2) : Only (compileClosureCandidateChainFrom last rs) := by
  induction rs with
  | nil => exact fallback
  | cons r rs ih =>
    obtain ⟨test,body⟩ := each r List.mem_cons_self
    exact opsAppend.mpr ⟨test,⟨body,ih fun s hs => each s (List.mem_cons_of_mem _ hs)⟩,trivial⟩

theorem siteCalls (ctx : Fir.Wasm.Context) (x y v : FVarId) :
    InstrsOps ClosureOp (compileClosureDispatch ctx x y .object [.localGet v] #[.object]) := by
  unfold compileClosureDispatch
  refine opsAppend.mpr ⟨rows ?_ ?_,trivial,trivial⟩
  · unfold compileClosureFallback
    split <;> simp [Only, InstrsOps, InstrOps]
  · intro r hr
    obtain ⟨d,_,hd⟩ := List.mem_flatMap.mp hr
    unfold compileClosureCandidatesForTarget at hd
    split at hd
    · cases hd
    · split at hd
      · cases hd
      obtain ⟨_,_,eq⟩ := List.mem_filterMap.mp hd
      exact row (args := [.localGet v]) ⟨trivial,trivial⟩ eq

private theorem arguments {expected : Array AbiKind} {a : Code × Array AbiKind}
    (h : applyArguments expected = some a) : Only a.1 := by
  unfold applyArguments at h
  cases mapped : expected.toList.zipIdx.mapM (fun (k,i) => applyArgument k i) with
  | none => rw [mapped] at h; cases h
  | some pairs =>
    rw [mapped] at h
    cases h
    apply opsMap
    intro pair mem
    obtain ⟨⟨k,i⟩,_,eq⟩ := (listMapM mapped).2 pair mem
    dsimp only at eq
    unfold applyArgument at eq
    split at eq
    · cases eq; trivial
    split at eq <;> cases eq
    trivial

private theorem excess (n k : Nat) : Only (applyExcess n k) :=
  opsAppend.mpr ⟨opsAppend.mpr ⟨⟨trivial,trivial⟩, opsMap fun _ _ => trivial⟩,trivial,trivial,trivial⟩

private theorem applyRow {d : LCNF.Decl .impure} {ks : Array AbiKind} {n i : Nat} {r : Row}
    (h : applyCandidateAt n d ks i = some r) : Only r.1 ∧ Only r.2 := by
  unfold applyCandidateAt at h
  obtain ⟨⟨code,kinds⟩,ha,h⟩ := Option.bind_eq_some_iff.mp h
  have yes : Only code := arguments ha
  dsimp only at h
  split at h
  · obtain ⟨⟨matchCode,body⟩,hc,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨test,work⟩ := row yes hc
    have padded : Only (body ++ [.i32Const .tobject 0, .localSet applyResultId]) :=
      opsAppend.mpr ⟨work,trivial,trivial,trivial⟩
    dsimp only at h
    split at h <;> cases h
    · exact ⟨test,opsAppend.mpr ⟨padded,excess _ _⟩⟩
    · exact ⟨test,padded⟩
  · obtain ⟨⟨matchCode,body⟩,hc,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨test,work⟩ := row yes hc
    dsimp only at h
    split at h <;> cases h
    · exact ⟨test,opsAppend.mpr ⟨work,excess _ _⟩⟩
    · exact ⟨test,work⟩

theorem applyCalls (p : ImpureProgram) (targets : Array (LCNF.Decl .impure)) (n : Nat) :
    InstrsOps ClosureOp (applyFunction p targets n).body := by
  unfold applyFunction
  dsimp only
  refine opsAppend.mpr ⟨?_,trivial,trivial,trivial⟩
  rw [compileClosureCandidateChain_eq]
  refine rows ⟨trivial,trivial⟩ ?_
  intro r hr
  obtain ⟨t,_,ht⟩ := List.mem_flatMap.mp hr
  split at ht
  · cases ht
  · obtain ⟨_,_,atRow⟩ := List.mem_filterMap.mp ht
    exact applyRow atRow

end Fir.Compiler.LinkCoverageGeneral.PartialRequirements
