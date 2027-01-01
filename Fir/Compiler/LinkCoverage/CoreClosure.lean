import Fir.Compiler.LinkCoverage.CoreSites

/-!
# Resident closure rows generated at call sites and in apply functions
-/

namespace Fir.Compiler.LinkCoverageGeneral.CoreCoverage
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.Contract Fir.Compiler.GeneralCoverage Fir.Compiler.LinkCoverage Internal

variable {p : ImpureProgram} {d : LCNF.Decl .impure} {ks : Array AbiKind}

theorem checkedMatch {name : Name} {arity fixed : Nat} (src : Target p name arity) :
    Checked p (.closureMatches name arity fixed) := by
  refine ⟨src, fun abi fit => ⟨fit, ?_⟩⟩
  have lt : fixed < arity := of_decide_eq_true abi
  exact Nat.lt_trans lt fit

theorem checkedPartial {name : Name} {arity fixed : Nat} {fields : Array AbiKind} {k : AbiKind}
    (src : Target p name arity) : Checked p (.partialApply name arity fixed fields k) := by
  refine ⟨src, fun abi fit => partialApplication fit.1 fit.2 ?_⟩
  simp only [RuntimeOp.abiWellFormed, Bool.and_eq_true] at abi
  exact abi.2

private theorem fixedFields (mem : d ∈ p.decls) (params : declarationParameterKinds? p d = some ks)
    (closure : FVarId) (fixed : Nat) :
    InstrsOps (Traced p) (compileFixedClosureFields closure d ks.size fixed ks) := by
  obtain ⟨size,ok⟩ := parameters params
  unfold compileFixedClosureFields
  apply opsFlatMap
  intro i _
  unfold compileFixedClosureField
  cases h : ks[i]? with
  | none => exact True.intro
  | some k =>
    have allowed := ok k (Array.mem_of_getElem? h)
    cases k with
    | reuseToken => contradiction
    | erased => exact ⟨trivial,trivial⟩
    | _ =>
      refine ⟨trivial,⟨rfl,⟨d,mem,rfl,size.symm⟩, fun _ fit => ?_⟩,trivial⟩
      exact closureProjection fit (by decide) (by decide)

private abbrev Row := List Instruction × List Instruction

private def RowChecked (p : ImpureProgram) (row : Row) : Prop :=
  InstrsOps (Traced p) row.1 ∧ InstrsOps (Traced p) row.2

private theorem candidate (mem : d ∈ p.decls) (params : declarationParameterKinds? p d = some ks)
    {out closure : FVarId} {k : AbiKind} {code : List Instruction} {actual : Array AbiKind}
    {fixed : Nat} {row : Row} (argOK : InstrsOps (Traced p) code)
    (h : compileClosureCandidateAt out closure k code actual d ks fixed = some row) :
    RowChecked p row := by
  have src : Target p d.name ks.size := ⟨d,mem,rfl,(parameters params).1.symm⟩
  have prefixOK := opsAppend.mpr ⟨fixedFields mem params closure fixed, argOK⟩
  unfold compileClosureCandidateAt at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · rename_i short
    split at h
    · cases h
    cases h
    have count : fixed + actual.size < d.params.size := by
      rw [← (parameters params).1]
      exact short
    have fromTarget : Prefix p (ks.extract 0 (fixed + actual.size)) :=
      ⟨d,mem,ks,params,_,count,rfl⟩
    exact ⟨⟨trivial,checkedMatch src,trivial⟩,
      opsAppend.mpr ⟨prefixOK,⟨.inl fromTarget,checkedPartial src⟩,trivial,trivial⟩⟩
  · cases res : effectiveDeclarationResultKind? d with
    | none => rw [res] at h; cases h
    | some result =>
      rw [res] at h
      simp only [Bind.bind, Option.bind] at h
      split at h
      · cases h
      cases h
      exact ⟨⟨trivial,checkedMatch src,trivial⟩, opsAppend.mpr ⟨prefixOK,trivial,trivial,trivial⟩⟩

private theorem chain {last : List Instruction} {rows : List Row}
    (finish : InstrsOps (Traced p) last) (h : ∀ row ∈ rows, RowChecked p row) :
    InstrsOps (Traced p) (compileClosureCandidateChainFrom last rows) := by
  induction rows with
  | nil => exact finish
  | cons row rest ih =>
    obtain ⟨test,body⟩ := h row List.mem_cons_self
    exact opsAppend.mpr ⟨test,⟨body, ih fun r hr => h r (List.mem_cons_of_mem _ hr)⟩,trivial⟩

private theorem atMem {P : RuntimeOp → Prop} {xs : List Instruction}
    (ok : InstrsOps P xs) : ∀ x ∈ xs, InstrOps P x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl | m
    · exact ok.1
    · exact ih ok.2 _ m

theorem dispatch (ctx : Fir.Wasm.Context) (all : ∀ t ∈ ctx.closureTargets, t ∈ ctx.program.decls)
    (out closure : FVarId) (k : AbiKind) {code : List Instruction} (actual : Array AbiKind)
    (argOK : InstrsOps (Traced ctx.program) code) :
    InstrsOps (Traced ctx.program) (compileClosureDispatch ctx out closure k code actual) := by
  unfold compileClosureDispatch
  refine opsAppend.mpr ⟨chain ?_ ?_, by simp [InstrsOps, InstrOps]⟩
  · unfold compileClosureFallback
    split
    · refine opsAppend.mpr ⟨opsAppend.mpr ⟨by simp [InstrsOps, InstrOps],?_⟩,by simp [InstrsOps, InstrOps]⟩
      apply opsMap
      rintro ⟨inst,kind⟩ h
      dsimp only
      split
      · trivial
      · exact atMem argOK inst (List.of_mem_zip h).1
    · trivial
  · intro row member
    obtain ⟨t,mt,ht⟩ := List.mem_flatMap.mp member
    unfold compileClosureCandidatesForTarget at ht
    cases params : declarationParameterKinds? ctx.program t with
    | none => rw [params] at ht; cases ht
    | some ks =>
      rw [params] at ht
      dsimp only at ht
      split at ht
      · cases ht
      obtain ⟨_,_,atRow⟩ := List.mem_filterMap.mp ht
      exact candidate (all t (Array.mem_toList_iff.mp mt)) params argOK atRow

private theorem applyArgs {expected : Array AbiKind} {a : List Instruction × Array AbiKind}
    (h : applyArguments expected = some a) : InstrsOps (Traced p) a.1 := by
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

private theorem excess (n k : Nat) : InstrsOps (Traced p) (applyExcess n k) := by
  unfold applyExcess
  exact opsAppend.mpr ⟨opsAppend.mpr ⟨⟨trivial,trivial⟩, opsMap fun _ _ => trivial⟩, trivial,trivial,trivial⟩

private theorem applyRow (mem : d ∈ p.decls) (params : declarationParameterKinds? p d = some ks)
    {n fixed : Nat} {row : Row} (h : applyCandidateAt n d ks fixed = some row) :
    RowChecked p row := by
  unfold applyCandidateAt at h
  dsimp only at h
  cases ha : applyArguments (ks.extract fixed (fixed + min n (ks.size - fixed))) with
  | none => rw [ha] at h; cases h
  | some a =>
    rw [ha] at h
    simp only [Bind.bind, Option.bind] at h
    have argOK := applyArgs (p := p) ha
    split at h
    · cases hc : compileClosureCandidateAt applyErasedId applyClosureId .erased a.1 a.2 d ks fixed with
      | none => rw [hc] at h; cases h
      | some q =>
        rw [hc] at h
        dsimp only at h
        obtain ⟨test,body⟩ := candidate mem params argOK hc
        have padded : InstrsOps (Traced p) (q.2 ++ [.i32Const .tobject 0, .localSet applyResultId]) :=
          opsAppend.mpr ⟨body,trivial,trivial,trivial⟩
        split at h <;> cases h
        · exact ⟨test,opsAppend.mpr ⟨padded,excess _ _⟩⟩
        · exact ⟨test,padded⟩
    · cases hc : compileClosureCandidateAt applyResultId applyClosureId .tobject a.1 a.2 d ks fixed with
      | none => rw [hc] at h; cases h
      | some q =>
        rw [hc] at h
        dsimp only at h
        obtain ⟨test,body⟩ := candidate mem params argOK hc
        split at h <;> cases h
        · exact ⟨test,opsAppend.mpr ⟨body,excess _ _⟩⟩
        · exact ⟨test,body⟩

theorem applyBody (p : ImpureProgram) (n : Nat) :
    InstrsOps (Traced p) (applyFunction p p.decls n).body := by
  unfold applyFunction
  dsimp only
  refine opsAppend.mpr ⟨?_,trivial,trivial,trivial⟩
  rw [compileClosureCandidateChain_eq]
  refine chain ⟨trivial,trivial⟩ ?_
  intro row mem
  obtain ⟨t,mt,ht⟩ := List.mem_flatMap.mp mem
  cases params : declarationParameterKinds? p t with
  | none => rw [params] at ht; cases ht
  | some ks =>
    rw [params] at ht
    dsimp only at ht
    obtain ⟨_,_,atRow⟩ := List.mem_filterMap.mp ht
    exact applyRow (Array.mem_toList_iff.mp mt) params atRow

end Fir.Compiler.LinkCoverageGeneral.CoreCoverage
