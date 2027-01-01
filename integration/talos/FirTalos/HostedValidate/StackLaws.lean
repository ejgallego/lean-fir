import FirTalos.HostedValidate.Stack

set_option autoImplicit false

namespace FirTalos.HostedValidate

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Emit.TailCall Fir.Wasm.Emit.CachedExport
open FirTalos FirTalos.HostedSteps

open private bind_success from FirTalos.HostedEntry
open private forIn_list_cons forIn_list_congr forIn_list_except_ok_iff
  checkInstrImmediates step2_body_eq_checkInstrImmediates
  checkBranchDepth_of_function
  from FirTalos.HostedProtocolRoutedAdapt
open private firstDuplicateIndexed?_none_nodup declarationNames_nodup validator_bind_ok
  shape_throw
  from Fir.Wasm.Validate
open Fir.Wasm (validateModuleShapeWithIndex firstDuplicateIndexed? checkUnaryPhysical
  checkBinaryPhysical checkLoadPhysical checkStorePhysical)
open private checkInstructions_unindexed_eq_indexed from FirTalos.TailCallRefinementSim
open Fir.Wasm.Emit.TailCall (zeroValue)
open Fir.Wasm.Emit.TailCall (AssignmentFlow AssignmentFlow.fallthrough
  AssignmentFlow.needsInitialization parameterAssignments localInitializations
  localsNeedingInitialization analyzeInstructions analyzeInstruction)
open Fir.Wasm.Emit.TailCall (freshLoopLabel rewriteInstructions rewriteInstruction
  containsDirectSelfTailCall functionBodyFallsThrough)
open Fir.Wasm.Emit.TailCall (restartInstructions)
open Fir.Wasm.Emit.CachedExport (routeOne)

/-! ## Part 2: `StrictBody` for Lowered, Tail-Call-Rewritten, and Routed Modules -/

/-! ### 2A. `StrictFlow` congruence and label-weakening combinators -/

private theorem physSig?_congr {m₁ m₂ : Fir.Wasm.Module} {fn₁ fn₂ : Fir.Wasm.Function}
    {inst : Fir.Wasm.Instruction} {ins outs : List Wasm.ValueType}
    (hMem : m₁.memory = m₂.memory)
    (hGlob : m₁.globalKinds = m₂.globalKinds)
    (hCall : ∀ t sig, m₁.callSignature? t = some sig → m₂.callSignature? t = some sig)
    (hLoc : fn₁.params.toList ++ fn₁.locals.toList = fn₂.params.toList ++ fn₂.locals.toList)
    (hSig : physSig? m₁ fn₁ inst = some (ins, outs)) :
    physSig? m₂ fn₂ inst = some (ins, outs) := by
  cases inst
  case localGet x | localGetObject x | localSet x =>
      simpa [physSig?, hLoc] using hSig
  case globalGet idx k | globalSet idx k =>
      simpa [physSig?, hGlob] using hSig
  case call t =>
      simp only [physSig?] at hSig ⊢
      obtain ⟨sig, hS, hEq⟩ := Option.map_eq_some_iff.mp hSig
      rw [hCall t sig hS]
      simp [hEq]
  all_goals (simp only [physSig?, hMem] at hSig ⊢; exact hSig)

private theorem strictFlow_congr
    {m₁ m₂ : Fir.Wasm.Module} {fn₁ fn₂ : Fir.Wasm.Function}
    {ls₁ ls₂ : LabelContext} {stk out : List Wasm.ValueType}
    {code : List Fir.Wasm.Instruction}
    (hMem : m₁.memory = m₂.memory)
    (hGlob : m₁.globalKinds = m₂.globalKinds)
    (hCall : ∀ t sig, m₁.callSignature? t = some sig → m₂.callSignature? t = some sig)
    (hLoc : fn₁.params.toList ++ fn₁.locals.toList = fn₂.params.toList ++ fn₂.locals.toList)
    (hRes : fn₁.results = fn₂.results)
    (hLbl : ∀ lbl, (findLabel? ls₁ lbl).isSome = true → (findLabel? ls₂ lbl).isSome = true)
    (hFlow : StrictFlow m₁ fn₁ ls₁ stk code out) :
    StrictFlow m₂ fn₂ ls₂ stk code out := by
  induction hFlow generalizing ls₂ with
  | nil => exact .nil
  | flat hSig hRest ih =>
      exact .flat (physSig?_congr hMem hGlob hCall hLoc hSig) (ih hLbl)
  | @block ls lbl b rest stk out hB hRest ihB ihR =>
      refine .block (ihB ?_) (ihR hLbl)
      intro x hx
      simp only [findLabel?] at hx ⊢
      cases hEq : (lbl.name == x.name) <;> simp only [hEq, ↓reduceIte, Option.isSome_some,
        Option.isSome_map, Bool.false_eq_true] at hx ⊢
      exact hLbl x hx
  | @loop ls lbl b rest stk out hB hRest ihB ihR =>
      refine .loop (ihB ?_) (ihR hLbl)
      intro x hx
      simp only [findLabel?] at hx ⊢
      cases hEq : (lbl.name == x.name) <;> simp only [hEq, ↓reduceIte, Option.isSome_some,
        Option.isSome_map, Bool.false_eq_true] at hx ⊢
      exact hLbl x hx
  | @ifElse ls thn els rest pre out hT hE hRest ihT ihE ihR =>
      have hSub : ∀ x, (findLabel? (none :: ls) x).isSome = true →
          (findLabel? (none :: ls₂) x).isSome = true := by
        intro x hx
        simp only [findLabel?, Option.isSome_map] at hx ⊢
        exact hLbl x hx
      exact .ifElse (ihT hSub) (ihE hSub) (ihR hLbl)
  | br hL hRest ihR =>
      exact .br (hLbl _ hL) (ihR hLbl)
  | ret hRest ihR =>
      rw [hRes]
      exact .ret (ihR hLbl)
  | unreachable hRest ihR =>
      exact .unreachable (ihR hLbl)

private theorem strictFlow_append_of_flat {m : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {ls : LabelContext} {pre ins outs out : List Wasm.ValueType}
    {inst : Fir.Wasm.Instruction} {rest : List Fir.Wasm.Instruction}
    (hSig : physSig? m fn inst = some (ins, outs))
    (hRest : StrictFlow m fn ls (pre ++ outs) rest out) :
    StrictFlow m fn ls (pre ++ ins) (inst :: rest) out :=
  .flat hSig hRest

private theorem strictFlow_prepend_stack {m : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {ls : LabelContext} {extra stk out : List Wasm.ValueType}
    {code : List Fir.Wasm.Instruction}
    (hFlow : StrictFlow m fn ls stk code out)
    (hNoTerm : ∀ i ∈ code, i ≠ .ret ∧ i ≠ .unreachable ∧ ∀ l, i ≠ .br l) :
    StrictFlow m fn ls (extra ++ stk) code (extra ++ out) := by
  induction hFlow with
  | nil => exact .nil
  | @flat ls inst rest pre ins outs out hSig hRest ih =>
      have hSub : ∀ i ∈ rest, i ≠ .ret ∧ i ≠ .unreachable ∧ ∀ l, i ≠ .br l :=
        fun i hi => hNoTerm i (List.mem_cons_of_mem _ hi)
      rw [← List.append_assoc]
      exact .flat hSig (by rw [List.append_assoc]; exact ih hSub)
  | @block ls lbl b rest stk out hB hRest ihB ihR =>
      exact .block hB (ihR fun i hi => hNoTerm i (List.mem_cons_of_mem _ hi))
  | @loop ls lbl b rest stk out hB hRest ihB ihR =>
      exact .loop hB (ihR fun i hi => hNoTerm i (List.mem_cons_of_mem _ hi))
  | @ifElse ls thn els rest pre out hT hE hRest ihT ihE ihR =>
      rw [← List.append_assoc]
      exact .ifElse hT hE (ihR fun i hi => hNoTerm i (List.mem_cons_of_mem _ hi))
  | @br ls lbl rest _ _ _ _ _ =>
      exact False.elim ((hNoTerm _ (List.mem_cons_self ..)).2.2 lbl rfl)
  | ret _ _ =>
      exact False.elim ((hNoTerm _ (List.mem_cons_self ..)).1 rfl)
  | unreachable _ _ =>
      exact False.elim ((hNoTerm _ (List.mem_cons_self ..)).2.1 rfl)

/-! ### 2B. Physical type alignment between `Spec.Check` and `Fir.Wasm.AbiKind` -/

def physOfImpure : Fir.LeanIR.ImpureType → Wasm.ValueType
  | .scalar .uint64  => .i64
  | .scalar .float32 => .f32
  | .scalar .float   => .f64
  | _                => .i32

private theorem impureType_beq_eq {a b : Fir.LeanIR.ImpureType}
    (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first
    | rfl
    | exact absurd h (by decide)
    | (rename_i s; cases s <;> exact absurd h (by decide))
    | (rename_i sa sb; cases sa <;> cases sb <;> first | rfl | exact absurd h (by decide))

private theorem fits_physOfImpure {a b : Fir.LeanIR.ImpureType}
    (h : Spec.Check.fits a b = true) : physOfImpure a = physOfImpure b := by
  cases a <;> cases b <;> first
    | rfl
    | (rename_i s; cases s <;> exact absurd h (by decide))
    | (rename_i sa sb; cases sa <;> cases sb <;> first | rfl | exact absurd h (by decide))

private theorem isObjectLike_physOfImpure {t : Fir.LeanIR.ImpureType}
    (h : t.isObjectLike = true) : physOfImpure t = .i32 := by
  cases t with
  | scalar s => cases s <;> exact absurd h (by decide)
  | _ => rfl

private theorem option_impureType_beq_eq {a b : Option Fir.LeanIR.ImpureType}
    (h : (a == b) = true) : a = b := by
  cases a with
  | none => cases b with | none => rfl | some _ => cases h
  | some ta =>
      cases b with
      | none => cases h
      | some tb => exact congrArg some (impureType_beq_eq h)

private theorem fvarId_beq_eq {a b : FVarId} (h : (a == b) = true) : a = b := by
  cases a; cases b
  exact congrArg FVarId.mk (beq_iff_eq.mp h)

private theorem list_lookup_cons_self {β : Type} (x : FVarId) (v : β) (xs : List (FVarId × β)) :
    ((x, v) :: xs).lookup x = some v := by
  have hSelf : (x == x) = true := by
    change (x.name == x.name) = true
    exact beq_self_eq_true _
  simp [List.lookup, hSelf]

private theorem list_lookup_cons_ne {β : Type} {x y : FVarId} (h : (x == y) = false)
    (v : β) (xs : List (FVarId × β)) :
    ((x, v) :: xs).lookup y = xs.lookup y := by
  have hNe : x ≠ y := by
    intro eq
    subst y
    have hSelf : (x == x) = true := by
      change (x.name == x.name) = true
      exact beq_self_eq_true _
    rw [hSelf] at h
    cases h
  have hSym : (y == x) = false := by
    cases x with
    | mk xn =>
        cases y with
        | mk yn =>
            have hName : (xn == yn) = false := by
              change (xn == yn) = false at h
              exact h
            have hNameNe : xn ≠ yn := beq_eq_false_iff_ne.mp hName
            have hNameSym : (yn == xn) = false := beq_eq_false_iff_ne.mpr hNameNe.symm
            change (yn == xn) = false
            exact hNameSym
  simp [List.lookup, hSym]

private theorem isObjectField_physOfImpure {t : Fir.LeanIR.ImpureType}
    (h : t.isObjectField = true) : physOfImpure t = .i32 := by
  cases t with
  | scalar s => cases s <;> exact absurd h (by decide)
  | _ => rfl

private theorem mayHeap_physOfImpure {t : Fir.LeanIR.ImpureType}
    (h : Spec.Check.mayHeap t = true) : physOfImpure t = .i32 := by
  cases t with
  | scalar s => cases s <;> exact absurd h (by decide)
  | _ => rfl

private theorem leanCompatible_abiKind {a b : AbiKind}
    (h : a.leanCompatible b = true) : abiKind a = abiKind b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

private theorem refines_abiKind {a b : AbiKind}
    (h : a.refines b = true) : abiKind a = abiKind b :=
  leanCompatible_abiKind (AbiKind.leanCompatible_of_refines h)

private theorem abiKind_impureTypeToAbiKind? {t : Fir.LeanIR.ImpureType} {k : AbiKind}
    (h : impureTypeToAbiKind? t = some k) : abiKind k = physOfImpure t := by
  cases t with
  | scalar s => cases s <;> simp [impureTypeToAbiKind?] at h <;> subst h <;> rfl
  | void => simp [impureTypeToAbiKind?] at h
  | _ => simp [impureTypeToAbiKind?] at h; subst h; rfl

private theorem checkedAbiKind_phys {e : Expr} {k : AbiKind} {t : Fir.LeanIR.ImpureType}
    (hT : ImpureType.ofExpr? e = some t) (hK : checkedAbiKind e = .ok k) :
    abiKind k = physOfImpure t ∧ t ≠ .void := by
  unfold checkedAbiKind at hK
  have hA := Fir.Wasm.abiKind?_eq_impureType_ofExpr? e t hT
  simp only [Fir.Wasm.abiKind, hA, Bind.bind, Except.bind] at hK
  cases hImp : impureTypeToAbiKind? t with
  | none =>
      simp [hImp, throw, throwThe, MonadExceptOf.throw] at hK
  | some k' =>
      simp only [hImp, pure, Except.pure, Except.ok.injEq] at hK
      subst hK
      refine ⟨abiKind_impureTypeToAbiKind? hImp, ?_⟩
      intro hV; subst hV; simp [impureTypeToAbiKind?] at hImp

private theorem checkedAbiKind?_phys {e : Expr} {k? : Option AbiKind} {t : Fir.LeanIR.ImpureType}
    (hT : ImpureType.ofExpr? e = some t) (hK : checkedAbiKind? e = .ok k?) :
    k? = impureTypeToAbiKind? t := by
  unfold checkedAbiKind? at hK
  rw [Fir.Wasm.abiKind?_eq_impureType_ofExpr? e t hT] at hK
  exact (Except.ok.inj hK).symm

private theorem checkedDeclarationParamKind_phys {prog : ImpureProgram}
    {d : LCNF.Decl .impure} {p : LCNF.Param .impure} {k : AbiKind}
    {t : Fir.LeanIR.ImpureType}
    (hT : ImpureType.ofExpr? p.type = some t)
    (hK : checkedDeclarationParamKind prog d p = .ok k) :
    abiKind k = physOfImpure t := by
  unfold checkedDeclarationParamKind at hK
  obtain ⟨k?, hK?, hRet⟩ := bind_success hK
  have hEq := checkedAbiKind?_phys hT hK?
  subst hEq
  cases hImp : impureTypeToAbiKind? t with
  | none =>
      simp only [hImp, pure, Except.pure, Except.ok.injEq] at hRet
      subst hRet
      cases t with
      | void => rfl
      | scalar s => cases s <;> simp [impureTypeToAbiKind?] at hImp
      | _ => simp [impureTypeToAbiKind?] at hImp
  | some kt =>
      simp only [hImp, pure, Except.pure, Except.ok.injEq] at hRet
      by_cases hEr : erasedOnlyParameter prog d p = true
      · simp only [hEr, ↓reduceIte] at hRet; subst hRet
        have hCarr : erasedParameterCarrierType p.type = true := by
          unfold erasedOnlyParameter at hEr
          exact (Bool.and_eq_true _ _ |>.mp hEr).1
        have hObj : t = .tobject ∨ t = .tagged := by
          generalize p.type = e at hT hCarr
          unfold ImpureType.ofExpr? at hT
          split at hT <;> cases hT <;> first
            | exact .inl rfl | exact .inr rfl | exact False.elim (by cases hCarr)
        rcases hObj with rfl | rfl <;> rfl
      · simp only [hEr, Bool.false_eq_true, ↓reduceIte] at hRet; subst hRet
        exact abiKind_impureTypeToAbiKind? hImp

private theorem checkedJoinParamKind_phys {jd : LCNF.FunDecl .impure}
    {p : LCNF.Param .impure} {k : AbiKind} {t : Fir.LeanIR.ImpureType}
    (hT : ImpureType.ofExpr? p.type = some t)
    (hK : checkedJoinParamKind jd p = .ok k) :
    abiKind k = physOfImpure t := by
  unfold checkedJoinParamKind at hK
  obtain ⟨k0, hK0, hRet⟩ := bind_success hK
  have hP := (checkedAbiKind_phys hT hK0).1
  simp only [pure, Except.pure, Except.ok.injEq] at hRet
  split at hRet
  · next hC =>
      subst hRet
      have hTo : k0 = .tobject := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hC).1
      rw [← hP, hTo]; rfl
  · subst hRet; exact hP

private theorem boxResultKind_phys (e : Expr) (k : AbiKind) (h : abiKind k = .i32) :
    abiKind (boxResultKind e k) = .i32 := by
  unfold boxResultKind
  split <;> first | rfl | exact h | (split <;> first | rfl | (split <;> first | rfl | exact h))

private theorem letValueKind_phys {g : Spec.Check.Context} {ld : LCNF.LetDecl .impure}
    {k : AbiKind} {t : Fir.LeanIR.ImpureType}
    (hT : ImpureType.ofExpr? ld.type = some t)
    (hK : letValueKind ld = .ok k)
    (hLD : Spec.Check.letDecl g t ld.value = .ok ()) :
    abiKind k = physOfImpure t := by
  unfold letValueKind at hK
  cases hV : ld.value with
  | erased =>
      rw [hV] at hK hLD
      simp only [pure, Except.pure, Except.ok.injEq] at hK; subst hK
      unfold Spec.Check.letDecl at hLD
      replace hLD := Spec.Check.after_require hLD
      simp only [Spec.Check.requireThat] at hLD
      split at hLD
      · next hC =>
          rcases Bool.or_eq_true _ _ |>.mp hC with hTag | hFit
          · have hEq : t = .tagged := impureType_beq_eq hTag; subst hEq; rfl
          · exact fits_physOfImpure hFit
      · cases hLD
  | reset _ _ =>
      rw [hV] at hLD
      unfold Spec.Check.letDecl at hLD
      replace hLD := Spec.Check.after_require hLD
      simp [throw, throwThe, MonadExceptOf.throw] at hLD
  | box e x =>
      rw [hV] at hK hLD
      obtain ⟨k0, hK0, hRet⟩ := bind_success hK
      simp only [pure, Except.pure, Except.ok.injEq] at hRet; subst hRet
      have hP0 := (checkedAbiKind_phys hT hK0).1
      unfold Spec.Check.letDecl at hLD
      replace hLD := Spec.Check.after_require hLD
      simp only [Spec.Check.classify] at hLD
      cases hET : ImpureType.ofExpr? e with
      | none => simp [hET, bind, Except.bind] at hLD
      | some te =>
          simp only [hET, bind, Except.bind] at hLD
          cases te with
          | scalar st =>
              simp only at hLD
              obtain ⟨_, _, hLD2⟩ := bind_success hLD
              obtain ⟨_, _, hLD3⟩ := bind_success hLD2
              simp only [Spec.Check.requireThat] at hLD3
              cases hBT : st.boxIsTagged g.arch <;>
                simp only [hBT, ↓reduceIte, Bool.false_eq_true] at hLD3 <;>
                (split at hLD3
                 · next hFit =>
                     have hPT : physOfImpure t = .i32 := (fits_physOfImpure hFit).symm
                     rw [hPT] at hP0 ⊢
                     exact boxResultKind_phys e k0 hP0
                 · cases hLD3)
          | _ => simp [throw, throwThe, MonadExceptOf.throw] at hLD
  | _ =>
      rw [hV] at hK
      exact (checkedAbiKind_phys hT hK).1

private theorem effectiveLetValueKind_phys {g : Spec.Check.Context}
    {prog : ImpureProgram} {ld : LCNF.LetDecl .impure}
    {k : AbiKind} {t : Fir.LeanIR.ImpureType}
    (hT : ImpureType.ofExpr? ld.type = some t)
    (hK : effectiveLetValueKind prog ld = .ok k)
    (hLD : Spec.Check.letDecl g t ld.value = .ok ()) :
    abiKind k = physOfImpure t := by
  unfold effectiveLetValueKind at hK
  obtain ⟨kDecl, hDecl, hRest⟩ := bind_success hK
  have hP := letValueKind_phys hT hDecl hLD
  cases hV : ld.value with
  | fap name args =>
      rw [hV] at hRest
      cases hFind : prog.findDecl? name with
      | none => simp [hFind, throw, throwThe, MonadExceptOf.throw] at hRest
      | some target =>
          simp only [hFind] at hRest
          cases hEff : effectiveDeclarationResultKind? target with
          | none => simp [hEff, throw, throwThe, MonadExceptOf.throw] at hRest
          | some act =>
              simp only [hEff] at hRest
              by_cases hC : act.leanCompatible kDecl = true
              · simp only [hC, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hRest
                subst hRest
                exact (leanCompatible_abiKind hC).trans hP
              · simp [hC, throw, throwThe, MonadExceptOf.throw] at hRest
  | _ =>
      rw [hV] at hRest
      simp only [pure, Except.pure, Except.ok.injEq] at hRest
      subst hRest; exact hP

private theorem effectiveDeclarationResultKind?_phys {d : LCNF.Decl .impure}
    {k : AbiKind} {t : Fir.LeanIR.ImpureType}
    (hT : ImpureType.ofExpr? d.type = some t)
    (hK : effectiveDeclarationResultKind? d = some k) :
    abiKind k = physOfImpure t ∧ t ≠ .void := by
  unfold effectiveDeclarationResultKind? at hK
  rw [Fir.Wasm.abiKind?_eq_impureType_ofExpr? d.type t hT] at hK
  cases hImp : impureTypeToAbiKind? t with
  | none => simp [hImp, bind, Option.bind] at hK
  | some declK =>
      have hNeVoid : t ≠ .void := by intro hV; subst hV; simp [impureTypeToAbiKind?] at hImp
      have hPDecl := abiKind_impureTypeToAbiKind? hImp
      simp only [hImp, bind, Option.bind] at hK
      by_cases hTo : (declK != .tobject) = true
      · simp only [hTo, ↓reduceIte, pure, Option.some.injEq] at hK
        subst hK; exact ⟨hPDecl, hNeVoid⟩
      · have hEqTo : declK = .tobject := by cases declK <;> simp_all
        subst hEqTo
        simp only [hTo, Bool.false_eq_true, ↓reduceIte] at hK
        cases hV : d.value with
        | extern _ =>
            simp only [hV, pure, Option.some.injEq] at hK
            subst hK; exact ⟨hPDecl, hNeVoid⟩
        | code body =>
            simp only [hV] at hK
            split at hK
            · split at hK
              · next act _ =>
                  by_cases hRef : act.refines .tobject = true
                  · simp only [hRef, ↓reduceIte, Option.some.injEq] at hK
                    subst hK; exact ⟨(refines_abiKind hRef).trans hPDecl, hNeVoid⟩
                  · simp only [hRef, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hK
                    subst hK; exact ⟨hPDecl, hNeVoid⟩
              · simp only [pure, Option.some.injEq] at hK; subst hK; exact ⟨hPDecl, hNeVoid⟩
            · simp only [pure, Option.some.injEq] at hK; subst hK; exact ⟨hPDecl, hNeVoid⟩

private theorem effectiveDeclarationResultKind?_of_nonvoid {d : LCNF.Decl .impure}
    {t : Fir.LeanIR.ImpureType}
    (hT : ImpureType.ofExpr? d.type = some t) (hNV : t ≠ .void) :
    ∃ k, effectiveDeclarationResultKind? d = some k ∧ abiKind k = physOfImpure t := by
  cases hImp : impureTypeToAbiKind? t with
  | none =>
      exfalso; cases t with
      | void => exact hNV rfl
      | scalar s => cases s <;> simp [impureTypeToAbiKind?] at hImp
      | _ => simp [impureTypeToAbiKind?] at hImp
  | some declK =>
      have hIsSome : (effectiveDeclarationResultKind? d).isSome = true := by
        unfold effectiveDeclarationResultKind?
        rw [Fir.Wasm.abiKind?_eq_impureType_ofExpr? d.type t hT, hImp]
        simp only [bind, Option.bind]
        split
        · rfl
        · cases d.value with
          | extern _ => rfl
          | code body =>
              dsimp only
              split
              · split
                · split <;> rfl
                · rfl
              · rfl
      obtain ⟨k, hK⟩ := Option.isSome_iff_exists.mp hIsSome
      exact ⟨k, hK, (effectiveDeclarationResultKind?_phys hT hK).1⟩

private theorem produced_phys {g : Spec.Check.Context} {a : Fir.LeanIR.WordSize}
    {v : LCNF.LetValue .impure} {t : Fir.LeanIR.ImpureType}
    (hLD : Spec.Check.letDecl g t v = .ok ()) :
    physOfImpure (Spec.Check.produced a v t) = physOfImpure t := by
  cases v with
  | lit l =>
      cases l with
      | nat n =>
          unfold Spec.Check.letDecl at hLD
          replace hLD := Spec.Check.after_require hLD
          simp only [Spec.Check.requireThat] at hLD
          by_cases hN : n ≤ g.arch.maxTaggedPayload <;>
            simp only [hN, ↓reduceIte] at hLD <;>
            (split at hLD
             · next hFit =>
                 have hPT : physOfImpure t = .i32 := (fits_physOfImpure hFit).symm
                 rw [hPT]; simp only [Spec.Check.produced]; split <;> rfl
             · cases hLD)
      | _ => rfl
  | box e x =>
      unfold Spec.Check.letDecl at hLD
      replace hLD := Spec.Check.after_require hLD
      simp only [Spec.Check.classify] at hLD
      cases hET : ImpureType.ofExpr? e with
      | none => simp [hET, bind, Except.bind] at hLD
      | some te =>
          simp only [hET, bind, Except.bind] at hLD
          cases te with
          | scalar st =>
              simp only at hLD
              obtain ⟨_, _, hLD2⟩ := bind_success hLD
              obtain ⟨_, _, hLD3⟩ := bind_success hLD2
              simp only [Spec.Check.requireThat] at hLD3
              cases hBT : st.boxIsTagged g.arch <;>
                simp only [hBT, ↓reduceIte, Bool.false_eq_true] at hLD3 <;>
                (split at hLD3
                 · next hFit =>
                     have hPT : physOfImpure t = .i32 := (fits_physOfImpure hFit).symm
                     rw [hPT]; simp only [Spec.Check.produced, hET]
                     cases st.boxIsTagged a <;> rfl
                 · cases hLD3)
          | _ => simp [throw, throwThe, MonadExceptOf.throw] at hLD
  | ctor info xs =>
      unfold Spec.Check.letDecl at hLD
      replace hLD := Spec.Check.after_require hLD
      dsimp only at hLD
      obtain ⟨_, _, hLD2⟩ := bind_success hLD
      obtain ⟨_, _, hLD3⟩ := bind_success hLD2
      simp only [Spec.Check.requireThat] at hLD3
      split at hLD3
      · next hFit =>
          have hF := fits_physOfImpure hFit
          simpa [Spec.Check.produced] using hF
      · cases hLD3
  | pap f xs =>
      unfold Spec.Check.letDecl at hLD
      replace hLD := Spec.Check.after_require hLD
      dsimp only at hLD
      cases hFind : g.program.findDecl? f with
      | none => simp [hFind, throw, throwThe, MonadExceptOf.throw] at hLD
      | some target =>
          simp only [hFind] at hLD
          obtain ⟨_, _, hLD2⟩ := bind_success hLD
          obtain ⟨_, _, hLD3⟩ := bind_success hLD2
          simp only [Spec.Check.requireThat] at hLD3
          split at hLD3
          · next hFit => simpa [Spec.Check.produced] using fits_physOfImpure hFit
          · cases hLD3
  | _ => rfl

/-! ### 2C. Helpers for `checkInstructions`, `lower`, and `compileCode` inversion -/

private theorem checkInstructions_append_inv {ctx : CheckContext} {stk? : Option OperandStack}
    {p q : List Fir.Wasm.Instruction} {flow : Flow}
    (h : checkInstructions ctx stk? (p ++ q) = .ok flow) :
    ∃ f1 f2, checkInstructions ctx stk? p = .ok f1 ∧
      checkInstructions ctx f1.fallthrough q = .ok f2 := by
  induction p generalizing stk? flow with
  | nil =>
      exact ⟨{ fallthrough := stk?, branches := [] }, flow, rfl, h⟩
  | cons inst rest ih =>
      rw [List.cons_append, checkInstructions_cons] at h
      obtain ⟨f1, h1, hNext⟩ := bind_success h
      obtain ⟨f2, h2, hEq⟩ := bind_success hNext
      obtain ⟨fa, fb, hFa, hFb⟩ := ih h2
      refine ⟨⟨fa.fallthrough, f1.branches ++ fa.branches⟩, fb, ?_, hFb⟩
      rw [checkInstructions_cons, h1]
      simp only [bind, Except.bind, hFa, pure, Except.pure]

private theorem checkInstruction_runtime_callSignature? {raw : Fir.Wasm.Module}
    {fn : Fir.Wasm.Function} {ts : List LabelTarget} {stk? : Option OperandStack}
    {op : RuntimeOp} {flow : Flow}
    (_hVal : Fir.Wasm.validateModule raw = .ok ())
    (hChk : checkInstruction { validationContext raw.checkIndex raw fn with labels := ts }
      stk? (.call (.runtime op)) = .ok flow) :
    raw.callSignature? (.runtime op) = some op.signature := by
  simp only [checkInstruction] at hChk
  cases hCS : ({ validationContext raw.checkIndex raw fn with labels := ts } : CheckContext).callSignature?
      (.runtime op) with
  | none => simp [hCS, throw, throwThe, MonadExceptOf.throw] at hChk
  | some sig =>
      have hIdx : raw.checkIndex.callSignature? (.runtime op) = some sig := by
        simpa [CheckContext.callSignature?, validationContext] using hCS
      rw [FirTalos.ValidateLaws.checkIndex_callSignature_eq] at hIdx
      have hSigEq : sig = op.signature := by
        simp only [Fir.Wasm.Module.callSignature?] at hIdx
        split at hIdx
        · cases hIdx; rfl
        · cases hIdx
      rw [hSigEq] at hIdx
      exact hIdx

private theorem checkInstruction_global_kind {raw : Fir.Wasm.Module}
    {fn : Fir.Wasm.Function} {ts : List LabelTarget} {stk? : Option OperandStack}
    {idx : Nat} {k : AbiKind} {flow : Flow}
    (hChk : checkInstruction { validationContext raw.checkIndex raw fn with labels := ts }
      stk? (.globalGet idx k) = .ok flow ∨
      checkInstruction { validationContext raw.checkIndex raw fn with labels := ts }
      stk? (.globalSet idx k) = .ok flow) :
    raw.globalKinds[idx]? = some k := by
  rcases hChk with hG | hS
  · simp only [checkInstruction, CheckContext.globalKinds, validationContext,
      Module.checkIndex] at hG
    cases hAt : raw.globalKinds[idx]? with
    | none => simp [hAt, throw, throwThe, MonadExceptOf.throw] at hG
    | some gk =>
        simp only [hAt] at hG
        split at hG
        · next hEq => rw [beq_iff_eq.mp hEq]
        · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hG
  · simp only [checkInstruction, CheckContext.globalKinds, validationContext,
      Module.checkIndex] at hS
    cases hAt : raw.globalKinds[idx]? with
    | none => simp [hAt, throw, throwThe, MonadExceptOf.throw] at hS
    | some gk =>
        simp only [hAt] at hS
        split at hS
        · next hEq => rw [beq_iff_eq.mp hEq]
        · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hS

private theorem checkInstruction_decl_callSignature? {raw : Fir.Wasm.Module}
    {fn : Fir.Wasm.Function} {ts : List LabelTarget} {stk? : Option OperandStack}
    {name : Name} {flow : Flow}
    (hChk : checkInstruction { validationContext raw.checkIndex raw fn with labels := ts }
      stk? (.call (.declaration name)) = .ok flow) :
    ∃ sig, raw.callSignature? (.declaration name) = some sig := by
  simp only [checkInstruction] at hChk
  cases hCS : ({ validationContext raw.checkIndex raw fn with labels := ts } : CheckContext).callSignature?
      (.declaration name) with
  | none => simp [hCS, throw, throwThe, MonadExceptOf.throw] at hChk
  | some sig =>
      have hIdx : raw.checkIndex.callSignature? (.declaration name) = some sig := by
        simpa [CheckContext.callSignature?, validationContext] using hCS
      rw [FirTalos.ValidateLaws.checkIndex_callSignature_eq] at hIdx
      exact ⟨sig, hIdx⟩

private theorem list_filterMapM_mem_source {α β ε : Type} {f : α → Except ε (Option β)}
    {xs : List α} {ys : List β} {y : β}
    (hMap : xs.filterMapM f = .ok ys) (hMem : y ∈ ys) :
    ∃ x ∈ xs, f x = .ok (some y) := by
  induction xs generalizing ys with
  | nil =>
      simp only [List.filterMapM_nil, pure, Except.pure, Except.ok.injEq] at hMap
      subst ys; cases hMem
  | cons a rest ih =>
      rw [List.filterMapM_cons] at hMap
      obtain ⟨opt, hOpt, hNext⟩ := bind_success hMap
      cases opt with
      | none =>
          obtain ⟨x, hx, hFx⟩ := ih hNext hMem
          exact ⟨x, List.mem_cons_of_mem _ hx, hFx⟩
      | some b =>
          obtain ⟨bs, hBs, hEq⟩ := bind_success hNext
          simp only [pure, Except.pure, Except.ok.injEq] at hEq
          subst ys
          rcases List.mem_cons.mp hMem with rfl | hTail
          · exact ⟨a, List.mem_cons_self .., hOpt⟩
          · obtain ⟨x, hx, hFx⟩ := ih hBs hTail
            exact ⟨x, List.mem_cons_of_mem _ hx, hFx⟩

private theorem list_filterMapM_mem_target {α β ε : Type} {f : α → Except ε (Option β)}
    {xs : List α} {ys : List β} {x : α} {y : β}
    (hMap : xs.filterMapM f = .ok ys) (hMem : x ∈ xs) (hFx : f x = .ok (some y)) :
    y ∈ ys := by
  induction xs generalizing ys with
  | nil => cases hMem
  | cons a rest ih =>
      rw [List.filterMapM_cons] at hMap
      obtain ⟨opt, hOpt, hNext⟩ := bind_success hMap
      cases opt with
      | none =>
          rcases List.mem_cons.mp hMem with rfl | hTail
          · rw [hOpt] at hFx; cases hFx
          · exact ih hNext hTail
      | some b =>
          obtain ⟨bs, hBs, hEq⟩ := bind_success hNext
          simp only [pure, Except.pure, Except.ok.injEq] at hEq
          subst ys
          rcases List.mem_cons.mp hMem with rfl | hTail
          · rw [hOpt] at hFx; cases hFx; exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (ih hBs hTail)

private theorem array_mapM_ok_iff {α β ε : Type} {f : α → Except ε β}
    {xs : Array α} {ys : Array β} :
    xs.mapM f = .ok ys ↔ xs.toList.mapM f = .ok ys.toList := by
  rw [Array.mapM_eq_mapM_toList]
  cases h : xs.toList.mapM f with
  | error e => simp [Functor.map, Except.map]
  | ok ls =>
      simp only [Functor.map, Except.map, Except.ok.injEq]
      exact ⟨fun hEq => by subst hEq; rfl, fun hEq => by rw [hEq, Array.toArray_toList]⟩

private theorem array_mapM_some_iff {α β : Type} {f : α → Option β}
    {xs : Array α} {ys : Array β} :
    xs.mapM f = some ys ↔ xs.toList.mapM f = some ys.toList := by
  rw [Array.mapM_eq_mapM_toList]
  cases h : xs.toList.mapM f with
  | none => simp
  | some ls =>
      simp only [Functor.map, Option.map_some, Option.some.injEq]
      exact ⟨fun hEq => by subst hEq; rfl, fun hEq => by rw [hEq, Array.toArray_toList]⟩

private theorem lower_functions_and_imports {prog : ImpureProgram} {raw : Fir.Wasm.Module}
    (hLower : Fir.Wasm.lower prog = .ok raw) :
    ∃ declared : Array Fir.Wasm.Function,
      prog.decls.toList.filterMapM
        (lowerDeclWithClosureCandidates prog (cachedDeclarationNames prog) none) = .ok declared.toList ∧
      raw.functions = declared ++ applyFunctions prog prog.decls declared ∧
      ∃ extImps : Array Fir.Wasm.Import,
        prog.decls.toList.filterMapM (fun decl : LCNF.Decl .impure =>
          (match decl.value with
          | .extern _ =>
              match externalImport decl with
              | .ok imp => pure (some imp)
              | .error e => throw (CompileError.abi e)
          | .code _ => pure none : Except CompileError (Option Fir.Wasm.Import))) = .ok extImps.toList ∧
        raw.imports = raw.runtimeOperations.mapIdx runtimeImport ++ extImps := by
  unfold Fir.Wasm.lower at hLower
  obtain ⟨declared, extImps, hDecl, hExt, hFresh, hOps, hModule⟩ :=
    Fir.Wasm.lowerWithClosureTargetFilter_ok_iff.mp hLower
  cases hModule
  simp only [Fir.Wasm.loweredModule, Option.map_none, Option.getD_none] at *
  refine ⟨declared, ?_, rfl, extImps, ?_, rfl⟩
  · rw [← Array.toList_filterMapM, hDecl]
    rfl
  · rw [← Array.toList_filterMapM]
    change Array.toList <$> (Array.filterMapM Fir.Wasm.externalDeclarationRow prog.decls) = _
    exact congrArg (fun v : Except CompileError (Array Fir.Wasm.Import) => v.map Array.toList) hExt

private theorem addDeclarationParams_kinds {prog : ImpureProgram} {d : LCNF.Decl .impure}
    {paramLocals : LocalKinds} {paramKinds : Array AbiKind}
    (hNd : (d.params.toList.map fun p => p.fvarId.name).Nodup)
    (hAdd : addDeclarationParams prog d [] = .ok paramLocals)
    (hKinds : checkedDeclarationParameterKinds prog d = .ok paramKinds) :
    paramLocals.reverse.map Prod.snd = paramKinds.toList ∧
      paramLocals.reverse.map Prod.fst = d.params.toList.map (·.fvarId) := by
  have hStep : ∀ (ps : List (LCNF.Param .impure)) (acc : LocalKinds) (out : LocalKinds)
      (ks : List AbiKind),
      (ps.map fun p => p.fvarId.name).Nodup →
      (∀ r ∈ acc, r.1.name ∉ ps.map fun p => p.fvarId.name) →
      ps.foldlM (fun locals param => do
        let kind ← checkedDeclarationParamKind prog d param
        return insertLocal locals param.fvarId kind) acc = .ok out →
      ps.mapM (checkedDeclarationParamKind prog d) = .ok ks →
      out = (ps.map (·.fvarId) |>.zip ks).reverse ++ acc := by
    intro ps
    induction ps with
    | nil =>
        intro acc out ks _ _ hF hM
        simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hF
        simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hM
        subst out; subst ks; rfl
    | cons p rest ih =>
        intro acc out ks hNd' hDisj hF hM
        rw [List.foldlM_cons] at hF
        obtain ⟨mid, hMid, hF'⟩ := bind_success hF
        obtain ⟨k, hK, hMidEq⟩ := bind_success hMid
        simp only [pure, Except.pure, Except.ok.injEq] at hMidEq; subst mid
        rw [List.mapM_cons] at hM
        obtain ⟨k', hK', hM1⟩ := bind_success hM
        obtain ⟨ks', hKs', hMEq⟩ := bind_success hM1
        simp only [pure, Except.pure, Except.ok.injEq] at hMEq; subst ks
        have hkEq : k' = k := Except.ok.inj (hK'.symm.trans hK); subst k'
        have hNdC := List.nodup_cons.mp (by rw [List.map_cons] at hNd'; exact hNd')
        have hFilt : acc.filter (fun entry => entry.1.name != p.fvarId.name) = acc := by
          apply List.filter_eq_self.mpr
          intro r hr
          have hNe : r.1.name ≠ p.fvarId.name := fun hEq =>
            hDisj r hr (by simp [hEq])
          simp [hNe]
        have hInsEq : insertLocal acc p.fvarId k = (p.fvarId, k) :: acc := by
          unfold insertLocal; rw [hFilt]
        rw [hInsEq] at hF'
        have hDisj' : ∀ r ∈ (p.fvarId, k) :: acc, r.1.name ∉ rest.map fun q => q.fvarId.name := by
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hr'
          · exact hNdC.1
          · intro hIn; exact hDisj r hr' (List.mem_cons_of_mem _ hIn)
        have hRes := ih ((p.fvarId, k) :: acc) out ks' hNdC.2 hDisj' hF' hKs'
        rw [hRes]; simp [List.zip_cons_cons, List.reverse_cons, List.append_assoc]
  have hAddL : d.params.toList.foldlM (fun locals param => do
      let kind ← checkedDeclarationParamKind prog d param
      return insertLocal locals param.fvarId kind) [] = .ok paramLocals := by
    simpa [addDeclarationParams, Array.foldlM_toList] using hAdd
  have hMapL : d.params.toList.mapM (checkedDeclarationParamKind prog d) = .ok paramKinds.toList := by
    exact array_mapM_ok_iff.mp hKinds
  have hOut := hStep d.params.toList [] paramLocals paramKinds.toList hNd (by simp) hAddL hMapL
  have hLen : d.params.toList.length = paramKinds.toList.length := by
    have : ∀ {α β ε : Type} {f : α → Except ε β} {xs : List α} {ys : List β},
        xs.mapM f = .ok ys → xs.length = ys.length := by
      intro α β ε f xs
      induction xs with
      | nil => intro ys h; simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h; subst ys; rfl
      | cons a tl ih =>
          intro ys h; rw [List.mapM_cons] at h
          obtain ⟨_, _, h1⟩ := bind_success h
          obtain ⟨_, h2, h3⟩ := bind_success h1
          simp only [pure, Except.pure, Except.ok.injEq] at h3; subst ys
          simp [ih h2]
    exact this hMapL
  rw [hOut, List.append_nil, List.reverse_reverse]
  constructor
  · rw [List.map_snd_zip (by simp [hLen])]
  · rw [List.map_fst_zip (by simp [hLen])]

private theorem checkedDeclarationParameterKinds_of_addDeclarationParams
    {prog : ImpureProgram} {d : LCNF.Decl .impure} {paramLocals : LocalKinds}
    (hAdd : addDeclarationParams prog d [] = .ok paramLocals) :
    ∃ paramKinds, checkedDeclarationParameterKinds prog d = .ok paramKinds := by
  have hStep : ∀ (ps : List (LCNF.Param .impure)) (acc out : LocalKinds),
      ps.foldlM (fun locals param => do
        let kind ← checkedDeclarationParamKind prog d param
        return insertLocal locals param.fvarId kind) acc = .ok out →
      ∃ ks, ps.mapM (checkedDeclarationParamKind prog d) = .ok ks := by
    intro ps
    induction ps with
    | nil => intro _ _ _; exact ⟨[], rfl⟩
    | cons p rest ih =>
        intro acc out hF
        rw [List.foldlM_cons] at hF
        obtain ⟨mid, hMid, hF'⟩ := bind_success hF
        obtain ⟨k, hK, hMidEq⟩ := bind_success hMid
        obtain ⟨ks, hKs⟩ := ih mid out hF'
        exact ⟨k :: ks, by rw [List.mapM_cons, hK]; simp [bind, Except.bind, hKs, pure, Except.pure]⟩
  have hAddL : d.params.toList.foldlM (fun locals param => do
      let kind ← checkedDeclarationParamKind prog d param
      return insertLocal locals param.fvarId kind) [] = .ok paramLocals := by
    simpa [addDeclarationParams, Array.foldlM_toList] using hAdd
  obtain ⟨ks, hKs⟩ := hStep d.params.toList [] paramLocals hAddL
  refine ⟨ks.toArray, ?_⟩
  unfold checkedDeclarationParameterKinds
  exact array_mapM_ok_iff.mpr hKs

private theorem binderNamesUnique_nodup {xs : List FVarId}
    (h : Fir.LeanIR.ImpureHygiene.BinderNamesUnique xs) :
    (xs.map fun x => x.name).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
      rw [List.map_cons, List.nodup_cons]
      have hP := List.pairwise_cons.mp h
      refine ⟨?_, ih hP.2⟩
      intro hIn
      obtain ⟨y, hy, hEq⟩ := List.mem_map.mp hIn
      exact hP.1 y hy hEq.symm

private theorem lower_decl_callSignature? {mod : Spec.Module} {raw : Fir.Wasm.Module}
    (hWF : mod.WF .bits32)
    (hLower : Fir.Wasm.lower mod.program = .ok raw)
    (hVal : Fir.Wasm.validateModule raw = .ok ())
    {target : LCNF.Decl .impure} (hMem : target ∈ mod.program.decls) :
    ∃ paramKinds sig,
      checkedDeclarationParameterKinds mod.program target = .ok paramKinds ∧
      raw.callSignature? (.declaration target.name) = some sig ∧
      sig.params = paramKinds ∧
      (∀ k, effectiveDeclarationResultKind? target = some k → sig.results = #[k]) ∧
      (effectiveDeclarationResultKind? target = none →
        ∀ rs, resultKinds target.type = .ok rs → sig.results = rs) := by
  obtain ⟨declared, hFnsMap, hFunctions, extImps, hExtsMap, hImpsEq⟩ :=
    lower_functions_and_imports hLower
  have hInit := (Fir.Compiler.Coverage.lower_success_field_equations hLower).2.1
  have hHygD := Fir.LeanIR.ImpureHygiene.declHygienic_binderNamesUnique
    (Array.all_eq_true_iff_forall_mem.mp hWF.typed.hygiene target hMem)
  have hNamesNd := declarationNames_nodup hVal
  rw [Array.toList_append, Array.toList_filterMap, Array.toList_map, List.nodup_append] at hNamesNd
  cases hValD : target.value with
  | code body =>
      have hCodeOpt : ∃ fn, lowerDeclWithClosureCandidates mod.program raw.initializers none target =
          .ok (some fn) := by
        have hRun : ∀ {α β ε : Type} {f : α → Except ε (Option β)}
            {xs : List α} {ys : List β} {x : α},
            xs.filterMapM f = .ok ys → x ∈ xs → ∃ opt, f x = .ok opt := by
          intro α β ε f xs
          induction xs with
          | nil => intro _ _ _ hM; cases hM
          | cons a tl ih =>
              intro ys x hM hIn
              rw [List.filterMapM_cons] at hM
              obtain ⟨opt, hOpt, hRest⟩ := bind_success hM
              rcases List.mem_cons.mp hIn with rfl | hTail
              · exact ⟨opt, hOpt⟩
              · cases opt with
                | none => exact ih hRest hTail
                | some b =>
                    obtain ⟨bs, hBs, _⟩ := bind_success hRest
                    exact ih hBs hTail
        obtain ⟨opt, hOpt⟩ := hRun hFnsMap (Array.mem_toList_iff.mpr hMem)
        cases opt with
        | some fn =>
            rw [← hInit] at hOpt
            exact ⟨fn, hOpt⟩
        | none =>
            unfold lowerDeclWithClosureCandidates at hOpt
            rw [hValD] at hOpt
            obtain ⟨_, _, hOpt1⟩ := bind_success hOpt
            obtain ⟨_, _, hOpt2⟩ := bind_success hOpt1
            obtain ⟨_, _, hOpt3⟩ := bind_success hOpt2
            obtain ⟨_, _, hOpt4⟩ := bind_success hOpt3
            cases hEff : effectiveDeclarationResultKind? target with
            | some k =>
                rw [hEff] at hOpt4
                obtain ⟨_, _, hOpt5⟩ := bind_success hOpt4
                simp [pure, Except.pure] at hOpt5
            | none =>
                rw [hEff] at hOpt4
                cases hRs : resultKinds target.type with
                | error error => rw [hRs] at hOpt4; cases hOpt4
                | ok rs =>
                    rw [hRs] at hOpt4
                    simp only [pure, Except.pure] at hOpt4
                    cases hOpt4
      obtain ⟨fn, hLowerD⟩ := hCodeOpt
      rw [hInit] at hLowerD
      have hFnMemDeclared : fn ∈ declared.toList :=
        list_filterMapM_mem_target hFnsMap (Array.mem_toList_iff.mpr hMem) hLowerD
      have hFnMem : fn ∈ raw.functions.toList := by
        rw [hFunctions, Array.toList_append]
        exact List.mem_append_left _ hFnMemDeclared
      obtain ⟨paramLocals, _, _, _, results, hAddP, _, _, _, hResSel, hFnName, hFnParams, hFnRes, _, _⟩ :=
        Fir.Compiler.Coverage.lowerDecl_code_success_fields hValD hLowerD
      obtain ⟨paramKinds, hPKinds⟩ := checkedDeclarationParameterKinds_of_addDeclarationParams hAddP
      have hParamNd : (target.params.toList.map fun p => p.fvarId.name).Nodup := by
        have hSub : (Fir.LeanIR.ImpureHygiene.paramIds target.params).Sublist
            (Fir.LeanIR.ImpureHygiene.declBinders target) := by
          simp [Fir.LeanIR.ImpureHygiene.declBinders, hValD]
        simpa [Fir.LeanIR.ImpureHygiene.paramIds, List.map_map, Function.comp_def] using
          binderNamesUnique_nodup (List.Pairwise.sublist hSub hHygD)
      have ⟨hMapSnd, _⟩ := addDeclarationParams_kinds hParamNd hAddP hPKinds
      have hCallSelf := Fir.Wasm.checkIndex_self_of_validateModule raw fn hVal hFnMem
      rw [FirTalos.ValidateLaws.checkIndex_callSignature_eq, hFnName] at hCallSelf
      refine ⟨paramKinds, fn.signature, hPKinds, hCallSelf, ?_, ?_, ?_⟩
      · apply Array.ext_getElem?
        intro i
        have hEqL : (fn.signature.params).toList = paramKinds.toList := by
          simp only [Fir.Wasm.Function.signature, hFnParams, Array.toList_map]
          exact hMapSnd
        simpa only [Array.getElem?_toList] using congrArg (·[i]?) hEqL
      · intro k hk
        rw [hk] at hResSel
        simp only [Fir.Wasm.Function.signature, hFnRes, hResSel]
      · intro hNone rs hRs
        rw [hNone] at hResSel
        have hEq := Except.ok.inj (hResSel.symm.trans hRs)
        simp only [Fir.Wasm.Function.signature, hFnRes, hEq]
  | extern attr =>
      have hExtRun : ∃ imp, externalImport target = .ok imp := by
        have hRun : ∀ {α β ε : Type} {f : α → Except ε (Option β)}
            {xs : List α} {ys : List β} {x : α},
            xs.filterMapM f = .ok ys → x ∈ xs → ∃ opt, f x = .ok opt := by
          intro α β ε f xs
          induction xs with
          | nil => intro _ _ _ hM; cases hM
          | cons a tl ih =>
              intro ys x hM hIn
              rw [List.filterMapM_cons] at hM
              obtain ⟨opt, hOpt, hRest⟩ := bind_success hM
              rcases List.mem_cons.mp hIn with rfl | hTail
              · exact ⟨opt, hOpt⟩
              · cases opt with
                | none => exact ih hRest hTail
                | some b =>
                    obtain ⟨bs, hBs, _⟩ := bind_success hRest
                    exact ih hBs hTail
        obtain ⟨opt, hOpt⟩ := hRun hExtsMap (Array.mem_toList_iff.mpr hMem)
        simp only [hValD] at hOpt
        cases hEI : externalImport target with
        | error e => rw [hEI] at hOpt; cases hOpt
        | ok imp => exact ⟨imp, by simp⟩
      obtain ⟨imp, hEI⟩ := hExtRun
      have hImpMemExt : imp ∈ extImps.toList := by
        apply list_filterMapM_mem_target hExtsMap (Array.mem_toList_iff.mpr hMem)
        simp [hValD, hEI, pure, Except.pure]
      have hImpMem : imp ∈ raw.imports.toList := by
        rw [hImpsEq, Array.toList_append]
        exact List.mem_append_right _ hImpMemExt
      have hImpKey := (Fir.Wasm.externalImport_names hEI).1
      have hImpDecl : imp.declaration? = some target.name := by
        simp [Fir.Wasm.Import.declaration?, hImpKey]
      have hFindImp : raw.imports.find? (·.declaration? == some target.name) = some imp := by
        cases hF : raw.imports.find? (·.declaration? == some target.name) with
        | none =>
            have hNo := Array.find?_eq_none.mp hF imp (Array.mem_toList_iff.mp hImpMem)
            simp [hImpDecl] at hNo
        | some imp' =>
            have hM' := Array.mem_of_find?_eq_some hF
            have hP0 := Array.find?_some hF
            have hP' : imp'.declaration? = some target.name := beq_iff_eq.mp hP0
            obtain ⟨i1, hi1, hAt1⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hImpMem)
            obtain ⟨i2, hi2, hAt2⟩ := Array.mem_iff_getElem.mp hM'
            by_cases hIdxEq : i1 = i2
            · subst hIdxEq; rw [hAt1] at hAt2; rw [hAt2]
            · exfalso
              have hFiltNd := hNamesNd.1
              have hDup : ¬ (raw.imports.toList.filterMap (·.declaration?)).Nodup := by
                -- Two distinct indices in raw.imports map to `some target.name`
                have hAux : ∀ (xs : List Fir.Wasm.Import) (a b : Nat) (ha : a < xs.length) (hb : b < xs.length),
                    a < b → xs[a].declaration? = some target.name → xs[b].declaration? = some target.name →
                    ¬ (xs.filterMap (·.declaration?)).Nodup := by
                  intro xs
                  induction xs with
                  | nil => intro _ _ ha; cases ha
                  | cons hd tl ih =>
                      intro a b ha hb hLt hA hB hNd
                      cases a with
                      | zero =>
                          cases b with
                          | zero => omega
                          | succ b' =>
                              simp only [List.getElem_cons_zero] at hA
                              simp only [List.getElem_cons_succ] at hB
                              simp only [List.filterMap_cons, hA, List.nodup_cons] at hNd
                              have hb' : b' < tl.length := by
                                simp only [List.length_cons] at hb
                                omega
                              exact hNd.1 (List.mem_filterMap.mpr ⟨tl[b'], List.getElem_mem hb', hB⟩)
                      | succ a' =>
                          cases b with
                          | zero => omega
                          | succ b' =>
                              simp only [List.getElem_cons_succ] at hA hB
                              have hTlNd : (tl.filterMap (·.declaration?)).Nodup := by
                                simp only [List.filterMap_cons] at hNd
                                cases hDecl : hd.declaration? with
                                | none => simpa [hDecl] using hNd
                                | some name =>
                                    have hNd' : (name :: tl.filterMap (·.declaration?)).Nodup := by
                                      simpa [hDecl] using hNd
                                    exact (List.nodup_cons.mp hNd').2
                              exact ih a' b' (by simpa using ha) (by simpa using hb) (by omega) hA hB hTlNd
                by_cases hLt : i1 < i2
                · exact hAux raw.imports.toList i1 i2 (by simpa using hi1) (by simpa using hi2) hLt
                    (by simpa [hAt1] using hImpDecl) (by simpa [hAt2] using hP')
                · exact hAux raw.imports.toList i2 i1 (by simpa using hi2) (by simpa using hi1) (by omega)
                    (by simpa [hAt2] using hP') (by simpa [hAt1] using hImpDecl)
              exact hDup hFiltNd
      have hCallDecl : raw.callSignature? (.declaration target.name) = some imp.signature := by
        simp [Fir.Wasm.Module.callSignature?, hFindImp]
      -- Unfold externalImport to match signature.params and signature.results
      unfold Fir.Wasm.externalImport at hEI
      obtain ⟨sig, hSigOk, hEIEq⟩ := bind_success hEI
      simp only [pure, Except.pure, Except.ok.injEq] at hEIEq
      have hImpSigEq : imp.signature = sig := by rw [← hEIEq]
      unfold Fir.Wasm.ExternalTypes.signature at hSigOk
      obtain ⟨pKs, hPKs, hSigOk2⟩ := bind_success hSigOk
      obtain ⟨rKs, hRKs, hSigEq⟩ := bind_success hSigOk2
      simp only [pure, Except.pure, Except.ok.injEq] at hSigEq
      have hPKsMatch : checkedDeclarationParameterKinds mod.program target = .ok pKs := by
        unfold checkedDeclarationParameterKinds
        rw [array_mapM_ok_iff]
        have hFoldL : (target.params.toList.map (·.type)).foldlM (fun params type => do
            match ← Fir.Wasm.abiKind? type with
            | some kind => pure (params.push kind)
            | none => pure (params.push AbiKind.erased)) #[] = .ok pKs := by
          rw [← Array.foldlM_toList, Array.toList_map] at hPKs
          exact hPKs
        have hConv : ∀ (ps : List (LCNF.Param .impure)) (acc out : Array AbiKind),
            (ps.map (·.type)).foldlM (fun params type => do
              match ← Fir.Wasm.abiKind? type with
              | some kind => pure (params.push kind)
              | none => pure (params.push AbiKind.erased)) acc = .ok out →
            ∃ ks, ps.mapM (checkedDeclarationParamKind mod.program target) = .ok ks ∧
              out.toList = acc.toList ++ ks := by
          intro ps
          induction ps with
          | nil =>
              intro acc out h
              simp only [List.map_nil, List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
              subst out; exact ⟨[], rfl, by simp⟩
          | cons p rest ih =>
              intro acc out h
              rw [List.map_cons, List.foldlM_cons] at h
              obtain ⟨mid, hMid, hRest⟩ := bind_success h
              obtain ⟨opt, hOpt, hMidEq⟩ := bind_success hMid
              have hParamEq : ∃ kp, checkedDeclarationParamKind mod.program target p = .ok kp ∧
                  mid = acc.push kp := by
                cases opt with
                | none =>
                    simp only [pure, Except.pure, Except.ok.injEq] at hMidEq
                    refine ⟨.erased, ?_, hMidEq.symm⟩
                    unfold checkedDeclarationParamKind checkedAbiKind?
                    simp [hOpt, bind, Except.bind, pure, Except.pure]
                | some k0 =>
                    simp only [pure, Except.pure, Except.ok.injEq] at hMidEq
                    refine ⟨k0, ?_, hMidEq.symm⟩
                    unfold checkedDeclarationParamKind checkedAbiKind?
                    have hNotEr : erasedOnlyParameter mod.program target p = false := by
                      unfold erasedOnlyParameter; rw [hValD]; simp
                    simp [hOpt, hNotEr, bind, Except.bind, pure, Except.pure]
              obtain ⟨kp, hKP, hMidP⟩ := hParamEq
              subst mid
              obtain ⟨ks, hKs, hOut⟩ := ih (acc.push kp) out hRest
              refine ⟨kp :: ks, ?_, ?_⟩
              · rw [List.mapM_cons, hKP]; simp [bind, Except.bind, hKs, pure, Except.pure]
              · simpa [Array.toList_push, List.append_assoc] using hOut
        obtain ⟨ks, hKs, hOut⟩ := hConv target.params.toList #[] pKs hFoldL
        simp only [List.nil_append] at hOut
        rw [hOut]; exact hKs
      refine ⟨pKs, imp.signature, hPKsMatch, hCallDecl, ?_, ?_, ?_⟩
      · rw [hImpSigEq, ← hSigEq]
      · intro k hk
        rw [hImpSigEq, ← hSigEq]
        unfold effectiveDeclarationResultKind? at hk
        cases hA : Fir.Wasm.abiKind? target.type with
        | error _ => simp [hA, bind, Option.bind] at hk
        | ok opt =>
            cases opt with
            | none => simp [hA, bind, Option.bind] at hk
            | some k0 =>
                simp only [hA, bind, Option.bind, hValD] at hk
                have hkEq : k = k0 := by
                  split at hk <;> (simp only [pure, Option.some.injEq] at hk; exact hk.symm)
                subst hkEq
                simp [Fir.Wasm.resultKinds, hA, bind, Except.bind, pure, Except.pure] at hRKs
                exact hRKs.symm
      · intro _ rs hRs
        rw [hImpSigEq, ← hSigEq]
        exact Except.ok.inj (hRKs.symm.trans hRs)

end FirTalos.HostedValidate
