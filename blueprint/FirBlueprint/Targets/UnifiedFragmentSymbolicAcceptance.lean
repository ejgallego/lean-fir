import FirBlueprint.Targets.UnifiedFragmentStackAcceptance
import FirBlueprint.Targets.UnifiedFragmentCallAcceptance
import FirBlueprint.Targets.SymbolicValidatorEquations
import FirBlueprint.Targets.CoreFragmentAcceptance

open Lean Fir.Wasm
open FirBlueprint.Targets (symbolicValidatorLocalGet symbolicValidatorLocalSet symbolicValidatorCall
  symbolicValidatorReturn)
open private FirBlueprint.Targets.CoreFragment.symbolicStep from FirBlueprint.Targets.CoreFragmentAcceptance

namespace FirBlueprint.Targets.UnifiedFragment

private def liveStack (live : Bool) (s : OperandStack) : Option OperandStack := if live then some s else none

private theorem popCompatible (name : Name) (base : OperandStack) {ks es} (fits : Compatible ks es) :
    popKinds name (base ++ ks) es = .ok base := by
  have pairs : (ks.zip es).all (fun (a, e) => a.leanCompatible e) = true := by
    induction fits with
    | nil => rfl
    | cons hd _ ih => simp [hd, ih]
  simp [popKinds, stackMatches, fits.length_eq, pairs, pure, Except.pure]

private abbrev LocalLookup (locals : LocalKinds) (ctx : CheckContext) :=
  ∀ {id k}, findLocalKind? locals id = some k → ctx.localKind? id = some k

private theorem checkRead {ctx : CheckContext} {id k} (slot : ctx.localKind? id = some k)
    (live : Bool) (s : OperandStack) :
    checkInstruction ctx (liveStack live s) (.localGet id) = .ok { fallthrough := liveStack live (s ++ [k]) } := by
  rw [symbolicValidatorLocalGet, slot]
  cases live <;> rfl

private theorem checkWrite {ctx : CheckContext} {id k e} (slot : ctx.localKind? id = some e)
    (fits : k.leanCompatible e = true) (live : Bool) (s : OperandStack) :
    checkInstruction ctx (liveStack live (s ++ [k])) (.localSet id) = .ok { fallthrough := liveStack live s } := by
  rw [symbolicValidatorLocalSet, slot]
  have pop := popCompatible ctx.function.name s (List.Forall₂.cons fits .nil)
  cases live <;> simp [liveStack, pop, Bind.bind, Except.bind, pure, Except.pure]

private theorem checkConst32 (ctx : CheckContext) {k : AbiKind} (width : k.valueType = .i32)
    (n : UInt32) (live : Bool) (s : OperandStack) :
    checkInstruction ctx (liveStack live s) (.i32Const k n) = .ok { fallthrough := liveStack live (s ++ [k]) } := by
  rw [checkInstruction]
  cases live <;> simp [liveStack, width, Bind.bind, Except.bind, pure, Except.pure] <;> rfl

private theorem checkConst64 (ctx : CheckContext) {k : AbiKind} (width : k.valueType = .i64)
    (n : UInt64) (live : Bool) (s : OperandStack) :
    checkInstruction ctx (liveStack live s) (.i64Const k n) = .ok { fallthrough := liveStack live (s ++ [k]) } := by
  rw [checkInstruction]
  cases live <;> simp [liveStack, width, Bind.bind, Except.bind, pure, Except.pure] <;> rfl

private theorem checkCall {ctx : CheckContext} {target sig ks}
    (found : ctx.callSignature? target = some sig) (fits : Compatible ks sig.params.toList)
    (live : Bool) :
    checkInstruction ctx (liveStack live ks) (.call target) =
      .ok { fallthrough := liveStack live sig.results.toList } := by
  rw [symbolicValidatorCall, found]
  have pop : popKinds ctx.function.name ks sig.params.toList = .ok [] := popCompatible _ [] fits
  cases live <;> simp [liveStack, pop, Bind.bind, Except.bind, pure, Except.pure]

private theorem OperandTape.checked {ctx : CheckContext} {locals tape kinds} (read : OperandTape locals tape kinds)
    (rows : LocalLookup locals ctx) (live : Bool) (s : OperandStack) (rest : List Instruction) :
    checkInstructions ctx (liveStack live s) (tape ++ rest) =
      checkInstructions ctx (liveStack live (s ++ kinds)) rest := by
  induction read generalizing s with
  | nil => simp
  | @erased tape ks _ ih =>
    rw [List.cons_append, FirBlueprint.Targets.CoreFragment.symbolicStep (checkConst32 ctx rfl 0 live s)]
    rw [ih, show (s ++ [.erased]) ++ ks = s ++ (.erased :: ks) from List.append_assoc ..]
  | @read id k tape ks slot _ ih =>
    rw [List.cons_append, FirBlueprint.Targets.CoreFragment.symbolicStep (checkRead (rows slot) live s)]
    rw [ih, show (s ++ [k]) ++ ks = s ++ (k :: ks) from List.append_assoc ..]

private theorem TransferTyping.checked {ctx : CheckContext} {locals reads writes}
    (pairs : TransferTyping locals reads writes) (rows : LocalLookup locals ctx)
    (live : Bool) (s : OperandStack) (rest : List Instruction) :
    checkInstructions ctx (liveStack live s) (reads ++ writes ++ rest) =
      checkInstructions ctx (liveStack live s) rest := by
  induction pairs generalizing s rest with
  | nil => rfl
  | @cons src dst k e reads writes read write fit _ ih =>
    simp only [List.cons_append, FirBlueprint.Targets.CoreFragment.symbolicStep (checkRead (rows read) live s)]
    rw [show reads ++ (writes ++ [.localSet dst]) ++ rest = reads ++ writes ++ (.localSet dst :: rest) by
      simp [List.append_assoc], ih, FirBlueprint.Targets.CoreFragment.symbolicStep (checkWrite (rows write) fit live s)]

/-- The two sources of call signatures used by the symbolic validator. -/
structure CallLookup (p : Fir.LeanIR.ImpureProgram) (ctx : CheckContext) (tape : List Instruction) : Prop where
  named : ∀ {name sig}, CallTyping p (.declaration name) sig → ctx.callSignature? (.declaration name) = some sig
  runtime : ∀ op ∈ tape.flatMap runtimeCalls, ctx.callSignature? (.runtime op) = some op.signature

private theorem CallLookup.restrict {p ctx a b} (c : CallLookup p ctx a)
    (sub : ∀ op ∈ b.flatMap runtimeCalls, op ∈ a.flatMap runtimeCalls) : CallLookup p ctx b :=
  ⟨c.named, fun op h => c.runtime op (sub op h)⟩

private theorem ValueTyping.checked {ctx : CheckContext} {p locals kind tape}
    (val : ValueTyping p locals kind tape) (rows : LocalLookup locals ctx) (calls : CallLookup p ctx tape)
    (live : Bool) (rest : List Instruction) :
    checkInstructions ctx (liveStack live []) (tape ++ rest) =
      checkInstructions ctx (liveStack live [kind]) rest := by
  cases val with
  | const32 width => exact FirBlueprint.Targets.CoreFragment.symbolicStep (checkConst32 ctx width _ live []) _
  | const64 width => exact FirBlueprint.Targets.CoreFragment.symbolicStep (checkConst64 ctx width _ live []) _
  | @call reads args target sig k read call fit one =>
    have found : ctx.callSignature? target = some sig := by
      cases call with
      | named h ps rs => exact calls.named (.named h ps rs)
      | runtime op => exact calls.runtime _ (by simp [List.flatMap_append, runtimeCalls])
    rw [List.append_assoc, read.checked rows]
    simp only [List.nil_append, List.cons_append, FirBlueprint.Targets.CoreFragment.symbolicStep (checkCall found fit live), one]

private def LabelsFit (ctx : CheckContext) (live : Bool) (ids : List FVarId) : Prop :=
  ∀ id ∈ ids, ∃ t, ctx.findLabel? id = some t ∧ (live = true → t.stack? = some [])

private theorem LabelsFit.inner {ctx live ids} (ok : LabelsFit ctx live ids) (label : FVarId) :
    LabelsFit { ctx with labels := ⟨label, liveStack live []⟩ :: ctx.labels } live (label :: ids) := by
  intro id mem
  by_cases same : label.name = id.name
  · exact ⟨⟨label, liveStack live []⟩, by simp [CheckContext.findLabel?, same], fun e => by simp [e, liveStack]⟩
  · have ne : label ≠ id := fun eq => same (congrArg FVarId.name eq)
    obtain ⟨t, found, fits⟩ := ok id (List.mem_cons.mp mem |>.resolve_left ne.symm)
    exact ⟨t, by simpa [CheckContext.findLabel?, same] using found, fits⟩

private theorem LabelsFit.weaken {ctx ids a b} (ok : LabelsFit ctx a ids) (h : b = true → a = true) :
    LabelsFit ctx b ids := by
  intro id mem
  obtain ⟨t, found, fits⟩ := ok id mem
  exact ⟨t, found, fits ∘ h⟩

private theorem checkedBranchTest {ctx : CheckContext} {kind mode id info} {yes no : List Instruction}
    {bs cs : List FVarId} (live : Bool) (slot : ctx.localKind? id = some kind)
    (selected : supportedCaseDiscriminatorMode? kind = some mode)
    (tag : mode = .objectTag → ctx.callSignature? (.runtime .getTag) = some RuntimeOp.getTag.signature)
    (hy : checkInstructions ctx (liveStack live []) yes = .ok ⟨none, bs⟩)
    (hn : checkInstructions ctx (liveStack live []) no = .ok ⟨none, cs⟩) :
    checkInstructions ctx (liveStack live []) (caseTagTest mode id info ++ [caseTagEq mode, .ifElse yes no]) =
      .ok ⟨none, bs ++ cs⟩ := by
  have branch : checkInstruction ctx (liveStack live [.uint32]) (.ifElse yes no) = .ok ⟨none, bs ++ cs⟩ := by
    rw [checkInstruction]
    have pop : popKinds ctx.function.name [.uint32] [.uint32] = .ok [] := rfl
    cases live <;> simp only [liveStack, Bool.false_eq_true, ↓reduceIte, Option.mapM_none, Option.mapM_some,
      pop, Functor.map, Except.map, Bind.bind, Except.bind, pure, Except.pure] at hy hn ⊢ <;>
      rw [hy, hn] <;> rfl
  have last : checkInstructions ctx (liveStack live [.uint32]) [.ifElse yes no] = .ok ⟨none, bs ++ cs⟩ := by
    simp [checkInstructions_cons, checkInstructions_nil, branch, Bind.bind, Except.bind, pure, Except.pure]
  cases mode with
  | scalarUInt8 =>
    have eq : kind = .uint8 := by cases kind <;> first | rfl | contradiction
    subst kind
    have cmp : checkInstruction ctx (liveStack live [.uint8, .uint8]) .i32Eq =
        .ok { fallthrough := liveStack live [.uint32] } := by rw [checkInstruction]; cases live <;> rfl
    simp only [caseTagTest, caseTagEq, List.cons_append, List.nil_append,
      FirBlueprint.Targets.CoreFragment.symbolicStep (checkRead slot live []),
      FirBlueprint.Targets.CoreFragment.symbolicStep (checkConst32 ctx (k := .uint8) rfl (UInt32.ofNat info.cidx) live [.uint8]),
      FirBlueprint.Targets.CoreFragment.symbolicStep cmp, last]
  | objectTag =>
    have fit : kind.leanCompatible .tobject = true := by cases kind <;> first | rfl | contradiction
    have get : checkInstruction ctx (liveStack live [kind]) (.call (.runtime .getTag)) =
        .ok { fallthrough := liveStack live [.uint64] } :=
      checkCall (tag rfl) (List.Forall₂.cons fit .nil) live
    have cmp : checkInstruction ctx (liveStack live [.uint64, .uint64]) .i64Eq =
        .ok { fallthrough := liveStack live [.uint32] } := by rw [checkInstruction]; cases live <;> rfl
    simp only [caseTagTest, caseTagEq, List.cons_append, List.nil_append,
      FirBlueprint.Targets.CoreFragment.symbolicStep (checkRead slot live []),
      FirBlueprint.Targets.CoreFragment.symbolicStep get,
      FirBlueprint.Targets.CoreFragment.symbolicStep (checkConst64 ctx (k := .uint64) rfl (UInt64.ofNat info.cidx) live [.uint64]),
      FirBlueprint.Targets.CoreFragment.symbolicStep cmp, last]

/-- The production checker gives every admitted body terminal fallthrough.
Outgoing branches can only target lexical joins, including when a body
is checked after a control transfer with absent fallthrough. -/
theorem BodyTyping.checked {p locals result ids tape} (body : BodyTyping p locals result ids tape)
    (ctx : CheckContext) (rows : LocalLookup locals ctx) (calls : CallLookup p ctx tape)
    (returns : ctx.function.results = #[result]) (live : Bool) (labels : LabelsFit ctx live ids) :
    ∃ bs, checkInstructions ctx (liveStack live []) tape = .ok ⟨none, bs⟩ ∧ ∀ id ∈ bs, id ∈ ids := by
  induction body generalizing ctx live with
  | ret slot fits =>
    refine ⟨[], ?_, by simp⟩
    rw [FirBlueprint.Targets.CoreFragment.symbolicStep (checkRead (rows slot) live [])]
    cases live <;> simp [liveStack, checkInstructions_cons, checkInstructions_nil, symbolicValidatorReturn,
      returns, stackMatches, fits, Bind.bind, Except.bind, pure, Except.pure]
  | unreachable =>
    exact ⟨[], by simp [checkInstructions_cons, checkInstructions_nil, checkInstruction,
      Bind.bind, Except.bind, pure, Except.pure], by simp⟩
  | @letBind ids val k id tail value write _ ih =>
    obtain ⟨bs, run, scope⟩ := ih ctx rows (calls.restrict (fun op h => by simp [List.flatMap_append, h]))
      returns live labels
    refine ⟨bs, ?_, scope⟩
    have self : k.leanCompatible k = true := by cases k <;> rfl
    rw [List.append_assoc, value.checked rows (calls.restrict (fun op h => by simp [List.flatMap_append, h])),
      List.cons_append, List.nil_append]
    exact (FirBlueprint.Targets.CoreFragment.symbolicStep (checkWrite (rows write) self live []) tail).trans run
  | @effect ids id k op tail read fit sig _ ih =>
    obtain ⟨bs, run, scope⟩ := ih ctx rows (calls.restrict (fun o h => by simp [h]))
      returns live labels
    have known := calls.runtime op (by simp [runtimeCalls])
    have call : checkInstruction ctx (liveStack live [k]) (.call (.runtime op)) =
        .ok { fallthrough := liveStack live [] } :=
      checkCall (known.trans (congrArg some sig)) (List.Forall₂.cons fit .nil) live
    refine ⟨bs, ?_, scope⟩
    simp only [List.cons_append, List.nil_append, FirBlueprint.Targets.CoreFragment.symbolicStep (checkRead (rows read) live []),
      FirBlueprint.Targets.CoreFragment.symbolicStep call, run]
  | @branch ids id k mode info yes no read selected _ _ iy ino =>
    obtain ⟨bs, hy, ys⟩ := iy ctx rows (calls.restrict (fun op h => by simp [List.flatMap_append, runtimeCalls, h]))
      returns live labels
    obtain ⟨cs, hn, ns⟩ := ino ctx rows (calls.restrict (fun op h => by simp [List.flatMap_append, runtimeCalls, h]))
      returns live labels
    refine ⟨bs ++ cs, checkedBranchTest live (rows read) selected ?_ hy hn, ?_⟩
    · rintro rfl
      exact calls.runtime _ (by simp [caseTagTest, runtimeCalls])
    · intro l mem
      exact (List.mem_append.mp mem).elim (ys l) (ns l)
  | @jump ids label reads writes visible args =>
    obtain ⟨t, found, active⟩ := labels label visible
    refine ⟨if live then [label] else [], ?_, ?_⟩
    · rw [args.checked rows]
      cases live <;> simp [liveStack, checkInstructions_cons, checkInstruction, found, active,
        stackEquivalent, stackMatches, checkInstructions_nil, Bind.bind, Except.bind, pure, Except.pure]
    · cases live <;> simp [visible]
  | @joinPoint ids label entry dest _ _ inner outer =>
    let nested := { ctx with labels := ⟨label, liveStack live []⟩ :: ctx.labels }
    have sub : CallLookup p ctx entry := calls.restrict (fun op h => by simp [runtimeCalls, h])
    obtain ⟨bs, hi, inside⟩ := inner nested rows ⟨sub.named, sub.runtime⟩ returns live (labels.inner label)
    let caught := bs.any (·.name == label.name)
    let rest := bs.filter (·.name != label.name)
    have block : checkInstruction ctx (liveStack live []) (.block label entry) =
        .ok ⟨liveStack (caught && live) [], rest⟩ := by
      rw [checkInstruction]
      change checkInstructions nested (liveStack live []) entry >>= _ = _
      rw [hi]
      cases live <;> cases hc : bs.any (·.name == label.name) <;>
        simp [liveStack, caught, rest, hc, Bind.bind, Except.bind, pure, Except.pure]
    obtain ⟨cs, hd, outside⟩ := outer ctx rows (calls.restrict (fun op h => by simp [h]))
      returns (caught && live) (labels.weaken fun h => by cases live <;> simp_all)
    refine ⟨rest ++ cs, ?_, ?_⟩
    · simp [checkInstructions_cons, block, hd, Bind.bind, Except.bind, pure, Except.pure]
    · intro id mem
      rcases List.mem_append.mp mem with old | new
      · obtain ⟨m, neq⟩ := List.mem_filter.mp old
        rcases List.mem_cons.mp (inside id m) with eq | out
        · simp [eq] at neq
        · exact out
      · exact outside id new

end FirBlueprint.Targets.UnifiedFragment
