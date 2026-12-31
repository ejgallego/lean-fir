import Fir.Compiler.LinkCoverage.Helpers

/-! Replacing runtime operations by calls. -/

namespace Fir.Compiler.LinkCoverageGeneral

open Lean
open Lean.Compiler
open Fir.LeanIR
open Fir.Wasm
open Fir.Wasm.Emit
open Fir.Wasm.Symbol
open Fir.Compiler.Contract
open Fir.Compiler.GeneralCoverage
open Fir.Compiler.RoutedCoverage
open Fir.Compiler.EncodeCoverage
open Fir.Compiler.LinkCoverage
open Internal

/-! ### Part 5.3a: Core Linkable Operation Surface & Family Partition -/

/-- Universal validation lifting under ANY structural runtime-call-to-declaration map
`f : Instruction → Instruction`: if every `.call (.runtime op)` is either kept or
replaced by `.call (.declaration nm)` with matching signature, `validateFunctionWithIndex`
is preserved! -/
abbrev IsRuntimeCallMap (lookup : RuntimeOp → Option Name) (f : Instruction → Instruction) : Prop :=
  ∀ (i : Instruction),
    match i with
    | .call (.runtime op) =>
        match lookup op with
        | some nm => f i = .call (.declaration nm)
        | none => f i = .call (.runtime op)
    | .block l b => f i = .block l (b.map f)
    | .loop l b => f i = .loop l (b.map f)
    | .ifElse t e => f i = .ifElse (t.map f) (e.map f)
    | _ => f i = i

theorem instruction_mapCalls_isRuntimeCallMap (lookup : RuntimeOp → Option Name) :
    IsRuntimeCallMap lookup (Instruction.mapCalls id lookup) := fun i => by
  cases i with
  | call t => cases t with
      | declaration _ => simp [Instruction.mapCalls]
      | runtime op => cases h : lookup op <;> simp [Instruction.mapCalls, h]
  | _ => simp [Instruction.mapCalls]

theorem collectLabels_map_runtimeCallMap (lookup : RuntimeOp → Option Name)
    (f : Instruction → Instruction) (hf : IsRuntimeCallMap lookup f) (xs : List Instruction) :
    collectLabels (xs.map f) = collectLabels xs := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ sz ih =>
      subst hSz; cases xs with
      | nil => rfl
      | cons i rest =>
          simp only [List.map_cons, collectLabels_eq_flatMap, List.flatMap_cons]
          congr 1
          · have hi := hf i
            cases i with
            | call t =>
                cases t with
                | declaration _ => rw [hi]
                | runtime op =>
                    cases hL : lookup op <;> simp only [hL] at hi <;> rw [hi] <;> simp [collectLabelsInstruction]
            | block l b =>
                rw [hi]; simp only [collectLabelsInstruction]; congr 1
                exact ih (sizeOf b) (by simp +arith) b rfl
            | loop l b =>
                rw [hi]; simp only [collectLabelsInstruction]; congr 1
                exact ih (sizeOf b) (by simp +arith) b rfl
            | ifElse t e =>
                rw [hi]; simp only [collectLabelsInstruction]; congr 1
                · exact ih (sizeOf t) (by simp +arith) t rfl
                · exact ih (sizeOf e) (by simp +arith) e rfl
            | _ => rw [hi]
          · rw [← collectLabels_eq_flatMap, ← collectLabels_eq_flatMap]
            exact ih (sizeOf rest) (by simp +arith) rest rfl

theorem noCacheGlobal_map_runtimeCallMap (lookup : RuntimeOp → Option Name)
    (f : Instruction → Instruction) (hf : IsRuntimeCallMap lookup f) (c : Nat) (xs : List Instruction)
    (h : NoCacheGlobalAccessInInstrs c xs) : NoCacheGlobalAccessInInstrs c (xs.map f) := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ sz ih =>
      subst hSz; cases xs with
      | nil => trivial
      | cons i rest =>
          rw [List.map_cons]
          have hi := hf i
          unfold NoCacheGlobalAccessInInstrs at h ⊢
          have hRest := ih (sizeOf rest) (by simp +arith) rest h.2 rfl
          cases i with
          | call t =>
              cases t with
              | declaration _ => rw [hi]; exact ⟨trivial, hRest⟩
              | runtime op => cases hL : lookup op <;> simp only [hL] at hi <;> rw [hi] <;> exact ⟨trivial, hRest⟩
          | block l b =>
              rw [hi]; exact ⟨ih (sizeOf b) (by simp +arith) b h.1 rfl, hRest⟩
          | loop l b =>
              rw [hi]; exact ⟨ih (sizeOf b) (by simp +arith) b h.1 rfl, hRest⟩
          | ifElse t e =>
              rw [hi]; exact ⟨⟨ih (sizeOf t) (by simp +arith) t h.1.1 rfl,
                ih (sizeOf e) (by simp +arith) e h.1.2 rfl⟩, hRest⟩
          | globalGet _ _ => rw [hi]; exact ⟨h.1, hRest⟩
          | globalSet _ _ => rw [hi]; exact ⟨h.1, hRest⟩
          | _ => rw [hi]; exact ⟨trivial, hRest⟩

theorem noRuntimeOp_map_runtimeCallMap_id (lookup : RuntimeOp → Option Name)
    (f : Instruction → Instruction) (hf : IsRuntimeCallMap lookup f) (xs : List Instruction)
    (h : ∀ x ∈ xs, NoRuntimeOpInstr x) : xs.map f = xs := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ sz ih =>
      subst hSz; cases xs with
      | nil => rfl
      | cons i rest =>
          rw [List.map_cons, ih (sizeOf rest) (by simp +arith) rest (fun x hx => h x (List.mem_cons_of_mem _ hx)) rfl]
          congr 1
          have hi := hf i
          have hNo := h i List.mem_cons_self
          unfold NoRuntimeOpInstr at hNo
          cases i with
          | call t =>
              cases t with
              | declaration _ => exact hi
              | runtime _ => cases hNo
          | block l b => rw [hi, ih (sizeOf b) (by simp +arith) b hNo rfl]
          | loop l b => rw [hi, ih (sizeOf b) (by simp +arith) b hNo rfl]
          | ifElse t e =>
              rw [hi, ih (sizeOf t) (by simp +arith) t hNo.1 rfl, ih (sizeOf e) (by simp +arith) e hNo.2 rfl]
          | _ => exact hi

theorem hasRuntimeOp_map_runtimeCallMap_iff (lookup : RuntimeOp → Option Name)
    (f : Instruction → Instruction) (hf : IsRuntimeCallMap lookup f) (op : RuntimeOp) (xs : List Instruction) :
    (∃ i ∈ xs.map f, HasRuntimeOpInstr op i) ↔
      lookup op = none ∧ ∃ i ∈ xs, HasRuntimeOpInstr op i := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ sz ih =>
      subst hSz; cases xs with
      | nil => simp
      | cons a rest =>
          rw [List.map_cons]
          have ha := hf a
          have hRest := ih (sizeOf rest) (by simp +arith) rest rfl
          have hOne : HasRuntimeOpInstr op (f a) ↔ lookup op = none ∧ HasRuntimeOpInstr op a := by
            cases a with
            | call t =>
                cases t with
                | declaration _ => rw [ha]; simp [HasRuntimeOpInstr]
                | runtime op1 =>
                    cases hL : lookup op1 with
                    | some nm =>
                        simp only [hL] at ha; rw [ha]; simp only [HasRuntimeOpInstr, false_iff, not_and]
                        intro hN hEq; subst hEq; rw [hL] at hN; cases hN
                    | none =>
                        simp only [hL] at ha; rw [ha]; simp only [HasRuntimeOpInstr]
                        constructor
                        · intro hEq; subst hEq; exact ⟨hL, rfl⟩
                        · exact fun h => h.2
            | block l b =>
                rw [ha]; unfold HasRuntimeOpInstr
                have hB := ih (sizeOf b) (by simp +arith) b rfl
                exact ⟨fun ⟨i, hi, h⟩ => let ⟨hN, j, hj, hJ⟩ := hB.mp ⟨i, hi, h⟩; ⟨hN, j, hj, hJ⟩,
                  fun ⟨hN, j, hj, hJ⟩ => let ⟨i, hi, h⟩ := hB.mpr ⟨hN, j, hj, hJ⟩; ⟨i, hi, h⟩⟩
            | loop l b =>
                rw [ha]; unfold HasRuntimeOpInstr
                have hB := ih (sizeOf b) (by simp +arith) b rfl
                exact ⟨fun ⟨i, hi, h⟩ => let ⟨hN, j, hj, hJ⟩ := hB.mp ⟨i, hi, h⟩; ⟨hN, j, hj, hJ⟩,
                  fun ⟨hN, j, hj, hJ⟩ => let ⟨i, hi, h⟩ := hB.mpr ⟨hN, j, hj, hJ⟩; ⟨i, hi, h⟩⟩
            | ifElse t e =>
                rw [ha]; unfold HasRuntimeOpInstr
                have hT := ih (sizeOf t) (by simp +arith) t rfl
                have hE := ih (sizeOf e) (by simp +arith) e rfl
                constructor
                · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
                  · obtain ⟨hN, j, hj, hJ⟩ := hT.mp ⟨i, hi, h⟩; exact ⟨hN, Or.inl ⟨j, hj, hJ⟩⟩
                  · obtain ⟨hN, j, hj, hJ⟩ := hE.mp ⟨i, hi, h⟩; exact ⟨hN, Or.inr ⟨j, hj, hJ⟩⟩
                · rintro ⟨hN, ⟨j, hj, hJ⟩ | ⟨j, hj, hJ⟩⟩
                  · obtain ⟨i, hi, h⟩ := hT.mpr ⟨hN, j, hj, hJ⟩; exact Or.inl ⟨i, hi, h⟩
                  · obtain ⟨i, hi, h⟩ := hE.mpr ⟨hN, j, hj, hJ⟩; exact Or.inr ⟨i, hi, h⟩
            | _ => rw [ha]; simp [HasRuntimeOpInstr]
          constructor
          · rintro ⟨i, hi, hOp⟩
            rcases List.mem_cons.mp hi with rfl | hInR
            · have ⟨hN, hA⟩ := hOne.mp hOp
              exact ⟨hN, a, List.mem_cons_self, hA⟩
            · have ⟨hN, x, hx, hX⟩ := hRest.mp ⟨i, hInR, hOp⟩
              exact ⟨hN, x, List.mem_cons_of_mem _ hx, hX⟩
          · rintro ⟨hN, x, hx, hX⟩
            rcases List.mem_cons.mp hx with rfl | hInR
            · exact ⟨f x, List.mem_cons_self, hOne.mpr ⟨hN, hX⟩⟩
            · obtain ⟨y, hy, hY⟩ := hRest.mpr ⟨hN, x, hInR, hX⟩
              exact ⟨y, List.mem_cons_of_mem _ hy, hY⟩

theorem checkInstructions_runtimeCallMap
    (lookup : RuntimeOp → Option Name) (f : Instruction → Instruction)
    (hf : IsRuntimeCallMap lookup f)
    (ctx1 ctx2 : CheckContext)
    (hName : ctx1.function.name = ctx2.function.name)
    (hRes : ctx1.function.results = ctx2.function.results)
    (hLocs : ∀ v, ctx1.localKind? v = ctx2.localKind? v)
    (hLab : ctx1.labels = ctx2.labels)
    (hMem : ctx1.module.memory.isSome = true → ctx2.module.memory.isSome = true)
    (hGlobs : ∀ (idx : Nat) (k : AbiKind), ctx1.globalKinds[idx]? = some k → ctx2.globalKinds[idx]? = some k)
    (hDecl : ∀ c s, ctx1.callSignature? (.declaration c) = some s → ctx2.callSignature? (.declaration c) = some s)
    (xs : List Instruction)
    (hRtKeep : ∀ op s, (∃ i ∈ xs, HasRuntimeOpInstr op i) → lookup op = none →
      ctx1.callSignature? (.runtime op) = some s → ctx2.callSignature? (.runtime op) = some s)
    (hRtMap : ∀ op nm s, (∃ i ∈ xs, HasRuntimeOpInstr op i) → lookup op = some nm →
      ctx1.callSignature? (.runtime op) = some s → ctx2.callSignature? (.declaration nm) = some s)
    (st : Option OperandStack) (fl : Flow)
    (hOk : checkInstructions ctx1 st xs = .ok fl) :
    checkInstructions ctx2 st (xs.map f) = .ok fl := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs st fl ctx1 ctx2 with
  | _ sz ih =>
      subst hSz; cases xs with
      | nil => exact hOk
      | cons i rest =>
          rw [List.map_cons, checkInstructions_cons]
          rw [checkInstructions_cons] at hOk
          cases h1 : checkInstruction ctx1 st i with
          | error _ => simp [h1, Bind.bind, Except.bind] at hOk
          | ok f1 =>
              simp only [h1, Bind.bind, Except.bind] at hOk
              cases h2 : checkInstructions ctx1 f1.fallthrough rest with
              | error _ => simp [h2] at hOk
              | ok f2 =>
                  simp only [h2, pure, Except.pure, Except.ok.injEq] at hOk
                  have hOne : checkInstruction ctx2 st (f i) = .ok f1 := by
                    have hNormEq : ∀ (op : Instruction),
                        checkInstruction ctx2 st (normRemapInstr id op) = checkInstruction ctx2 st op := by
                      intro op
                      have hL := checkInstructions_norm_id ctx2 st [op]
                      simp only [normRemapInstrs, checkInstructions_cons, checkInstructions_nil,
                        Bind.bind, Except.bind, pure, Except.pure] at hL
                      cases hA : checkInstruction ctx2 st (normRemapInstr id op) with
                      | error e =>
                          rw [hA] at hL
                          cases hB : checkInstruction ctx2 st op with
                          | error _ => rw [hB] at hL; exact hL
                          | ok _ => rw [hB] at hL; cases hL
                      | ok fa =>
                          rw [hA] at hL
                          cases hB : checkInstruction ctx2 st op with
                          | error _ => rw [hB] at hL; cases hL
                          | ok fb =>
                              rw [hB] at hL; simp only [List.append_nil, Except.ok.injEq] at hL
                              cases fa; cases fb; simp only [Flow.mk.injEq] at hL; simp [hL]
                    have hi := hf i
                    cases i with
                    | call t =>
                        cases t with
                        | declaration c =>
                            rw [hi]
                            simp only [checkInstruction, Bind.bind, Except.bind] at h1 ⊢
                            cases hS : ctx1.callSignature? (.declaration c) with
                            | none => simp [hS, throw, throwThe, MonadExceptOf.throw] at h1
                            | some sig =>
                                rw [hS] at h1; rw [hDecl c sig hS]
                                simpa [hName] using h1
                        | runtime op =>
                            cases hL : lookup op with
                            | some nm =>
                                simp only [hL] at hi; rw [hi]
                                simp only [checkInstruction, Bind.bind, Except.bind] at h1 ⊢
                                cases hS : ctx1.callSignature? (.runtime op) with
                                | none => simp [hS, throw, throwThe, MonadExceptOf.throw] at h1
                                | some sig =>
                                    rw [hS] at h1
                                    rw [hRtMap op nm sig ⟨.call (.runtime op), List.mem_cons_self, by simp [HasRuntimeOpInstr]⟩ hL hS]
                                    simpa [hName] using h1
                            | none =>
                                simp only [hL] at hi; rw [hi]
                                simp only [checkInstruction, Bind.bind, Except.bind] at h1 ⊢
                                cases hS : ctx1.callSignature? (.runtime op) with
                                | none => simp [hS, throw, throwThe, MonadExceptOf.throw] at h1
                                | some sig =>
                                    rw [hS] at h1
                                    rw [hRtKeep op sig ⟨.call (.runtime op), List.mem_cons_self, by simp [HasRuntimeOpInstr]⟩ hL hS]
                                    simpa [hName] using h1
                    | block l b =>
                        rw [hi]
                        simp only [checkInstruction, Bind.bind, Except.bind] at h1 ⊢
                        cases hB : checkInstructions { ctx1 with labels := { fvarId := l, stack? := st } :: ctx1.labels } st b with
                        | error _ => rw [hB] at h1; cases h1
                        | ok bf =>
                            rw [hB] at h1
                            have hB2 := ih (sizeOf b) (by simp +arith)
                              { ctx1 with labels := { fvarId := l, stack? := st } :: ctx1.labels }
                              { ctx2 with labels := { fvarId := l, stack? := st } :: ctx2.labels }
                              hName hRes hLocs (by simp [hLab]) hMem hGlobs hDecl b
                              (fun op s ⟨j, hj, hJ⟩ => hRtKeep op s ⟨.block l b, List.mem_cons_self, by unfold HasRuntimeOpInstr; exact ⟨j, hj, hJ⟩⟩)
                              (fun op nm s ⟨j, hj, hJ⟩ => hRtMap op nm s ⟨.block l b, List.mem_cons_self, by unfold HasRuntimeOpInstr; exact ⟨j, hj, hJ⟩⟩)
                              st bf hB rfl
                            rw [hB2]; simpa [hName] using h1
                    | loop l b =>
                        rw [hi]
                        simp only [checkInstruction, Bind.bind, Except.bind] at h1 ⊢
                        cases hB : checkInstructions { ctx1 with labels := { fvarId := l, stack? := st } :: ctx1.labels } st b with
                        | error _ => rw [hB] at h1; cases h1
                        | ok bf =>
                            rw [hB] at h1
                            have hB2 := ih (sizeOf b) (by simp +arith)
                              { ctx1 with labels := { fvarId := l, stack? := st } :: ctx1.labels }
                              { ctx2 with labels := { fvarId := l, stack? := st } :: ctx2.labels }
                              hName hRes hLocs (by simp [hLab]) hMem hGlobs hDecl b
                              (fun op s ⟨j, hj, hJ⟩ => hRtKeep op s ⟨.loop l b, List.mem_cons_self, by unfold HasRuntimeOpInstr; exact ⟨j, hj, hJ⟩⟩)
                              (fun op nm s ⟨j, hj, hJ⟩ => hRtMap op nm s ⟨.loop l b, List.mem_cons_self, by unfold HasRuntimeOpInstr; exact ⟨j, hj, hJ⟩⟩)
                              st bf hB rfl
                            rw [hB2]; simpa [hName] using h1
                    | ifElse t e =>
                        rw [hi]
                        simp only [checkInstruction, Bind.bind, Except.bind] at h1 ⊢
                        cases hP : st.mapM (fun s => popKinds ctx1.function.name s [.uint32]) with
                        | error _ => rw [hP] at h1; cases h1
                        | ok bIn =>
                            rw [hP] at h1; dsimp only at h1
                            have hP2 : st.mapM (fun s => popKinds ctx2.function.name s [.uint32]) = .ok bIn := by
                              rw [← hName]; exact hP
                            rw [hP2]; dsimp only
                            cases ht : checkInstructions ctx1 bIn t with
                            | error _ => rw [ht] at h1; cases h1
                            | ok tf =>
                                rw [ht] at h1; dsimp only at h1
                                rw [ih (sizeOf t) (by simp +arith) ctx1 ctx2 hName hRes hLocs hLab hMem hGlobs hDecl t
                                  (fun op s ⟨j, hj, hJ⟩ => hRtKeep op s ⟨.ifElse t e, List.mem_cons_self, by unfold HasRuntimeOpInstr; exact Or.inl ⟨j, hj, hJ⟩⟩)
                                  (fun op nm s ⟨j, hj, hJ⟩ => hRtMap op nm s ⟨.ifElse t e, List.mem_cons_self, by unfold HasRuntimeOpInstr; exact Or.inl ⟨j, hj, hJ⟩⟩)
                                  bIn tf ht rfl]
                                dsimp only
                                cases he : checkInstructions ctx1 bIn e with
                                | error _ => rw [he] at h1; cases h1
                                | ok ef =>
                                    rw [he] at h1; dsimp only at h1
                                    rw [ih (sizeOf e) (by simp +arith) ctx1 ctx2 hName hRes hLocs hLab hMem hGlobs hDecl e
                                      (fun op s ⟨j, hj, hJ⟩ => hRtKeep op s ⟨.ifElse t e, List.mem_cons_self, by unfold HasRuntimeOpInstr; exact Or.inr ⟨j, hj, hJ⟩⟩)
                                      (fun op nm s ⟨j, hj, hJ⟩ => hRtMap op nm s ⟨.ifElse t e, List.mem_cons_self, by unfold HasRuntimeOpInstr; exact Or.inr ⟨j, hj, hJ⟩⟩)
                                      bIn ef he rfl]
                                    simpa [hName] using h1
                    | i32Const _ _ | i64Const _ _ | br _ | ret | i32Eq =>
                        rw [hi]
                        simp only [checkInstruction, CheckContext.findLabel?, Bind.bind, Except.bind, pure, Except.pure] at h1 ⊢
                        simpa [hName, hRes, hLab] using h1
                    | localGet v | localGetObject v | localSet v =>
                        rw [hi]
                        simp only [checkInstruction, Bind.bind, Except.bind, pure, Except.pure] at h1 ⊢
                        rw [← hLocs v]; simpa [hName] using h1
                    | globalGet idx _ | globalSet idx _ =>
                        rw [hi]
                        simp only [checkInstruction, Bind.bind, Except.bind, pure, Except.pure] at h1 ⊢
                        cases hG : ctx1.globalKinds[idx]? with
                        | none => simp [hG, throw, throwThe, MonadExceptOf.throw] at h1
                        | some kg => rw [hG] at h1; rw [hGlobs idx kg hG]; simpa [hName] using h1
                    | memorySize | memoryGrow =>
                        rw [hi]
                        simp only [checkInstruction, Bind.bind, Except.bind, pure, Except.pure] at h1 ⊢
                        cases hM1 : ctx1.module.memory.isSome with
                        | false => simp [hM1, throw, throwThe, MonadExceptOf.throw] at h1
                        | true => rw [hM1] at h1; rw [hMem hM1]; simpa [hName] using h1
                    | _ =>
                        rw [hi, ← hNormEq]
                        exact checkInstruction_normRemap_num id hMem h1
                          (fun _ _ h => by cases h) (fun _ _ h => by cases h)
                          (fun _ h => by cases h) (fun _ h => by cases h)
                          (fun _ h => by cases h) (fun _ _ h => by cases h)
                          (fun _ _ h => by cases h) (fun _ h => by cases h)
                          (fun _ _ h => by cases h) (fun _ _ h => by cases h)
                          (fun _ _ h => by cases h) (fun _ h => by cases h)
                          (fun h => by cases h) (fun h => by cases h)
                          (fun h => by cases h) (fun h => by cases h)
                  rw [hOne]; dsimp only [Bind.bind, Except.bind]
                  rw [ih (sizeOf rest) (by simp +arith) ctx1 ctx2 hName hRes hLocs hLab hMem hGlobs hDecl rest
                    (fun op s ⟨j, hj, hJ⟩ => hRtKeep op s ⟨j, List.mem_cons_of_mem _ hj, hJ⟩)
                    (fun op nm s ⟨j, hj, hJ⟩ => hRtMap op nm s ⟨j, List.mem_cons_of_mem _ hj, hJ⟩)
                    f1.fallthrough f2 h2 rfl]
                  simp [hOk, pure, Except.pure]

/-! ### Part 5.3c: Collection Helpers, `Plan1State`, and `batch1` Steps -/

theorem hashSet_contains_foldl_insert [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    (xs : List α) (s : Std.HashSet α) (x : α) :
    (xs.foldl (fun acc a => acc.insert a) s).contains x = (s.contains x || xs.any (· == x)) := by
  induction xs generalizing s with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.foldl_cons, List.any_cons]
      rw [ih, Std.HashSet.contains_insert]
      cases h1 : s.contains x <;> cases h2 : (hd == x) <;> cases h3 : tl.any (· == x) <;> simp

theorem hashMap_get?_foldl_insert [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]
    (xs : List (α × β)) (m : Std.HashMap α β) (k : α) :
    (xs.foldl (fun acc p => acc.insert p.1 p.2) m).get? k =
      match xs.reverse.find? (fun p => p.1 == k) with
      | some p => some p.2
      | none => m.get? k := by
  induction xs generalizing m with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.foldl_cons, List.reverse_cons]
      rw [ih, List.find?_append]
      cases hR : tl.reverse.find? (fun p => p.1 == k) with
      | some p => rfl
      | none =>
          simp only [List.find?_cons, List.find?_nil, Std.HashMap.get?_insert]
          cases hEq : (hd.1 == k) <;> simp

theorem hashMap_get?_foldl_insert_consistent [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]
    (xs : List (α × β)) (m : Std.HashMap α β)
    (hCons : ∀ p ∈ xs, ∀ q ∈ xs, p.1 = q.1 → p.2 = q.2) :
    (∀ p ∈ xs, (xs.foldl (fun acc q => acc.insert q.1 q.2) m).get? p.1 = some p.2) ∧
    (∀ k, (∀ p ∈ xs, p.1 ≠ k) → (xs.foldl (fun acc q => acc.insert q.1 q.2) m).get? k = m.get? k) := by
  constructor
  · intro p hp
    rw [hashMap_get?_foldl_insert]
    cases hF : xs.reverse.find? (fun q => q.1 == p.1) with
    | none =>
        have hNo := List.find?_eq_none.mp hF p (List.mem_reverse.mpr hp)
        simp at hNo
    | some q =>
        have hMem : q ∈ xs := List.mem_reverse.mp (List.mem_of_find?_eq_some hF)
        have hEq : q.1 = p.1 := beq_iff_eq.mp (List.find?_some (p := fun (q : α × β) => q.1 == p.1) hF)
        exact congrArg some (hCons q hMem p hp hEq)
  · intro k hk
    rw [hashMap_get?_foldl_insert]
    have hNone : xs.reverse.find? (fun q => q.1 == k) = none := by
      rw [List.find?_eq_none]
      intro q hq hEq
      exact hk q (List.mem_reverse.mp hq) (beq_iff_eq.mp hEq)
    rw [hNone]

theorem array_contains_iff_mem [BEq α] [LawfulBEq α] (arr : Array α) (x : α) :
    arr.contains x = true ↔ x ∈ arr.toList := by
  simp only [Array.contains, ← Array.any_toList, List.any_eq_true]
  exact ⟨fun ⟨y, hy, hEq⟩ => (beq_iff_eq.mp hEq) ▸ hy, fun hx => ⟨x, hx, beq_self_eq_true _⟩⟩

theorem addUnique_mem_iff [BEq α] [LawfulBEq α] (arr : Array α) (x y : α) :
    y ∈ (Fir.Wasm.addUnique arr x).toList ↔ y ∈ arr.toList ∨ y = x := by
  unfold Fir.Wasm.addUnique
  by_cases hC : arr.contains x = true
  · simp only [hC, ↓reduceIte]
    have hx : x ∈ arr.toList := (array_contains_iff_mem arr x).mp hC
    exact ⟨Or.inl, fun h => h.elim id (fun hy => hy ▸ hx)⟩
  · simp only [hC, Bool.false_eq_true, ↓reduceIte, Array.toList_push, List.mem_append, List.mem_singleton]

theorem addUnique_nodup [BEq α] [LawfulBEq α] (arr : Array α) (x : α)
    (hNd : arr.toList.Nodup) : (Fir.Wasm.addUnique arr x).toList.Nodup := by
  unfold Fir.Wasm.addUnique
  by_cases hC : arr.contains x = true
  · simp only [hC, ↓reduceIte]; exact hNd
  · simp only [hC, Bool.false_eq_true, ↓reduceIte, Array.toList_push, List.nodup_append]
    refine ⟨hNd, by simp, fun a ha b hb hEq => ?_⟩
    simp only [List.mem_singleton] at hb; subst hb; subst hEq
    exact hC ((array_contains_iff_mem arr a).mpr ha)

theorem foldl_addUnique_nodup_and_mem (xs : List Name) (init : Array Name)
    (hInit : firstDuplicateIndexed? init = none) :
    firstDuplicateIndexed? (xs.foldl Fir.Wasm.addUnique init) = none ∧
    ∀ e, e ∈ (xs.foldl Fir.Wasm.addUnique init).toList ↔ e ∈ init.toList ∨ e ∈ xs := by
  have hNd : init.toList.Nodup := firstDuplicateIndexed?_none_nodup _ hInit
  clear hInit
  suffices h : (xs.foldl Fir.Wasm.addUnique init).toList.Nodup ∧
      ∀ e, e ∈ (xs.foldl Fir.Wasm.addUnique init).toList ↔ e ∈ init.toList ∨ e ∈ xs from
    ⟨firstDuplicateIndexed?_none_of_nodup_poly _ h.1, h.2⟩
  induction xs generalizing init with
  | nil => exact ⟨hNd, fun e => by simp⟩
  | cons hd tl ih =>
      simp only [List.foldl_cons]
      have h1 := ih (Fir.Wasm.addUnique init hd) (addUnique_nodup init hd hNd)
      refine ⟨h1.1, fun e => ?_⟩
      rw [h1.2 e, addUnique_mem_iff, List.mem_cons]
      exact ⟨fun h => by rcases h with (hI | rfl) | hT; exact Or.inl hI; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr hT),
        fun h => by rcases h with hI | (rfl | hT); exact Or.inl (Or.inl hI); exact Or.inl (Or.inr rfl); exact Or.inr hT⟩

theorem collectRuntimeOpsFrom_eq_of_noRuntimeOp
    (ops : Array RuntimeOp) (fns : Array Function)
    (hNo : ∀ fn ∈ fns.toList, ∀ i ∈ fn.body, NoRuntimeOpInstr i) :
    Fir.Wasm.collectRuntimeOpsFrom ops fns = ops := by
  have hStep : ∀ (xs : List Instruction) (st : Array RuntimeOp × Std.HashSet RuntimeOp),
      (∀ i ∈ xs, NoRuntimeOpInstr i) →
      xs.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st = st := by
    intro xs
    induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
    | _ sz ih =>
        subst hSz; intro st hX
        cases xs with
        | nil => rfl
        | cons i rest =>
            rw [List.foldl_cons]
            have h1 : Fir.Wasm.collectRuntimeOpsFrom.collectInstruction st i = st := by
              have hi := hX i List.mem_cons_self
              unfold NoRuntimeOpInstr at hi
              cases i with
              | call t =>
                  cases t with
                  | declaration _ => unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction; rfl
                  | runtime _ => cases hi
              | block _ b =>
                  unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
                  exact ih (sizeOf b) (by simp +arith) b rfl st hi
              | loop _ b =>
                  unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
                  exact ih (sizeOf b) (by simp +arith) b rfl st hi
              | ifElse t e =>
                  unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction
                  rw [ih (sizeOf t) (by simp +arith) t rfl st hi.1]
                  exact ih (sizeOf e) (by simp +arith) e rfl st hi.2
              | _ => unfold Fir.Wasm.collectRuntimeOpsFrom.collectInstruction; rfl
            rw [h1]
            exact ih (sizeOf rest) (by simp +arith) rest rfl st (fun y hy => hX y (List.mem_cons_of_mem _ hy))
  unfold Fir.Wasm.collectRuntimeOpsFrom
  dsimp only
  have hGo : ∀ (fs : List Function) (st : Array RuntimeOp × Std.HashSet RuntimeOp),
      (∀ fn ∈ fs, ∀ i ∈ fn.body, NoRuntimeOpInstr i) →
      fs.foldl (fun state function => function.body.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction state) st = st := by
    intro fs; induction fs with
    | nil => intro _ _; rfl
    | cons f rest ih =>
        intro st hF
        rw [List.foldl_cons, hStep f.body st (hF f List.mem_cons_self)]
        exact ih st (fun g hg => hF g (List.mem_cons_of_mem _ hg))
  rw [← Array.foldl_toList (xs := fns), hGo fns.toList _ hNo]

theorem updateRuntimeOps_of_noRuntimeOp
    (ops removed : Array RuntimeOp) (helpers : Array Function)
    (hNo : ∀ fn ∈ helpers.toList, ∀ i ∈ fn.body, NoRuntimeOpInstr i) :
    Fir.Wasm.updateRuntimeOps ops removed helpers =
      ops.filter (fun op => !removed.contains op) := by
  unfold Fir.Wasm.updateRuntimeOps
  rw [collectRuntimeOpsFrom_eq_of_noRuntimeOp _ helpers hNo]
  congr 1; funext op
  rw [← Array.foldl_toList, hashSet_contains_foldl_insert]
  simp only [Std.HashSet.contains_emptyWithCapacity, Bool.false_or]
  congr 1
  cases hC : removed.contains op with
  | true =>
      have hMem := (array_contains_iff_mem removed op).mp hC
      exact List.any_eq_true.mpr ⟨op, hMem, beq_self_eq_true _⟩
  | false =>
      cases hA : removed.toList.any (· == op) with
      | false => rfl
      | true =>
          obtain ⟨r, hr, hEq⟩ := List.any_eq_true.mp hA
          have hT : removed.contains op = true :=
            (array_contains_iff_mem removed op).mpr ((beq_iff_eq.mp hEq) ▸ hr)
          rw [hT] at hC; cases hC

theorem runtimeOps_filter_nodup (ops : Array RuntimeOp) (p : RuntimeOp → Bool)
    (hNd : ops.toList.Nodup) : (ops.filter p).toList.Nodup := by
  rw [Array.toList_filter]
  exact hNd.filter p

theorem extract_append_self_left {α : Type} (a b : Array α) :
    (a ++ b).extract a.size (a ++ b).size = b := by
  apply Array.ext (by simp)
  intro i h1 h2
  simp

theorem list_filter_true {α : Type} (l : List α) : l.filter (fun _ => true) = l := by
  induction l <;> simp [*]

theorem forIn_array_eq_ok_of_inv {α β ε : Type}
    (xs : Array α) (init : β) (body : α → β → Except ε (ForInStep β))
    (P : List α → β → Prop)
    (hInit : P [] init)
    (hStep : ∀ (pre : List α) (x : α) (suf : List α) (s : β),
      xs.toList = pre ++ x :: suf → P pre s →
      ∃ s', body x s = .ok (.yield s') ∧ P (pre ++ [x]) s') :
    ∃ res, ForIn.forIn (m := Except ε) xs init body = .ok res ∧ P xs.toList res := by
  rw [← Array.forIn_toList]
  have hGo : ∀ (pre rest : List α) (s : β), xs.toList = pre ++ rest → P pre s →
      ∃ res, ForIn.forIn (m := Except ε) rest s body = .ok res ∧ P (pre ++ rest) res := by
    intro pre rest; induction rest generalizing pre with
    | nil => intro s _ hP; exact ⟨s, rfl, by simpa using hP⟩
    | cons x suf ih =>
        intro s hEq hP
        obtain ⟨s', hB, hP'⟩ := hStep pre x suf s hEq hP
        rw [List.forIn_cons, hB]
        simp only [Bind.bind, Except.bind]
        obtain ⟨res, hR, hPR⟩ := ih (pre ++ [x]) s' (by simpa [List.append_assoc] using hEq) hP'
        exact ⟨res, hR, by simpa [List.append_assoc] using hPR⟩
  exact hGo [] xs.toList init rfl hInit

theorem array_getElem_eq_of_eq {α : Type} {a b : Array α} (h : a = b) (i : Nat)
    (h1 : i < a.size) (h2 : i < b.size) : a[i]'h1 = b[i]'h2 := by
  subst h; rfl

theorem exists_except_forIn_bind {α β γ ε : Type}
    (xs : Array α) (init : β) (body : α → β → Except ε (ForInStep β))
    (cont : β → Except ε γ) (Q : γ → Prop)
    (P : List α → β → Prop)
    (hInit : P [] init)
    (hStep : ∀ (pre : List α) (x : α) (suf : List α) (s : β),
      xs.toList = pre ++ x :: suf → P pre s →
      ∃ s', body x s = .ok (.yield s') ∧ P (pre ++ [x]) s')
    (hCont : ∀ res, P xs.toList res → ∃ out, cont res = .ok out ∧ Q out) :
    ∃ out, Except.bind (ForIn.forIn (m := Except ε) xs init body) cont = .ok out ∧ Q out := by
  obtain ⟨res, hRes, hP⟩ := forIn_array_eq_ok_of_inv xs init body P hInit hStep
  obtain ⟨out, hOut, hQ⟩ := hCont res hP
  exact ⟨out, by rw [hRes]; exact hOut, hQ⟩

theorem rrRewriteRuntimeInstrBatch_isRuntimeCallMap (names : Std.HashMap RuntimeOp Name) :
    IsRuntimeCallMap names.get? (rrRewriteRuntimeInstrBatch names) :=
  instruction_mapCalls_isRuntimeCallMap names.get?

theorem map_runtimeCallMap_id_of_lookup_none
    (lookup : RuntimeOp → Option Name) (f : Instruction → Instruction)
    (hf : IsRuntimeCallMap lookup f) (xs : List Instruction)
    (hNone : ∀ op, (∃ i ∈ xs, HasRuntimeOpInstr op i) → lookup op = none) :
    xs.map f = xs := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ sz ih =>
      subst hSz; cases xs with
      | nil => rfl
      | cons i rest =>
          rw [List.map_cons, ih (sizeOf rest) (by simp +arith) rest
            (fun op ⟨j, hj, hJ⟩ => hNone op ⟨j, List.mem_cons_of_mem _ hj, hJ⟩) rfl]
          congr 1
          have hi := hf i
          cases i with
          | call t =>
              cases t with
              | declaration _ => exact hi
              | runtime op =>
                  have hN := hNone op ⟨.call (.runtime op), List.mem_cons_self, by simp [HasRuntimeOpInstr]⟩
                  simp only [hN] at hi; exact hi
          | block l b =>
              rw [hi, ih (sizeOf b) (by simp +arith) b
                (fun op ⟨j, hj, hJ⟩ => hNone op ⟨.block l b, List.mem_cons_self, by unfold HasRuntimeOpInstr; exact ⟨j, hj, hJ⟩⟩) rfl]
          | loop l b =>
              rw [hi, ih (sizeOf b) (by simp +arith) b
                (fun op ⟨j, hj, hJ⟩ => hNone op ⟨.loop l b, List.mem_cons_self, by unfold HasRuntimeOpInstr; exact ⟨j, hj, hJ⟩⟩) rfl]
          | ifElse t e =>
              rw [hi,
                ih (sizeOf t) (by simp +arith) t
                  (fun op ⟨j, hj, hJ⟩ => hNone op ⟨.ifElse t e, List.mem_cons_self, by unfold HasRuntimeOpInstr; exact Or.inl ⟨j, hj, hJ⟩⟩) rfl,
                ih (sizeOf e) (by simp +arith) e
                  (fun op ⟨j, hj, hJ⟩ => hNone op ⟨.ifElse t e, List.mem_cons_self, by unfold HasRuntimeOpInstr; exact Or.inr ⟨j, hj, hJ⟩⟩) rfl]
          | _ => exact hi

theorem checkIndex_push_runtimeImport (res : Fir.Wasm.Module) (op : RuntimeOp) :
    let res1 : Fir.Wasm.Module := { res with imports := res.imports.push (runtimeImport 0 op) }
    (∀ c, res1.checkIndex.callSignature? (.declaration c) = res.checkIndex.callSignature? (.declaration c)) ∧
    res1.checkIndex.callSignature? (.runtime op) = some op.signature ∧
    res1.globalKinds = res.globalKinds := by
  intro res1
  have hContIff : ∀ (m1 m2 : Std.HashMap Name Signature) (nm : Name),
      m1.get? nm = m2.get? nm → m1.contains nm = m2.contains nm := by
    intro m1 m2 nm hEq
    rw [← Std.HashMap.isSome_getElem?_eq_contains, ← Std.HashMap.isSome_getElem?_eq_contains,
      ← Std.HashMap.get?_eq_getElem?, ← Std.HashMap.get?_eq_getElem?, hEq]
  have hMapEq : ∀ (xs : List Fir.Wasm.Import) (m1 m2 : Std.HashMap Name Signature),
      (∀ c, m1.get? c = m2.get? c) →
      ∀ c, (xs.foldl (fun sigs imp => match imp.declaration? with | some nm => insertDeclarationCall sigs nm imp.signature | none => sigs) m1).get? c =
           (xs.foldl (fun sigs imp => match imp.declaration? with | some nm => insertDeclarationCall sigs nm imp.signature | none => sigs) m2).get? c := by
    intro xs; induction xs with
    | nil => intro m1 m2 hEq c; exact hEq c
    | cons hd tl ih =>
        intro m1 m2 hEq c
        simp only [List.foldl_cons]
        apply ih
        intro k
        cases hD : hd.declaration? with
        | none => exact hEq k
        | some nm =>
            dsimp only; unfold insertDeclarationCall
            have hC : m1.contains nm = m2.contains nm := hContIff m1 m2 nm (hEq nm)
            rw [hC]
            cases m2.contains nm with
            | true => simp only [↓reduceIte]; exact hEq k
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, Std.HashMap.get?_insert]
                split
                · rfl
                · exact hEq k
  have hFnEq : ∀ (fs : List Function) (m1 m2 : Std.HashMap Name Signature),
      (∀ c, m1.get? c = m2.get? c) →
      ∀ c, (fs.foldl (fun sigs fn => insertDeclarationCall sigs fn.name fn.signature) m1).get? c =
           (fs.foldl (fun sigs fn => insertDeclarationCall sigs fn.name fn.signature) m2).get? c := by
    intro fs; induction fs with
    | nil => intro m1 m2 hEq c; exact hEq c
    | cons hd tl ih =>
        intro m1 m2 hEq c
        simp only [List.foldl_cons]
        apply ih
        intro k
        unfold insertDeclarationCall
        have hC : m1.contains hd.name = m2.contains hd.name := hContIff m1 m2 hd.name (hEq hd.name)
        rw [hC]
        cases m2.contains hd.name with
        | true => simp only [↓reduceIte]; exact hEq k
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Std.HashMap.get?_insert]
            split
            · rfl
            · exact hEq k
  refine ⟨?_, ?_, ?_⟩
  · intro c
    simp only [Module.checkIndex, CheckIndex.callSignature?, res1]
    rw [← Array.foldl_toList (xs := res.functions), ← Array.foldl_toList (xs := res.functions)]
    apply hFnEq res.functions.toList
    intro k
    rw [Array.foldl_push]; simp only [runtimeImport, Import.declaration?]
    rw [← Array.foldl_toList (xs := res.imports), ← Array.foldl_toList (xs := res.imports)]
    exact hMapEq res.imports.toList _ _ (fun _ => by simp) k
  · simp only [Module.checkIndex, CheckIndex.callSignature?, res1, Array.foldl_push,
      runtimeImport, Import.operation?, Std.HashSet.contains_insert, beq_self_eq_true,
      Bool.true_or, ↓reduceIte]
  · have hCS : ∀ name, res1.callSignature? (.declaration name) = res.callSignature? (.declaration name) := by
      intro name
      simp only [Module.callSignature?, res1]
      have hFindEq : (res.imports.push (runtimeImport 0 op)).find? (·.declaration? == some name) =
          res.imports.find? (·.declaration? == some name) := by
        rw [← Array.find?_toList, ← Array.find?_toList, Array.toList_push, List.find?_append]
        cases res.imports.toList.find? (·.declaration? == some name) with
        | some x => rfl
        | none => simp [runtimeImport, Import.declaration?]
      rw [hFindEq]
    have hCK : res1.cacheGlobalKinds = res.cacheGlobalKinds := by
      unfold Module.cacheGlobalKinds
      dsimp only [res1]
      rw [← Array.foldl_toList, ← Array.foldl_toList]
      have hGo : ∀ (xs : List Name) (acc : Array AbiKind),
          xs.foldl (fun kinds name =>
            match res1.callSignature? (.declaration name) with
            | some signature => match signature.results[0]? with | some result => (kinds.push .uint32).push result | none => kinds
            | none => kinds) acc =
          xs.foldl (fun kinds name =>
            match res.callSignature? (.declaration name) with
            | some signature => match signature.results[0]? with | some result => (kinds.push .uint32).push result | none => kinds
            | none => kinds) acc := by
        intro xs; induction xs with
        | nil => intro _; rfl
        | cons hd tl ih => intro acc; simp only [List.foldl_cons, hCS hd]; exact ih _
      exact hGo res.initializers.toList #[]
    simp only [Module.globalKinds, hCK, res1]

/-- Helper: `ResidentClosureAllocation.rewriteInstructions` leaves bodies containing no key in `rewrites` unchanged. -/
theorem rcaRewriteInstrs_id_of_none
    (rewrites : Std.HashMap RuntimeOp rcaRewriteBinding) (xs : List Instruction)
    (hNone : ∀ op, (∃ i ∈ xs, HasRuntimeOpInstr op i) → rewrites.get? op = none) :
    rcaRewriteInstrs rewrites xs = xs := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ _ ih =>
      subst hSz; cases xs with
      | nil => unfold rcaRewriteInstrs; rfl
      | cons i rest =>
          unfold rcaRewriteInstrs; rw [List.flatMap_cons]
          have hRest : rcaRewriteInstrs rewrites rest = rest :=
            ih (sizeOf rest) (by simp +arith) rest
              (fun op ⟨j, hj, hJ⟩ => hNone op ⟨j, List.mem_cons_of_mem _ hj, hJ⟩) rfl
          unfold rcaRewriteInstrs at hRest
          rw [hRest]
          have h1 : rcloRewriteInstr rewrites i = [i] := by
            cases i with
            | call t =>
                cases t with
                | declaration _ => unfold rcloRewriteInstr; rfl
                | runtime op =>
                    unfold rcloRewriteInstr
                    have hN := hNone op ⟨.call (.runtime op), List.mem_cons_self, by simp [HasRuntimeOpInstr]⟩
                    simp [← Std.HashMap.get?_eq_getElem?, hN]
            | block l b =>
                unfold rcloRewriteInstr
                rw [ih (sizeOf b) (by simp +arith) b
                  (fun op ⟨j, hj, hJ⟩ => hNone op ⟨.block l b, List.mem_cons_self, by unfold HasRuntimeOpInstr; exact ⟨j, hj, hJ⟩⟩) rfl]
            | loop l b =>
                unfold rcloRewriteInstr
                rw [ih (sizeOf b) (by simp +arith) b
                  (fun op ⟨j, hj, hJ⟩ => hNone op ⟨.loop l b, List.mem_cons_self, by unfold HasRuntimeOpInstr; exact ⟨j, hj, hJ⟩⟩) rfl]
            | ifElse t e =>
                unfold rcloRewriteInstr
                rw [ih (sizeOf t) (by simp +arith) t
                  (fun op ⟨j, hj, hJ⟩ => hNone op ⟨.ifElse t e, List.mem_cons_self, by unfold HasRuntimeOpInstr; exact Or.inl ⟨j, hj, hJ⟩⟩) rfl,
                  ih (sizeOf e) (by simp +arith) e
                  (fun op ⟨j, hj, hJ⟩ => hNone op ⟨.ifElse t e, List.mem_cons_self, by unfold HasRuntimeOpInstr; exact Or.inr ⟨j, hj, hJ⟩⟩) rfl]
            | _ => unfold rcloRewriteInstr; rfl
          rw [h1]; rfl

end Fir.Compiler.LinkCoverageGeneral
