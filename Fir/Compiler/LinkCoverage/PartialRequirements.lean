import Fir.Compiler.LinkCoverage.TableLimit

/-!
# Necessary metadata checks for successful closure allocation linking

Each partial application must have a successful helper for its capture
shape and a successful rewrite for its target. The two tables are checked
independently, even when many call sites share the same allocation helper.
-/

namespace Fir.Compiler.LinkCoverageGeneral.PartialRequirements
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.Contract Fir.Compiler.GeneralCoverage Fir.Compiler.LinkCoverage Internal
open CoreCoverage TableLimit

theorem atFold {α β ε : Type} {step : β → α → Except ε β} {xs : Array α} {a b : β}
    (ok : xs.foldlM step a = .ok b) {x : α} (mem : x ∈ xs) :
    ∃ before after, step before x = .ok after := by
  rw [← Array.foldlM_toList] at ok
  have go : ∀ (list : List α) (init : β), list.foldlM step init = .ok b → x ∈ list →
      ∃ before after, step before x = .ok after := by
    intro list
    induction list with
    | nil => simp
    | cons hd tl ih =>
      intro init h hit
      rw [List.foldlM_cons] at h
      obtain ⟨mid,hm,ht⟩ := bindSuccess h
      rcases List.mem_cons.mp hit with rfl | rest
      · exact ⟨init,mid,hm⟩
      · exact ih mid ht rest
  exact go _ _ ok (Array.mem_toList_iff.mpr mem)

theorem atMapIdx {α β ε : Type} {step : Nat → α → Except ε β} {xs : Array α} {ys : Array β}
    (ok : xs.mapIdxM step = .ok ys) {x : α} (mem : x ∈ xs) : ∃ i y, step i x = .ok y := by
  obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp mem
  have go : ∀ (rem n : Nat) (hn : rem + n = xs.size) (acc : Array β), n ≤ i →
      Array.mapFinIdxM.map xs (fun j a _ => step j a) rem n hn acc = .ok ys →
        ∃ y, step i xs[i] = .ok y := by
    intro rem
    induction rem with
    | zero => intro n hn acc le; omega
    | succ r ih =>
      intro n hn acc le h
      rw [Array.mapFinIdxM.map.eq_def] at h
      dsimp only at h
      obtain ⟨v,hv,ht⟩ := bindSuccess h
      rcases Nat.eq_or_lt_of_le le with rfl | lt
      · exact ⟨v,hv⟩
      · exact ih (n + 1) (by omega) _ lt ht
  exact ⟨i,go _ 0 (Nat.add_zero _) (Array.emptyWithCapacity xs.size) (Nat.zero_le i) ok⟩

private theorem collected {ops : Array RuntimeOp} {op : RuntimeOp} {key : rcaHelperKey}
    (mem : op ∈ ops) (hit : rcaHelperKey? op = some key) :
    key ∈ rcaCollectHelperKeys ops := by
  let step := fun (state : Array rcaHelperKey × Std.HashSet rcaHelperKey) (o : RuntimeOp) =>
    match rcaHelperKey? o with
    | none => state
    | some k => if state.2.contains k then state else (state.1.push k, state.2.insert k)
  have go : ∀ (os : List RuntimeOp) (ks : Array rcaHelperKey) (seen : Std.HashSet rcaHelperKey),
      (seen.contains key = true → key ∈ ks) → (op ∈ os ∨ key ∈ ks) →
      key ∈ (os.foldl step (ks, seen)).1 := by
    intro os
    induction os with
    | nil => simp
    | cons hd tl ih =>
      intro ks seen inv found
      rw [List.foldl_cons]
      have present : (op ∈ tl ∨ key ∈ ks) ∨ rcaHelperKey? hd = some key := by
        rcases found with h | h
        · rcases List.mem_cons.mp h with rfl | more
          · exact .inr hit
          · exact .inl (.inl more)
        · exact .inl (.inr h)
      simp only [step]
      cases he : rcaHelperKey? hd with
      | none => exact ih ks seen inv (present.resolve_right (by rw [he]; simp))
      | some k =>
        dsimp only
        split
        · rename_i already
          apply ih ks seen inv
          rcases present with h | same
          · exact h
          · cases Option.some.inj (he.symm.trans same)
            exact .inr (inv already)
        · apply ih
          · intro h
            rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at h
            rcases h with rfl | h
            · simp
            · exact Array.mem_push_of_mem _ (inv h)
          · rcases present with (h | h) | same
            · exact .inl h
            · exact .inr (Array.mem_push_of_mem _ h)
            · cases Option.some.inj (he.symm.trans same)
              exact .inr (by simp)
  dsimp only [rcaCollectHelperKeys]
  rw [← Array.foldl_toList]
  exact go _ #[] (Std.HashSet.emptyWithCapacity ops.size) (by simp) (.inl (Array.mem_toList_iff.mpr mem))

def HasId {α : Type} [BEq α] [Hashable α] (table : Array α) (value : α) : Prop :=
  ∃ id, (indices table).get? value = some id ∧ id < UInt32.size

theorem HasId.bound {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]
    {table : Array α} {x : α} (h : HasId table x) (unique : table.toList.Nodup)
    {i : Nat} (hi : i < table.size) (eq : table[i] = x) : i < UInt32.size := by
  obtain ⟨id,found,small⟩ := h
  rw [← eq, index_get unique hi] at found
  cases Option.some.inj found
  exact small

structure Required (targets : Array Name) (descs : Array (Array AbiKind))
    (name : Name) (arity : Nat) (fields : Array AbiKind) : Prop where
  target : HasId targets name
  arityFits : arity < UInt32.size
  descriptor : HasId descs fields
  allocation : CapturesFit fields.size

private theorem word {label : ResidentClosureAllocation.Field} {x : Nat} {b : UInt32}
    (ok : rcaCheckedWord label x = .ok b) : x < UInt32.size := by
  unfold rcaCheckedWord at ok
  split at ok
  · assumption
  · cases ok

private theorem helper {descs : Array (Array AbiKind)} {i : Nat} {fields : Array AbiKind}
    {k : AbiKind} {fn : Function}
    (ok : ResidentClosureAllocation.partialApplicationFunction (indices descs) i fields k = .ok fn) :
    HasId descs fields ∧ CapturesFit fields.size := by
  unfold ResidentClosureAllocation.partialApplicationFunction rcaPapFnForKey at ok
  dsimp only at ok
  split at ok
  case isFalse => cases ok
  cases h : (indices descs).get? fields with
  | none => rw [h] at ok; cases ok
  | some id =>
    rw [h] at ok
    dsimp only at ok
    obtain ⟨_,idx,ok⟩ := bindSuccess ok
    obtain ⟨_,_,ok⟩ := bindSuccess ok
    obtain ⟨_,alloc,_⟩ := bindSuccess ok
    exact ⟨⟨id,h,word idx⟩,word alloc⟩

theorem required {m out : Fir.Wasm.Module} {name : Name} {arity fixed : Nat}
    {fields : Array AbiKind} {k : AbiKind}
    (mem : RuntimeOp.partialApply name arity fixed fields k ∈ m.runtimeOperations)
    (ok : ResidentClosureAllocation.internalizePartialApplications m false = .ok out) :
    Required m.closureDispatch m.closureDescriptors name arity fields := by
  have hit : RuntimeOp.partialApply name arity fixed fields k ∈
      m.runtimeOperations.filter ResidentClosureAllocation.isPartialApplication :=
    Array.mem_filter.mpr ⟨mem,rfl⟩
  have used := collected hit (show rcaHelperKey? (.partialApply name arity fixed fields k) =
    some (rcaHelperKeyMk fields k) from rfl)
  unfold ResidentClosureAllocation.internalizePartialApplications at ok
  simp only [Bool.false_eq_true, ↓reduceIte] at ok
  split at ok
  case isFalse => cases ok
  split at ok
  case isFalse => cases ok
  obtain ⟨bindings,built,ok⟩ := bindSuccess ok
  obtain ⟨rewrites,rewrite,_⟩ := bindSuccess ok
  obtain ⟨ord,b,hb⟩ := atMapIdx built used
  obtain ⟨before,after,hr⟩ := atFold rewrite hit
  dsimp only at hb hr
  split at hb
  · cases hb
  obtain ⟨fn,hf,_⟩ := bindSuccess hb
  have spec := helper (descs := m.closureDescriptors) (k := k) (fields := fields) (i := ord) (fn := fn) hf
  split at hr
  case isFalse => cases hr
  cases t : (indices m.closureDispatch).get? name with
  | none => unfold indices at t; rw [t] at hr; cases hr
  | some id =>
    unfold indices at t
    rw [t] at hr
    dsimp only [rcaHelperKey?] at hr
    split at hr
    case h_2 => cases hr
    obtain ⟨_,idx,hr⟩ := bindSuccess hr
    obtain ⟨_,arg,_⟩ := bindSuccess hr
    exact ⟨⟨id,t,word idx⟩,word arg,spec.1,spec.2⟩

def Ready (m : Fir.Wasm.Module) : Prop :=
  ∀ name arity fixed fields k,
    RuntimeOp.partialApply name arity fixed fields k ∈ m.runtimeOperations →
    Required m.closureDispatch m.closureDescriptors name arity fields

theorem step {m out : Fir.Wasm.Module}
    (ok : rlApplyStep false .partialApplications m = .ok out) : Ready m := by
  intro name arity fixed fields k mem
  unfold rlApplyStep rlTransform at ok
  exact required mem (except_mapError_eq_ok ok)

/-- What a preceding pass must preserve to use the allocation check on
the original module. Other operation families may be removed freely. -/
structure Keeps (m next : Fir.Wasm.Module) : Prop where
  dispatch : next.closureDispatch = m.closureDispatch
  descriptors : next.closureDescriptors = m.closureDescriptors
  pap : ∀ name arity fixed fields k,
    RuntimeOp.partialApply name arity fixed fields k ∈ m.runtimeOperations →
    RuntimeOp.partialApply name arity fixed fields k ∈ next.runtimeOperations

variable {m n o : Fir.Wasm.Module}

theorem Keeps.same (m : Fir.Wasm.Module) : Keeps m m := ⟨rfl,rfl,fun _ _ _ _ _ h => h⟩

theorem Keeps.trans (mn : Keeps m n) (no : Keeps n o) : Keeps m o :=
  ⟨no.dispatch.trans mn.dispatch,no.descriptors.trans mn.descriptors,
    fun _ _ _ _ _ h => no.pap _ _ _ _ _ (mn.pap _ _ _ _ _ h)⟩

theorem Keeps.ready (mn : Keeps m n) (ok : Ready n) : Ready m := by
  intro name arity fixed fields k mem
  rw [← mn.dispatch, ← mn.descriptors]
  exact ok _ _ _ _ _ (mn.pap _ _ _ _ _ mem)

end Fir.Compiler.LinkCoverageGeneral.PartialRequirements
