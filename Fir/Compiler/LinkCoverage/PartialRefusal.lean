module

public import Fir.Compiler.LinkCoverage.TableRefusal
import all Fir.Compiler.LinkCoverage.FirstFailure
import all Fir.Compiler.LinkCoverage.LiteralRefusal
import all Fir.Compiler.LinkCoverage.TableRefusal
import all Fir.Wasm.Emit.ResidentClosureAllocation

/-! # Partial application failures and their source witnesses -/

namespace Fir.Compiler.LinkCoverageGeneral.FirstFailure
open Lean Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Concrete Fir.Compiler.Contract
open ResidentClosureAllocation

private def numbering {α : Type} [BEq α] [Hashable α] (xs : Array α) : Std.HashMap α Nat :=
  (xs.mapIdx fun i x => (x,i)).foldl (init := Std.HashMap.emptyWithCapacity xs.size)
    fun acc pair => acc.insert pair.1 pair.2

private theorem numbered {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]
    {xs : Array α} {x : α} {i : Nat} (h : (numbering xs).get? x = some i) :
    x ∈ xs ∧ i < xs.size := by
  let f := fun (acc : Std.HashMap α Nat) (pair : α × Nat) => acc.insert pair.1 pair.2
  have aux (l : List (α × Nat)) (acc : Std.HashMap α Nat)
      (ok : (l.foldl f acc).get? x = some i) : acc.get? x = some i ∨ (x,i) ∈ l := by
    induction l generalizing acc with
    | nil => exact .inl ok
    | cons hd tl ih =>
      rw [List.foldl_cons] at ok
      rcases ih _ ok with hit | mem
      · simp only [f, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hit
        split at hit
        · rename_i eq
          exact .inr (List.mem_cons.mpr (.inl (Prod.ext (beq_iff_eq.mp eq).symm
            (Option.some.inj hit).symm)))
        exact .inl hit
      exact .inr (List.mem_cons_of_mem _ mem)
  unfold numbering at h
  rw [← Array.foldl_toList] at h
  rcases aux _ _ h with hit | mem
  · simp at hit
  obtain ⟨j,hj,he⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp mem)
  rw [Array.getElem_mapIdx] at he
  cases he
  exact ⟨Array.getElem_mem _, by simpa using hj⟩

private theorem failedMapIdx {α β ε : Type} {xs : Array α} {step : Nat → α → Except ε β}
    {e : ε} (err : xs.mapIdxM step = .error e) : ∃ i x, step i x = .error e := by
  have go (r i : Nat) (hi : r + i = xs.size) (acc : Array β)
      (bad : Array.mapFinIdxM.map xs (fun j a _ => step j a) r i hi acc = .error e) :
      ∃ j a, step j a = .error e := by
    induction r generalizing i acc with
    | zero => rw [Array.mapFinIdxM.map.eq_def] at bad; cases bad
    | succ r ih =>
      rw [Array.mapFinIdxM.map.eq_def] at bad
      dsimp only at bad
      rcases bindError bad with h | ⟨_,_,h⟩
      · exact ⟨_,_,h⟩
      exact ih _ _ _ h
  exact go _ 0 (Nat.add_zero _) (Array.emptyWithCapacity xs.size) err

variable {p : ImpureProgram} {m : Fir.Wasm.Module} {k : TargetSizeLimit} {n : Nat}
    {e : ResidentClosureAllocation.LinkError}

private theorem word {field : ResidentClosureAllocation.Field} {x : Nat}
    (h : checkedWord field x = .error e) : UInt32.size - 1 < x ∧ e = .metadataOverflow field x := by
  unfold checkedWord at h
  split at h <;> cases h
  have : UInt32.size > 0 := by decide
  exact ⟨by omega,rfl⟩

private theorem keyError {i : Nat} {fields : Array AbiKind} {kind : AbiKind}
    (src : Sources p m)
    (h : partialApplicationFunction (numbering m.closureDescriptors) i fields kind = .error e)
    (hk : closureCheck e k n) : Exceeds p k n := by
  unfold partialApplicationFunction partialApplicationFunctionForKey at h
  dsimp only at h
  split at h
  case isFalse => cases h; simp [closureCheck] at hk
  split at h
  case h_2 => cases h; simp [closureCheck] at hk
  rename_i idx eq
  obtain ⟨mem,lt⟩ := numbered eq
  rcases bindError h with h | ⟨_,_,h⟩
  · obtain ⟨high,rfl⟩ := word h
    simp [closureCheck] at hk
    obtain ⟨rfl,rfl⟩ := hk
    exact ⟨high,Nat.lt_of_lt_of_le lt src.descriptors⟩
  obtain ⟨d,hd,arity⟩ := src.captures fields mem
  rcases bindError h with h | ⟨_,_,h⟩
  · obtain ⟨high,rfl⟩ := word h
    simp [closureCheck] at hk
    obtain ⟨rfl,rfl⟩ := hk
    exact ⟨high,d,hd,arity⟩
  rcases bindError h with h | ⟨_,_,h⟩
  · obtain ⟨high,rfl⟩ := word h
    simp [closureCheck] at hk
    obtain ⟨rfl,rfl⟩ := hk
    refine ⟨high,d,hd,_,arity,?_⟩
    change ((32 + 8 * fields.size + 7) / 8) * 8 = 32 + 8 * fields.size
    omega
  rcases bindError h with h | ⟨_,_,h⟩
  · suffices Avoids e (captureStores fields) from (this h).elim
    unfold captureStores
    apply safeBind
    · apply safeMapList
      rintro ⟨kind,index⟩
      dsimp only [captureStore]
      split <;> exact pureSafe
    intro _
    exact pureSafe
  cases h


public theorem partialExceeds (src : Sources p m)
    (h : NativeRejection .partialApplications m k n) : Exceeds p k n := by
  obtain ⟨e,err,hk⟩ := h
  unfold internalizePartialApplications at err
  simp only [Bool.false_eq_true, ↓reduceIte] at err
  split at err
  case isFalse => cases err; simp [closureCheck] at hk
  split at err
  case isFalse => cases err; simp [closureCheck] at hk
  rcases bindError err with err | ⟨_,_,err⟩
  · obtain ⟨i,key,bad⟩ := failedMapIdx err
    split at bad
    · cases bad; simp [closureCheck] at hk
    rcases bindError bad with bad | ⟨_,_,bad⟩
    · exact keyError src bad hk
    cases bad
  rcases bindError err with err | ⟨_,_,err⟩
  · obtain ⟨op,mem,acc,bad⟩ := foldErrorAt err
    have orig := src.ops op (Array.mem_filter.mp mem).1
    split at bad
    case h_2 => cases bad; simp [closureCheck] at hk
    obtain ⟨⟨d,hd,arity⟩,_⟩ := orig
    split at bad
    case isFalse => cases bad; simp [closureCheck] at hk
    split at bad
    case h_2 => cases bad; simp [closureCheck] at hk
    rename_i idx hit
    have lt := (numbered (xs := m.closureDispatch) hit).2
    split at bad
    case h_2 => cases bad; simp [closureCheck] at hk
    split at bad
    case h_2 => cases bad; simp [closureCheck] at hk
    rcases bindError bad with bad | ⟨_,_,bad⟩
    · obtain ⟨high,rfl⟩ := word bad
      simp [closureCheck] at hk
      obtain ⟨rfl,rfl⟩ := hk
      exact ⟨high,Nat.lt_of_lt_of_le lt src.dispatch⟩
    rcases bindError bad with bad | ⟨_,_,bad⟩
    · obtain ⟨high,rfl⟩ := word bad
      simp [closureCheck] at hk
      obtain ⟨rfl,rfl⟩ := hk
      exact ⟨high,d,hd,arity.symm⟩
    cases bad
  cases err

/-- All the size-reporting native installers, with their actual planning inputs. -/
public theorem nativeExceeds (src : Sources p m) {step : ResidentLinker.Step}
    (h : NativeRejection step m k n) : Exceeds p k n := by
  cases step with
  | immediateNaturals => exact literalExceeds (.inl rfl) (fun _ _ => src.ops _) h
  | stringLiterals => exact literalExceeds (.inr rfl) (fun _ _ => src.ops _) h
  | closureProjections => exact runtimeExceeds src (.inl rfl) h
  | closureMatches => exact runtimeExceeds src (.inr rfl) h
  | partialApplications => exact partialExceeds src h
  | cacheSets => exact cacheExceeds src h
  | releases => exact releaseExceeds src h
  | _ => exact False.elim h

end Fir.Compiler.LinkCoverageGeneral.FirstFailure
