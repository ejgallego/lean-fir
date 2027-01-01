module

public import Fir.Compiler.LinkCoverage.ClosureRefusal
import all Fir.Compiler.LinkCoverage.FirstFailure
import all Fir.Wasm.Emit.ResidentRelease
import all Fir.Wasm.Emit.ResidentCache

/-! # Descriptor table checks for release and cache installation -/

namespace Fir.Compiler.LinkCoverageGeneral.FirstFailure
open Lean Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Concrete Fir.Compiler.Contract

variable {p : ImpureProgram} {m : Fir.Wasm.Module} {k : TargetSizeLimit} {n : Nat}

private theorem safeMapList {α β ε : Type} {e : ε} {xs : List α} {f : α → Except ε β}
    (h : ∀ a, Avoids e (f a)) : Avoids e (xs.mapM f) := by
  induction xs with
  | nil => exact fun eq => nomatch eq
  | cons a xs ih =>
    rw [List.mapM_cons]
    apply safeBind (h a)
    intro _
    apply safeBind ih
    intro _
    exact pureSafe

section Release
open ResidentRelease
variable {e : ResidentRelease.LinkError}

private theorem releaseBody (src : Sources p m) (hk : releaseCheck e k n)
    (miss : ¬Exceeds p k n) (recycle : Bool) (ds : List (Array AbiKind)) (idx : Nat)
    (sub : ds ⊆ m.closureDescriptors.toList) (size : idx + ds.length < UInt32.size) :
    Avoids e (descriptorReleaseBody recycle ds idx) := by
  induction ds generalizing idx with
  | nil => exact fun eq => nomatch eq
  | cons d tl ih =>
    rw [descriptorReleaseBody]
    simp only [List.length_cons] at size
    apply safeBind
    · have lt : idx < UInt32.size := by omega
      simp [checkedWord, lt, Avoids, Except.mapError, pure, Except.pure]
    intro _
    apply safeBind
    · unfold checkedWord
      split
      · exact fun eq => nomatch eq
      intro eq
      cases eq
      simp [releaseCheck] at hk
      obtain ⟨rfl,rfl⟩ := hk
      obtain ⟨t,mem,lt⟩ := src.captures d (Array.mem_toList_iff.mp (sub List.mem_cons_self))
      apply miss
      refine ⟨?_,t,mem,lt⟩
      change UInt32.size - 1 < d.size
      omega
    intro _
    apply safeBind (ih (idx+1) (fun _ hm => sub (List.mem_cons_of_mem _ hm)) (by omega))
    intro _
    exact pureSafe

private theorem decrementSafe (src : Sources p m) (hk : releaseCheck e k n)
    (miss : ¬Exceeds p k n) (recycle : Bool) :
    Avoids e (decrementOnceFunction m.closureDescriptors recycle) := by
  unfold decrementOnceFunction
  split
  · intro eq
    cases eq
    simp [releaseCheck] at hk
    obtain ⟨rfl,rfl⟩ := hk
    apply miss
    refine ⟨?_,src.descriptors⟩
    change UInt32.size - 1 < _
    have : UInt32.size > 0 := by decide
    omega
  unfold decrementOnceBody alignedReleaseBody liveReleaseBody ordinaryReleaseBody
    lastReferenceReleaseBody ownedReleaseBody
  repeat' first
    | exact pureSafe
    | exact releaseBody src hk miss recycle _ _ (by exact fun _ h => h) (by simp; omega)
    | refine safeBind ?_ (fun _ => ?_)

public theorem releaseExceeds (src : Sources p m)
    (h : NativeRejection .releases m k n) : Exceeds p k n := by
  obtain ⟨e,err,hk⟩ := h
  apply Classical.byContradiction
  intro miss
  suffices Avoids e (internalizeReleases m false) from this err
  unfold internalizeReleases
  simp only [Bool.false_eq_true, ↓reduceIte]
  repeat' first
    | exact decrementSafe src hk miss _
    | apply pureSafe
    | apply safeIf
    | apply throwSafe; intro eq; cases eq; simp [releaseCheck] at hk
    | apply safeThrowBind; intro eq; cases eq; simp [releaseCheck] at hk
    | apply safeMapList; intro a; unfold operationFunction decrementWrapper checkedWord
    | refine safeBind ?_ (fun _ => ?_)
    | dsimp only
    | split

end Release

section Cache
open ResidentCache
variable {e : ResidentCache.LinkError}

private theorem cacheBody (src : Sources p m) (hk : cacheCheck e k n)
    (miss : ¬Exceeds p k n) (size : m.closureDescriptors.size < UInt32.size)
    (idx : Nat) : Avoids e (descriptorBody m.closureDescriptors idx) := by
  rw [descriptorBody]
  split
  case isFalse => exact pureSafe
  rename_i lt
  have sm : ¬ UInt32.size ≤ idx := by omega
  simp only [sm, ↓reduceIte, decide_false, Bool.false_or]
  split
  · rename_i big
    simp at big
    intro eq
    cases eq
    simp [cacheCheck] at hk
    obtain ⟨rfl,rfl⟩ := hk
    obtain ⟨d,hd,arity⟩ := src.captures _ (Array.getElem_mem lt)
    apply miss
    refine ⟨?_,d,hd,arity⟩
    change UInt32.size - 1 < _
    omega
  apply safeBind (cacheBody src hk miss size (idx+1))
  intro _
  exact pureSafe
termination_by m.closureDescriptors.size - idx

private theorem markSafe (src : Sources p m) (hk : cacheCheck e k n)
    (miss : ¬Exceeds p k n) :
    Avoids e (markPersistentFunction m.closureDescriptors) := by
  unfold markPersistentFunction
  split
  · intro eq
    cases eq
    simp [cacheCheck] at hk
    obtain ⟨rfl,rfl⟩ := hk
    apply miss
    refine ⟨?_,src.descriptors⟩
    change UInt32.size - 1 < _
    have : UInt32.size > 0 := by decide
    omega
  rename_i size
  unfold alignedBody liveBody ownedBody
  repeat' first
    | exact pureSafe
    | exact cacheBody src hk miss (Nat.lt_of_not_ge size) _
    | refine safeBind ?_ (fun _ => ?_)

public theorem cacheExceeds (src : Sources p m)
    (h : NativeRejection .cacheSets m k n) : Exceeds p k n := by
  obtain ⟨e,err,hk⟩ := h
  apply Classical.byContradiction
  intro miss
  suffices Avoids e (internalizeCacheSets m false) from this err
  unfold internalizeCacheSets
  simp only [Bool.false_eq_true, ↓reduceIte]
  repeat' first
    | exact markSafe src hk miss
    | apply pureSafe
    | apply safeIf
    | apply throwSafe; intro eq; cases eq; simp [cacheCheck] at hk
    | apply safeThrowBind; intro eq; cases eq; simp [cacheCheck] at hk
    | apply safeMapList; intro a; unfold cacheSetFunction
    | refine safeBind ?_ (fun _ => ?_)
    | dsimp only
    | unfold installCacheAwareRewind
    | split

end Cache

end Fir.Compiler.LinkCoverageGeneral.FirstFailure
