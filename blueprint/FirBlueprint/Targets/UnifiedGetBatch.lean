import FirBlueprint.Targets.UnifiedGetSource

/-! Feed an arbitrary list of indices to one compiled export, keeping
the same physical receiver and every result. An in-range read can succeed
even after the last available reference count increment has been consumed. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.ArrayFragment
open private word_eq from FirBlueprint.Targets.UnifiedGetExecutable

open private TypedArguments TypedArguments.object TypedArguments.erased TypedArguments.nil
  TypedArguments.request from FirBlueprint.Targets.ArrayFragmentPreservation
open private immediateRelated from FirBlueprint.Targets.CoreFragmentPreservation

namespace FirBlueprint.Targets.UnifiedFragment.RetainedRead

def runIndices (m : Wasm.Module) (idx : Nat) (env : Wasm.HostEnv Host) (addr : Word32) :
    List Small → Wasm.Store Host → Wasm.Result Host
  | [], st => .Success [] st
  | i :: is, st =>
    match Wasm.run 1 m idx st (arguments addr addr (encode i)) env with
    | .Success values next =>
      match runIndices m idx env addr is next with
      | .Success rest final => .Success (values ++ rest) final
      | failed => failed
    | failed => failed

def batch? (xs : Array Small) (indices : List Small) (cap extra : Nat) :
    Option (Wasm.Result Host) := do
  let c ← (checkUnifiedCompilation program).toOption
  let (st, addr) ← prepare c xs cap extra
  let idx ← c.target.wasmModule.findExport entry.toString
  return runIndices c.target.wasmModule idx c.hosts.env addr indices st

structure Active (xs : Array Small) (cap extra : Nat) (w : RefinementWitness)
    (addr : Word32) (st : Wasm.Store Host) (tr : Array ExternalEvent) : Prop where
  fits : Fits xs cap extra
  installed : st.host.externals = unifiedProvider
  related : ConcreteRuntimeRel st.host.runtime w (traced xs cap extra tr)
  receiver : ValueRel w .tobject (.word32 addr) (.object (.heap 0))
  tags : w.promotedTags = []
  mapped : w.locations.lookup? 0 = some addr
  base : addr.value = heapBase
  cursor : st.host.runtime.heap.heapCursor = heapBase + residentArrayAllocationBytes cap
  clean : st.host.failure? = none

variable {tr : Array ExternalEvent} {xs : Array Small} {cap extra : Nat} {w : RefinementWitness} {addr : Word32}
  {st : Wasm.Store Host} {m : Wasm.Module} {env : Wasm.HostEnv Host}

private theorem eventRel {word : Word32} {i : Small}
    (receiver : ValueRel w .tobject (.word32 addr) (.object (.heap 0)))
    (repr : ValueRel w .tobject (.word32 word) (selectedValue xs i)) :
    ConcreteExternalEventRel w
      ((request addr addr (encode i)).event (.word32 word)) (event xs i) := by
  have typed : TypedArguments w [.erased, .tobject, .tobject, .tobject]
      [.word32 .zero, .word32 addr, .word32 addr, .word32 (encode i)]
      (event xs i).args.toList :=
    TypedArguments.erased (TypedArguments.object receiver (TypedArguments.object receiver
      (TypedArguments.object (immediateRelated w (Nat.le_of_lt_succ i.isLt)) TypedArguments.nil)))
  have arg : ConcreteExternalRequestRel w (request addr addr (encode i))
      (operation.request (event xs i).args) :=
    TypedArguments.request typed operation .tobject (by cbv) (by cbv)
  exact arg.event (.refl _) repr

theorem start (c : UnifiedCompilation) (fits : Fits xs cap extra) :
    ∃ st addr w, prepare c xs cap extra = some (st, addr) ∧ Active xs cap extra w addr st #[] := by
  obtain ⟨st, addr, w, made, installed, related, receiver, tags, mapped, base, cursor, _⟩ :=
    prepare_ok c xs fits.1 fits.2.1 fits.2.2
  refine ⟨st, addr, w, made, fits, installed, ?_, receiver, tags, mapped, base, cursor, ?_⟩ <;> (
    unfold prepare at made
    simp only [Bind.bind, Option.bind] at made
    split at made <;> try contradiction
    dsimp only at made
    split at made <;> try contradiction
    cases made)
  · exact ConcreteRuntimeRel.initial related rfl rfl rfl (cacheDeclarations c.symbolic)
  · rfl

theorem Active.step (s : Active xs cap extra w addr st tr) (layout : Layout m env)
    (i : Small) (ok : 1 + extra + charge xs i < UInt32.size) :
    ∃ next, Wasm.run 1 m 1 st (arguments addr addr (encode i)) env =
        .Success [answer xs i] next ∧
      Active xs cap (extra + charge xs i) w addr next (tr.push (event xs i)) := by
  obtain ⟨read, credit⟩ := selection i s.fits.1 s.fits.2.2 s.receiver
  have heapRel : LiveHeapRel st.host.runtime.heap w (source xs cap extra) :=
    s.related.heap.auxiliary rfl rfl
  obtain ⟨after, inc, cases⟩ := outcome (before := st.host.runtime) heapRel read credit.live
  rcases cases with ⟨bad, _⟩ | ⟨_, heap, word, call, repr, post, cursor⟩
  · have full := credit.full_iff.mp bad
    unfold allowance at full
    unfold charge at ok
    split at full <;> simp_all only [ite_true, ite_false, reduceCtorEq, Option.some.injEq]
    omega
  · have exactInc := sourceRetain (xs := xs) (cap := cap) i extra #[]
    have eq : after = source xs cap (extra + charge xs i) := Except.ok.inj (inc.symm.trans exactInc)
    subst after
    rw [← word_eq s.tags s.mapped s.base repr]
    refine ⟨_, success layout s.installed call,
      ⟨⟨s.fits.1, s.fits.2.1, by omega⟩, s.installed, ?_, s.receiver, s.tags, s.mapped,
        s.base, cursor.trans s.cursor, rfl⟩⟩
    exact ⟨post.auxiliary rfl rfl, s.related.globals, s.related.world,
      s.related.trace.push (eventRel s.receiver repr)⟩

theorem Active.stop (s : Active xs cap extra w addr st tr) (layout : Layout m env)
    (i : Small) (full : 1 + extra = UInt32.size - 1) (outside : xs.size ≤ i.val) :
    ∃ last msg, Wasm.run 1 m 1 st (arguments addr addr (encode i)) env = .Trap last msg ∧
      last.host.failure? = some IncrementFirstOverflow.overflowFailure ∧
      last.host.runtime = st.host.runtime := by
  obtain ⟨read, credit⟩ := selection i s.fits.1 s.fits.2.2 s.receiver
  have empty : allowance xs i extra = some 0 := by
    simp [allowance, Nat.not_lt.mpr outside]
    omega
  rw [empty] at credit
  have ready : Ready st w (request addr addr (encode i)) (selectedValue xs i) (some 0) :=
    ⟨s.installed, source xs cap extra, s.related.heap.auxiliary rfl rfl, read, credit⟩
  obtain ⟨_, _, ran, fault, same, _⟩ := ready.stop layout
  exact ⟨_, _, ran, fault, same⟩

theorem Active.finish (s : Active xs cap extra w addr st tr) (layout : Layout m env)
    (indices : List Small) (can : 1 + extra + misses xs indices < UInt32.size) :
    ∃ last, runIndices m 1 env addr indices st = .Success (indices.map (answer xs)) last ∧
      Active xs cap (extra + misses xs indices) w addr last
        (tr ++ (indices.map (event xs)).toArray) := by
  induction indices generalizing extra st tr with
  | nil => exact by simpa [runIndices, misses] using s
  | cons i is ih =>
    have add : misses xs (i :: is) = charge xs i + misses xs is := by simp [misses]
    rw [add] at can
    obtain ⟨next, step, active⟩ := s.step layout i (by omega)
    obtain ⟨last, ran, done⟩ := ih active (by omega)
    rw [runIndices, step]
    simp only [ran, List.singleton_append, List.map_cons, add, ← Nat.add_assoc]
    exact ⟨_, rfl, by simpa using done⟩

/-- The selected fallback needs exactly one more increment than the
caller can afford. No restriction is imposed on the unused suffix. -/
def FirstMiss (xs : Array Small) (indices : List Small) (extra : Nat)
    (prior : List Small) (i : Small) : Prop :=
  (∃ tail, indices = prior ++ i :: tail) ∧ xs.size ≤ i.val ∧
    1 + extra + misses xs prior = UInt32.size - 1

theorem first_miss (indices : List Small) (count : 1 + extra < UInt32.size)
    (tooMany : UInt32.size ≤ 1 + extra + misses xs indices) :
    ∃ prior i, FirstMiss xs indices extra prior i := by
  induction indices generalizing extra with
  | nil => simp [misses] at tooMany; omega
  | cons i is ih =>
    have add : misses xs (i :: is) = charge xs i + misses xs is := by simp [misses]
    rw [add] at tooMany
    by_cases ok : 1 + extra + charge xs i < UInt32.size
    · obtain ⟨prior, j, ⟨tail, rfl⟩, outside, full⟩ := ih
        (extra := extra + charge xs i) (by omega) (by omega)
      refine ⟨i :: prior, j, ⟨tail, rfl⟩, outside, ?_⟩
      simp only [misses, List.map_cons, List.sum_cons] at full ⊢
      omega
    · have h := Nat.le_of_not_gt ok
      unfold charge at h
      refine ⟨[], i, ⟨is, rfl⟩, ?_, ?_⟩
      · split at h <;> omega
      · change 1 + extra = UInt32.size - 1
        split at h
        · exact False.elim (Nat.not_le.mpr count h)
        · rw [Nat.le_antisymm h count, Nat.add_sub_cancel]

private theorem trap_append {prior tail : List Small} {values ready last msg}
    (paid : runIndices m 1 env addr prior st = .Success values ready)
    (failed : runIndices m 1 env addr tail ready = .Trap last msg) :
    runIndices m 1 env addr (prior ++ tail) st = .Trap last msg := by
  induction prior generalizing st values with
  | nil => cases paid; exact failed
  | cons i is ih =>
    rw [runIndices] at paid
    rw [List.cons_append, runIndices]
    cases h : Wasm.run 1 m 1 st (arguments addr addr (encode i)) env <;>
      rw [h] at paid <;> try contradiction
    rename_i words next
    dsimp only at paid ⊢
    cases t : runIndices m 1 env addr is next <;> rw [t] at paid <;> try contradiction
    cases paid
    rw [ih t]

theorem Active.failAt {indices prior : List Small} {i : Small}
    (s : Active xs cap extra w addr st tr) (layout : Layout m env)
    (bad : FirstMiss xs indices extra prior i) :
    ∃ last msg, runIndices m 1 env addr indices st = .Trap last msg ∧
      last.host.failure? = some IncrementFirstOverflow.overflowFailure ∧
      last.host.runtime.heap.heapCursor = heapBase + residentArrayAllocationBytes cap ∧
      ConcreteRuntimeRel last.host.runtime w
        (traced xs cap (extra + misses xs prior) (tr ++ (prior.map (event xs)).toArray)) := by
  obtain ⟨⟨tail, rfl⟩, outside, full⟩ := bad
  obtain ⟨mid, ran, active⟩ := s.finish layout prior (by omega)
  obtain ⟨last, msg, failed, fault, same⟩ := active.stop layout i (by omega) outside
  refine ⟨last, msg, trap_append ran ?_, fault, ?_, ?_⟩
  · rw [runIndices, failed]
  · rw [same]; exact active.cursor
  · rw [same]; exact active.related


end FirBlueprint.Targets.UnifiedFragment.RetainedRead
