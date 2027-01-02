module

public import FirTalos.Binary.ArrayPushSlots
public import FirTalos.Binary.HelperStays
public import FirTalos.ResidentIncrement
public import FirTalos.Binary.RegionHeader

/-!
# Incrementing a copied reference with unfinished destination slots

Compare two runs of the installed increment function. It reads only the
referenced object's header. Both stores have this header, even though only
one of them has received the whole array payload.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.ArrayPushIncrement

open Wasm Fir.Wasm.Concrete FirTalos.Concrete FirTalos.Linking
open FirTalos.ResidentArrayReads FirTalos.ResidentIncrement
open FirTalos.Binary.HelperStays FirTalos.Binary.ArrayPushSlots

variable {n : Wasm.Module} {idx : Nat} {sm : Fir.Wasm.Module}
    {incActual : Fir.Wasm.Function} {wf : Wasm.Function}
    {a : Store Host} {complete actual : Store Unit} {w : Word32} {s t : MemoryState}
    {start g size k : Nat} {dst : UInt32} {next : Wasm.Mem}

/-- The exact memory postcondition of the resident increment. Only a
successful header read can require a write. -/
private def updated (s : MemoryState) (w : Word32) (mem : Wasm.Mem) : Wasm.Mem :=
  match s.readLiveHeader w with
  | .ok hdr => after mem (UInt32.ofNat w.value) hdr 1
  | .error _ => mem

/-- Execute the same code in either memory without a whole-memory
assumption about the unwritten slots. -/
private theorem execute {st : Store Unit}
    (closed : n.imports = []) (same : Same once incActual)
    (adapted : FirTalos.function sm incActual = .ok wf)
    (found : n.funcs[idx]? = some wf)
    (inc : incrementReference s w 1 true = .ok t)
    (headers : ∀ hdr, s.readLiveHeader w = .ok hdr →
      HeaderAt st.mem (UInt32.ofNat w.value) hdr) :
    Wasm.TerminatesWith {} n idx st [objectArg w]
      (fun result out => result = { st with mem := updated s w st.mem } ∧ out = []) := by
  obtain ⟨N, runs⟩ :=
    body_runs_of_header (module := n) (env := {}) (st := st) (idx := idx) (tail := [])
      (Post := fun mem => mem = updated s w st.mem) (amount := 1) (check := true)
      same.body ⟨same.params, same.results, same.locals⟩ adapted
      (by simp [closed]) (by simpa [closed] using found) inc (by
        intro notHeap _
        unfold updated
        split
        · next read =>
          exact absurd (MemoryState.PrefixExtension.readLiveHeader_facts _ _ _ read).1 notHeap
        · rfl) (by
        intro hdr read
        exact ⟨headers hdr read, by simp only [updated, read]⟩)
  obtain ⟨_, _, ran, rfl, _, rfl, rfl⟩ := runs N (Nat.le_refl N)
  exact .of_run _ _ _ ran ⟨rfl, rfl⟩

/-- The caller supplies the receiver read from the live heap, the disjoint
allocation, and the already related complete run. The same update in the
partial store preserves every byte equality outside the deferred suffix. -/
theorem framed
    (closed : n.imports = []) (same : Same once incActual)
    (adapted : FirTalos.function sm incActual = .ok wf)
    (found : n.funcs[idx]? = some wf)
    (sv : StoreView start g a complete)
    (pages : complete.mem.pages = actual.mem.pages)
    (frame : ∀ x, ¬ deferredSlotBytes dst k size x →
      complete.mem.bytes x = actual.mem.bytes x)
    (target : w.classify ≠ .heap ∨ ∃ hdr, ClosureRegion a.host.runtime.heap w hdr ∧
      (w.value + hdr.allocationBytes.toNat ≤ dst.toNat ∨
        dst.toNat + headerBytes + 4 * (size + 1) ≤ w.value))
    (inc : incrementReference a.host.runtime.heap w 1 true = .ok t)
    (completeRun : Wasm.TerminatesWith {} n idx complete [objectArg w]
      (fun st out => st = { complete with mem := next } ∧ out = [])) :
    ∃ s1, Wasm.TerminatesWith {} n idx actual [objectArg w]
        (fun st out => st = s1 ∧ out = []) ∧
      s1 = { actual with mem := s1.mem } ∧ next.pages = s1.mem.pages ∧
      ∀ x, ¬ deferredSlotBytes dst k size x → next.bytes x = s1.mem.bytes x := by
  have paired : ∀ hdr, a.host.runtime.heap.readLiveHeader w = .ok hdr →
      HeaderAt complete.mem (UInt32.ofNat w.value) hdr ∧
      HeaderAt actual.mem (UInt32.ofNat w.value) hdr := by
    intro hdr read
    obtain ⟨isHeap, _, _, least, _, _⟩ :=
      MemoryState.PrefixExtension.readLiveHeader_facts _ _ _ read
    rcases target with no | ⟨_, region, apart⟩
    · exact absurd isHeap no
    cases Except.ok.inj (read.symm.trans region.read)
    have h := readHeader sv region
    refine ⟨h, ?_⟩
    have cap : complete.mem.pages * wasmPageBytes ≤ UInt32.size := by
      obtain ⟨_, resident, _⟩ := sv.memory
      rw [← resident.size_eq]
      exact resident.size_le
    apply FirTalos.ResidentArrayReads.HeaderAt.of_bytes_eq cap pages.symm h
    intro x lo hi
    have word : (UInt32.ofNat w.value).toNat = w.value :=
      UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using w.isLt)
    exact (frame x (by unfold deferredSlotBytes; omega)).symm
  obtain ⟨fuel, runs⟩ := execute (st := complete) closed same adapted found inc
    (fun hdr read => (paired hdr read).1)
  obtain ⟨_, _, ran, result, _⟩ := runs fuel (Nat.le_refl fuel)
  have link := (completeRun.toPartiallyMeets _ _ _ ran).1.symm.trans result
  have eq : next = updated a.host.runtime.heap w complete.mem :=
    congrArg (fun st : Store Unit => st.mem) link
  rw [eq]
  refine ⟨_, execute (st := actual) closed same adapted found inc
    (fun hdr read => (paired hdr read).2), rfl, ?_⟩
  dsimp only
  unfold updated
  split
  · unfold after
    split
    · exact ⟨pages, frame⟩
    · exact ⟨pages, fun x out => write32_byte_congr (frame x out) _ _⟩
  · exact ⟨pages, frame⟩

end FirTalos.Binary.ArrayPushIncrement
