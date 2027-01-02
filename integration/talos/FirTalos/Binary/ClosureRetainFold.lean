module

public import FirTalos.Binary.ClosureRetain
public import FirTalos.Binary.ClosureRetainLoad
public import FirTalos.Binary.ClosureRetainPlan
public import FirTalos.Binary.ClosureRetainState

/-! A shared take visits the original slots in descriptor order. Capture words
are read from the immutable snapshot on the host. The helper loads them
after all earlier count updates, from the current memory. -/

@[expose] public section
set_option autoImplicit false

namespace FirTalos.Linking
open Lean Wasm Fir.LeanIR Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Compiler.Primitives FirTalos.Concrete

/-- The increment resolved from a call in the emitted take body. -/
def ClosureIncrementInstalled (sm : Fir.Wasm.Module) (n : Wasm.Module)
    (φ : Fir.Wasm.Instruction → Fir.Wasm.Instruction) : Prop :=
  ∃ name idx k f e wf,
    φ (.call (.runtime (.inc 1 true))) = .call (.declaration name) ∧
    FirTalos.callIndex? sm (.declaration name) = some idx ∧
    Fir.Wasm.Emit.ResidentReferenceCount.incrementFunction k 1 true = .ok f ∧
    FirTalos.Binary.HelperStays.Same f e ∧ FirTalos.function sm e = .ok wf ∧
    n.funcs[idx]? = some wf

variable {R : Store Host → Store Unit → Prop} {ends : Store Host → Prop}
  {start g : Nat} {a : Store Host} {b : Store Unit} {s : MemoryState}
  {tables : ClosureTables} {h h' : Spec.Heap .bits32} {am : AddrMap}
  {sm : Fir.Wasm.Module} {n : Wasm.Module}
  {φ : Fir.Wasm.Instruction → Fir.Wasm.Instruction}

/-- The checked increment is skipped precisely on the zero sentinel.
All global vectors give the same output memory. -/
private theorem closureRetain_one {w : Word32} {v : Spec.Value .bits32} {u : MemoryState}
    (writing : Writing R ends start g) (rel : R (replaceHeap a s) b)
    (live : MemRel true tables h s am)
    (obj : SpecObjectRel am w v) (step : Spec.retains h v = .ok h')
    (inc : retainClosureCapture s w = .ok u)
    (closed : n.imports = []) (installed : ClosureIncrementInstalled sm n φ) :
    ∃ name idx mem,
      φ (.call (.runtime (.inc 1 true))) = .call (.declaration name) ∧
      FirTalos.callIndex? sm (.declaration name) = some idx ∧
      R (replaceHeap a u) { b with mem := mem } ∧
      (UInt32.ofNat w.value = 0 → mem = b.mem) ∧
      (UInt32.ofNat w.value ≠ 0 → ∀ gs : List Wasm.Value,
        TerminatesWith {} n idx { b with globals := { globals := gs } } [objectArg w]
          (fun st out => st = { b with globals := { globals := gs }, mem := mem } ∧ out = [])) := by
  obtain ⟨name, idx, k, f, e, wf, rewrite, index, emitted, same, adapted, found⟩ := installed
  by_cases zero : UInt32.ofNat w.value = 0
  · have eq : w = Word32.zero := by
      rw [← Word32.ofUInt32_ofNat_value w, zero]
      rfl
    rw [eq, retainClosureCapture_zero] at inc
    cases inc
    exact ⟨name, idx, b.mem, rewrite, index, rel, fun _ => rfl, fun ne => (ne zero).elim⟩
  have nz : (w == Word32.zero) = false := by
    change (w.value == 0) = false
    apply beq_eq_false_iff_ne.mpr
    intro eq
    exact zero (by rw [eq]; rfl)
  obtain ⟨mem, post, run⟩ :=
    closureCapture_increment writing rel live obj nz step inc closed emitted same adapted found
  exact ⟨name, idx, mem, rewrite, index, post, fun eq => (zero eq).elim, fun _ => run⟩

/-- Execute all retains after a shared decrement. The child list may contain
aliases. Only the parent itself must be absent, as required by `Takeable`. -/
theorem closureRetain_fold {init : MemoryState} {hdr : Header} {bits : UInt32}
    {l : Spec.Location} {cell : Spec.HeapCell .bits32}
    {kinds : List AbiKind} {xs : List (Spec.Value .bits32)} {j : Nat}
    (writing : Writing R ends start g) (rel : R (replaceHeap a s) b)
    (live : MemRel true tables h s am)
    (mapped : am l = some (Word32.ofUInt32 bits))
    (alive : Spec.live h l = .ok cell)
    (stable : Untouched init hdr l (Word32.ofUInt32 bits) h s)
    (released : s.released = init.released)
    (len : kinds.length = xs.length)
    (inside : headerBytes + captureSlotBytes * (j + kinds.length) ≤ hdr.allocationBytes.toNat)
    (away : ∀ v ∈ xs, v.loc? ≠ some l)
    (each : ∀ (i : Nat) k v, kinds[i]? = some k → xs[i]? = some v →
      k.isObjectField = true ∧
        ∃ w, init.memory.readClosureCapture
          (closureCaptureAddress (Word32.ofUInt32 bits).value (j + i)) k = .ok (.word32 w) ∧
          CaptureRel am k w v)
    (transfer : xs.foldlM Spec.retains h = .ok h')
    (closed : n.imports = [])
    (inc : (∃ k ∈ kinds, k.isObjectField = true) → ClosureIncrementInstalled sm n φ) :
    ∃ words t mem,
      readClosureOwnedReferences init (Word32.ofUInt32 bits) j kinds = .ok words ∧
      words.foldlM retainClosureCapture s = .ok t ∧
      R (replaceHeap a t) { b with mem := mem } ∧
      MemRel true tables h' t am ∧ Spec.live h' l = .ok cell ∧
      Untouched init hdr l (Word32.ofUInt32 bits) h' t ∧ t.released = init.released ∧
      ∀ gs : List Wasm.Value, ClosureRetainPlan sm n φ bits mem kinds j
        { b with globals := { globals := gs } } := by
  induction kinds generalizing xs j h s b with
  | nil =>
    cases xs with
    | nil =>
      cases transfer
      exact ⟨[], s, b.mem, rfl, rfl, rel, live, alive, stable, released, fun _ => rfl⟩
    | cons => simp at len
  | cons k ks ih =>
    cases xs with
    | nil => simp at len
    | cons v vs =>
      obtain ⟨owned, w, read, capture⟩ := each 0 k v rfl rfl
      obtain ⟨x, obj, stands⟩ := capture.stands
      rw [Nat.add_zero] at read
      rw [List.foldlM_cons] at transfer
      cases step : Spec.retains h v with
      | error => simp [step, bind, Except.bind] at transfer
      | ok middle =>
        simp only [step, bind, Except.bind] at transfer
        have stored : Spec.retains h x = .ok middle := by
          rcases stands with rfl | ⟨rfl, plain⟩
          · exact step
          · exact retains_idle _ _ _ plain step
        obtain ⟨u, retained, _, image, free, untouched, same⟩ :=
          retain_one_with (closureRetain_stable (tables := tables) (s₀ := init)
            (hdr := hdr) mapped) ⟨live.2, stable, released⟩ live.1 obj stored
        have parent := closureRetain_live (away v (by simp)) alive step
        have slot : headerBytes + captureSlotBytes * (j + 1) ≤ hdr.allocationBytes.toNat :=
          le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by simp)) _) inside
        obtain ⟨bound, load⟩ :=
          closureRetain_load (writing.store rel) live mapped alive stable slot owned read
        obtain ⟨name, idx, mem, rewrite, index, imageRel, zero, run⟩ :=
          closureRetain_one writing rel live obj stored retained closed (inc ⟨k, by simp, owned⟩)
        obtain ⟨words, t, out, get, rest, related, post, existsParent, untouched', same', plan⟩ :=
          ih (xs := vs) (j := j + 1) (h := middle) imageRel ⟨image, free⟩ parent
            untouched same (by simpa using len)
            (by rwa [show j + 1 + ks.length = j + (k :: ks).length by simp; omega])
            (fun v mem => away v (List.mem_cons_of_mem _ mem))
            (by
              intro i kind val hk hv
              rw [show j + 1 + i = j + (i + 1) by omega]
              exact each (i + 1) kind val hk hv)
            transfer (by
              rintro ⟨kind, mem, isObj⟩
              exact inc ⟨kind, List.mem_cons_of_mem _ mem, isObj⟩)
        refine ⟨w :: words, t, out, ?_, ?_, related, post, existsParent, untouched', same', ?_⟩
        · rw [readClosureOwnedReferences]
          simp only [owned, ↓reduceIte, read, liftMemory, bind, Except.bind, get]
          rfl
        · rw [List.foldlM_cons, retained]
          exact rest
        · intro gs
          rw [ClosureRetainPlan, ite_eq_left owned]
          dsimp only
          rw [load]
          exact ⟨bound, name, idx, mem, rewrite, index, zero, fun nz => run nz gs, plan gs⟩

end FirTalos.Linking
