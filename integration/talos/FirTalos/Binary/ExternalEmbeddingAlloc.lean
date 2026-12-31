module

public import FirTalos.Binary.ExternalEmbeddingHeap

/-!
# Heap correspondence after scalar-host allocation

When the scalar host allocates one object, extend the heap renaming with the
pair of newly appended heap indices. Existing pairs remain unchanged.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalEmbedding

open Fir.LeanIR.Spec Fir.Compiler

private theorem v_mono {ρ σ : Renaming} (ext : Extends ρ σ) :
    ∀ {v w : Val}, V ρ v w → V σ v w
  | _, _, .erased => .erased
  | _, _, .scalar x => .scalar x
  | _, _, .tagged n bound => .tagged n bound
  | _, _, .heap pair => .heap (ext pair)

private theorem vs_mono {ρ σ : Renaming} (ext : Extends ρ σ) {xs ys} :
    Vs ρ xs ys → Vs σ xs ys := by
  intro rel
  rcases rel with ⟨size, pointwise⟩
  refine ⟨size, ?_⟩
  intro i h₁ h₂
  exact v_mono ext (pointwise i h₁ h₂)

private theorem obj_mono {ρ σ : Renaming} (ext : Extends ρ σ) {x y : Obj} :
    ObjRel ρ x y → ObjRel σ x y := by
  intro rel
  cases rel with
  | ctor fields => exact .ctor ⟨fields.tag, vs_mono ext fields.fields,
      fields.usize, fields.bytes⟩
  | closure f n fields => exact .closure f n (vs_mono ext fields)
  | array fields => exact .array (vs_mono ext fields)
  | boxed s => exact .boxed s
  | string s => exact .string s
  | natural n => exact .natural n
  | integer i => exact .integer i
  | byteArray b => exact .byteArray b
  | opaque_ n => exact .opaque_ n

private theorem cell_mono {ρ σ : Renaming} {c d : Cell}
    (ext : Extends ρ σ) (rel : CellRel ρ c d) : CellRel σ c d := by
  refine ⟨rel.rc, rel.live, rel.persistent, rel.frozen, rel.charge, ?_⟩
  intro live
  exact obj_mono ext (rel.obj live)

private theorem pair_bounds {ρ : Renaming} {h k : H}
    (rel : Heaps ρ h k) {i j : Nat} (pair : ρ.pairs i j) :
    i < h.size ∧ j < k.size := by
  obtain ⟨c, d, hc, hd, _⟩ := rel.atPair pair
  exact ⟨(Array.getElem?_eq_some_iff.mp hc).choose,
    (Array.getElem?_eq_some_iff.mp hd).choose⟩

private theorem heapBytes_push (h : H) (x : Obj) :
    Fir.Compiler.Contract.heapBytes (h.push { object := x }) =
      Fir.Compiler.Contract.heapBytes h + Fir.Compiler.Contract.objectBytes x := by
  simp [Fir.Compiler.Contract.heapBytes]

private theorem getElem?_push_lt {h : H} {x : Obj} {i : Nat} {c : Cell}
    (bound : i < h.size) (lookup : h[i]? = some c) :
    (h.push { object := x })[i]? = some c := by
  have value : h[i] = c := (Array.getElem?_eq_some_iff.mp lookup).choose_spec
  rw [Array.getElem?_push_lt bound, value]

/-- Append one fresh pair to a heap renaming. -/
def extendAllocation (ρ : Renaming) (h k : H) (rel : Heaps ρ h k) : Renaming where
  pairs i j := ρ.pairs i j ∨ i = h.size ∧ j = k.size
  unique := by
    intro x y z xy xz
    rcases xy with old | ⟨hx, hy⟩
    · rcases xz with other | ⟨hx', hz⟩
      · exact ρ.unique old other
      · have bound := (pair_bounds rel old).1
        rw [hx'] at bound
        exact (Nat.lt_irrefl _ bound).elim
    · rcases xz with other | ⟨hx', hz⟩
      · have bound := (pair_bounds rel other).1
        rw [hx] at bound
        exact (Nat.lt_irrefl _ bound).elim
      · exact hy.trans hz.symm
  injective := by
    intro x y z xz yz
    rcases xz with old | ⟨hx, hz⟩
    · rcases yz with other | ⟨hy, hz'⟩
      · exact ρ.injective old other
      · have bound := (pair_bounds rel old).2
        rw [hz'] at bound
        exact (Nat.lt_irrefl _ bound).elim
    · rcases yz with other | ⟨hy, hz'⟩
      · have bound := (pair_bounds rel other).2
        rw [hz] at bound
        exact (Nat.lt_irrefl _ bound).elim
      · exact hx.trans hy.symm

/-- A matching object-size charge is the only additional fact needed to lift
heap correspondence over a host allocation. -/
theorem Heaps.alloc {ρ : Renaming} {h k : H} {x y : Obj}
    (heaps : Heaps ρ h k) (object : ObjRel ρ x y) :
    ∃ σ, Extends ρ σ ∧
      Heaps σ (Fir.LeanIR.Spec.alloc h x).1 (Fir.LeanIR.Spec.alloc k y).1 ∧
      V σ (Fir.LeanIR.Spec.alloc h x).2 (Fir.LeanIR.Spec.alloc k y).2 := by
  let σ := extendAllocation ρ h k heaps
  have charge := ObjRel.bytes object
  have extension : Extends ρ σ := fun {i j} pair => Or.inl pair
  refine ⟨σ, extension, ?_, ?_⟩
  · refine ⟨by simpa [Fir.LeanIR.Spec.alloc] using Nat.add_le_add_right heaps.size 1,
      ?_, ?_, ?_⟩
    · have bytesPush :
          Fir.Compiler.Contract.heapBytes (h.push { object := x }) ≤
            Fir.Compiler.Contract.heapBytes (k.push { object := y }) := by
        rw [heapBytes_push, heapBytes_push, charge]
        exact Nat.add_le_add_right heaps.bytes _
      simpa [Fir.LeanIR.Spec.alloc] using bytesPush
    · intro i bound
      by_cases old : i < h.size
      · obtain ⟨j, pair⟩ := heaps.total i old
        exact ⟨j, Or.inl pair⟩
      · have atEnd : i = h.size := by simp [Fir.LeanIR.Spec.alloc] at bound; omega
        exact ⟨k.size, Or.inr ⟨atEnd, rfl⟩⟩
    · intro i j pair
      change ρ.pairs i j ∨ i = h.size ∧ j = k.size at pair
      rcases pair with old | ⟨hi, hj⟩
      · obtain ⟨c, d, hc, hd, cell⟩ := heaps.atPair old
        refine ⟨c, d, ?_, ?_, cell_mono extension cell⟩
        · simpa only [Fir.LeanIR.Spec.alloc] using
            getElem?_push_lt (pair_bounds heaps old).1 hc
        · simpa only [Fir.LeanIR.Spec.alloc] using
            getElem?_push_lt (pair_bounds heaps old).2 hd
      · subst i
        subst j
        refine ⟨({ object := x } : Cell), ({ object := y } : Cell), ?_, ?_, ?_⟩
        · simp [Fir.LeanIR.Spec.alloc]
        · simp [Fir.LeanIR.Spec.alloc]
        · exact ⟨rfl, rfl, rfl, rfl, charge, fun _ => obj_mono extension object⟩
  · exact .heap (Or.inr ⟨rfl, rfl⟩)

end FirTalos.Binary.ExternalEmbedding
