module

public import FirTalos.Resident.FreeListsSearch
public import FirTalos.ConcreteResidentReleasedBlockReuse
import all Fir.Wasm.Emit.ResidentAllocator

/-!
# The emitted allocator and recycler

* `alloc_reuse`: with a released block of the size, the allocator returns the
  first one of the model.
* `alloc_bump`: without one, it allocates at the frontier.
* `alloc_oom`: without one and without enough memory, it traps.
* `recycle_push`: the recycler puts a block in front of the list.

Each theorem also gives `FreeLists` for the new memory.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Resident.Reuse

open Fir.Wasm.Concrete
open FirTalos.Concrete FirTalos.Concrete.ResidentAllocator

/-- The frontier global and the memory agree with a frontier. -/
structure AtFrontier {host : Type} (st : Wasm.Store host) (frontierIndex frontier : Nat) : Prop where
  global : st.globals.globals[frontierIndex]? = some (.i32 (UInt32.ofNat frontier))
  base : heapBase ≤ frontier
  aligned : frontier % 8 = 0
  inside : frontier ≤ st.mem.pages * wasmPageBytes
  pages : st.mem.pages ≤ 65536

/-- The number of pages for `n` bytes. -/
def pagesFor (n : Nat) : Nat := (n - 1) / wasmPageBytes + 1

/-- The store after an allocation at the frontier. -/
def bumped {host : Type} (st : Wasm.Store host) (frontierIndex end_ : Nat) : Wasm.Store host :=
  setFrontierStore { st with mem := { st.mem with pages := max st.mem.pages (pagesFor end_) } } frontierIndex (UInt32.ofNat end_)

variable {host : Type} {m : Wasm.Module} {env : Wasm.HostEnv host} {Q : Wasm.Assertion host} {st : Wasm.Store host}
  {frontierIndex frontier : Nat} {blocks : ReleasedBlockIndex}

theorem AtFrontier.bumped (here : AtFrontier st frontierIndex frontier) {bytes : Nat} (aligned : bytes % 8 = 0)
    (fits : frontier + bytes < UInt32.size) : AtFrontier (bumped st frontierIndex (frontier + bytes)) frontierIndex (frontier + bytes) := by
  have base : 1024 ≤ frontier := here.base
  have size : UInt32.size = 4294967296 := rfl
  have page : wasmPageBytes = 65536 := rfl
  have pages := here.pages
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp here.global
  have same : (Reuse.bumped st frontierIndex (frontier + bytes)).mem.pages = max st.mem.pages (pagesFor (frontier + bytes)) := rfl
  refine ⟨by simp [Reuse.bumped, setFrontierStore, lt], Nat.le_trans here.base (Nat.le_add_right ..),
    by have := here.aligned; omega, ?_, ?_⟩
  · rw [same, page]
    have : pagesFor (frontier + bytes) ≤ max st.mem.pages (pagesFor (frontier + bytes)) := Nat.le_max_right ..
    simp only [pagesFor, page] at this ⊢
    omega
  · rw [same]
    simp only [pagesFor, page]
    omega

/-- A write to memory keeps the frontier. -/
theorem AtFrontier.write (here : AtFrontier st frontierIndex frontier) {mem : Wasm.Mem} (pages : mem.pages = st.mem.pages) :
    AtFrontier { st with mem } frontierIndex frontier :=
  ⟨here.global, here.base, here.aligned, by simpa only [pages] using here.inside, by simpa only [pages] using here.pages⟩

/-- The code that computes the address of the table entry for a size. -/
theorem wp_entry {bytes i k : Nat} {L L' : Wasm.Locals} {rest : Wasm.Program} (least : 8 ≤ bytes) (fits : bytes < UInt32.size)
    (one : L.get i = some (.i32 (UInt32.ofNat bytes)))
    (set : ∀ vs, ({ L with values := vs } : Wasm.Locals).set? k (.i32 (entryAt (slot bytes))) = some { L' with values := vs })
    (values : L.values = L'.values) (next : Wasm.wp m rest Q st L' env) :
    Wasm.wp m (.localGet i :: .const 3 :: .shrU :: .const 1 :: .sub :: .const 255 :: .and :: .const 4 :: .mul :: .localSet k :: rest)
      Q st L env := by
  simp only [Wasm.wp_localGet_cons, one, Wasm.wp_const_cons, Wasm.wp_shrU_cons, Wasm.wp_sub_cons, Wasm.wp_and_cons, Wasm.wp_mul_cons]
  rw [show (4 : UInt32) * ((255 : UInt32) &&& (UInt32.ofNat bytes >>> (3 % 32) - 1)) = entryAt (slot bytes) by
    rw [← bucketAddressWord_eq least fits, bucketAddressWord, UInt32.and_comm, UInt32.mul_comm]; rfl]
  exact wp_set set values next

/-- The allocator up to the choice between a released block and the frontier. -/
theorem wp_allocate {bytes : Nat} (sourceModule : Fir.Wasm.Module) (here : AtFrontier st frontierIndex frontier)
    (lists : FreeLists st.mem frontier blocks) (least : 32 ≤ bytes) (aligned : bytes % 8 = 0) (fits : bytes < UInt32.size)
    (hit : ∀ done x todo, inSlot blocks (slot bytes) = done ++ x :: todo → (∀ z ∈ done, z.bytes ≠ bytes) → x.bytes = bytes →
      Q (.Return { st with mem := st.mem.write32 (pointerTo (slot bytes) done) (st.mem.read32 (linkAt x)) } [.i32 (word x)]))
    (bump : (∀ z ∈ blocks, z.bytes ≠ bytes) → ∀ e s p n, Wasm.wp m (allocateSuffixProgram frontierIndex) Q st
      (searchFrame (UInt32.ofNat bytes) (UInt32.ofNat frontier) e s (entryAt (slot bytes)) 0 p n) env) :
    Wasm.wp m (allocateProgram sourceModule frontierIndex) Q st (allocateEntry (UInt32.ofNat bytes)) env := by
  have size : UInt32.size = 4294967296 := rfl
  have base : 1024 ≤ frontier := here.base
  have bytesNat : (UInt32.ofNat bytes).toNat = bytes := UInt32.toNat_ofNat_of_lt' fits
  have frontierNat : (UInt32.ofNat frontier).toNat = frontier := UInt32.toNat_ofNat_of_lt' lists.fits
  have table := Nat.le_trans here.base here.inside
  have entry := entry_toNat (slot_lt bytes)
  have lt := slot_lt bytes
  rw [allocateProgram, reuseSearchProgram_shape, reuseCandidateProgram_eq]
  simp only [allocatePrefixProgram, trapWhenTrueProgram, requireAlignedProgram, List.cons_append, List.nil_append]
  refine wp_not_below (x := UInt32.ofNat bytes) rfl (by rw [UInt32.lt_iff_toNat_lt, bytesNat]; simp; omega) ?_
  refine wp_aligned (x := UInt32.ofNat bytes) rfl (alignedWord_of_mod8 fits aligned) ?_
  rw [Wasm.wp_globalGet_cons, here.global]
  refine wp_set (L' := searchFrame (UInt32.ofNat bytes) (UInt32.ofNat frontier) 0 0 0 0 0 0) (fun _ => rfl) rfl ?_
  refine wp_not_below (x := UInt32.ofNat frontier) rfl (by rw [UInt32.lt_iff_toNat_lt, frontierNat]; simp; omega) ?_
  refine wp_aligned (x := UInt32.ofNat frontier) rfl (alignedWord_of_mod8 lists.fits here.aligned) ?_
  refine wp_entry (L' := searchFrame (UInt32.ofNat bytes) (UInt32.ofNat frontier) 0 0 (entryAt (slot bytes)) 0 0 0) (by omega) fits
    rfl (fun _ => rfl) rfl ?_
  refine wp_load (n := 4 * slot bytes) (x := entryAt (slot bytes)) rfl (by rw [entry]; rfl)
    (by simp only [heapBase] at table; omega) rfl ?_
  refine wp_set (L' := searchFrame (UInt32.ofNat bytes) (UInt32.ofNat frontier) 0 0 (entryAt (slot bytes))
    (st.mem.read32 (entryAt (slot bytes))) 0 0) (fun _ => rfl) rfl ?_
  rw [Wasm.wp_const_cons]
  refine wp_set (L' := searchFrame (UInt32.ofNat bytes) (UInt32.ofNat frontier) 0 0 (entryAt (slot bytes))
    (st.mem.read32 (entryAt (slot bytes))) 0 0) (fun _ => rfl) rfl ?_
  refine wp_search lists here.inside table fits hit fun none_ => bump fun z at_ same => ?_
  exact none_ z (List.mem_filter.mpr ⟨at_, by simp [same]⟩) same

/-- The allocation at the frontier, with or without new pages. -/
theorem wp_bump {bytes : Nat} {e s c n p g : UInt32} (memory32 : m.memIs64 = false) (here : AtFrontier st frontierIndex frontier)
    (fits : frontier + bytes < UInt32.size) (room : pagesFor (frontier + bytes) ≤ st.memoryCap m 0)
    (done : Q (.Return (bumped st frontierIndex (frontier + bytes)) [.i32 (UInt32.ofNat frontier)])) :
    Wasm.wp m (allocateSuffixProgram frontierIndex) Q st
      (searchFrame (UInt32.ofNat bytes) (UInt32.ofNat frontier) e s g c p n) env := by
  have size : UInt32.size = 4294967296 := rfl
  have base : 1024 ≤ frontier := here.base
  have page : wasmPageBytes = 65536 := rfl
  have pages := here.pages
  have sum : UInt32.ofNat frontier + UInt32.ofNat bytes = UInt32.ofNat (frontier + bytes) := (UInt32.ofNat_add ..).symm
  have need : pagesFor (frontier + bytes) ≤ 65536 := by simp only [pagesFor, page]; omega
  have oldNat : (UInt32.ofNat st.mem.pages).toNat = st.mem.pages := UInt32.toNat_ofNat_of_lt' (by omega)
  have needNat : (UInt32.ofNat (pagesFor (frontier + bytes))).toNat = pagesFor (frontier + bytes) := UInt32.toNat_ofNat_of_lt' (by omega)
  have needWord : pagesForEndWord (UInt32.ofNat (frontier + bytes)) = UInt32.ofNat (pagesFor (frontier + bytes)) := by
    apply UInt32.toNat_inj.mp
    rw [needNat]
    exact ResidentAllocatorRel.pagesForEnd_word_toNat (by omega) fits
  have global := here.global
  simp only [allocateSuffixProgram, oomWhenTrueProgram, pagesForEndProgram, List.cons_append, List.nil_append]
  refine wp_sum (x := UInt32.ofNat frontier) (y := UInt32.ofNat bytes) rfl rfl
    (L' := searchFrame (UInt32.ofNat bytes) (UInt32.ofNat frontier) (UInt32.ofNat (frontier + bytes)) s g c p n)
    (fun _ => by rw [sum]; rfl) rfl ?_
  refine wp_not_less (x := UInt32.ofNat (frontier + bytes)) (y := UInt32.ofNat frontier) rfl rfl (by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' fits, UInt32.toNat_ofNat_of_lt' (by omega)]; omega) ?_
  have needWord' : (1 : UInt32) + (UInt32.ofNat (frontier + bytes) - 1) >>> (16 % 32) = UInt32.ofNat (pagesFor (frontier + bytes)) := by
    rw [← needWord, UInt32.add_comm]; rfl
  simp only [searchFrame, Wasm.wp_localGet_cons, Wasm.wp_localSet_cons, Wasm.Locals.get, Wasm.Locals.set?, List.length_cons,
    List.length_nil, List.getElem?_cons_succ, List.getElem?_cons_zero, List.set_cons_succ, List.set_cons_zero, Nat.reduceAdd,
    Nat.reduceSub, Nat.reduceLT, ite_true, ite_false, Wasm.wp_const_cons, Wasm.wp_sub_cons, Wasm.wp_shrU_cons, Wasm.wp_add_cons,
    Wasm.wp_memorySize_cons, memory32, Wasm.sizeValue_false, Wasm.wp_ltU_cons, needWord']
  refine Wasm.wp_iff_cons rfl ?_
  by_cases grows : st.mem.pages < pagesFor (frontier + bytes)
  · rw [ite_eq_left (c := UInt32.ofNat st.mem.pages < _) (by rw [UInt32.lt_iff_toNat_lt, oldNat, needNat]; exact grows),
      ite_eq_left (by decide)]
    have grown := ResidentAllocatorRel.mem_grow_to_pages st.mem _ (st.memoryCap m 0) (Nat.le_of_lt grows) (by omega) room
    rw [UInt32.ofNat_sub (Nat.le_of_lt grows)] at grown
    have valid : ¬ UInt32.ofNat st.mem.pages = 4294967295 := fun eq => by
      have := congrArg UInt32.toNat eq
      rw [oldNat] at this
      change _ = 4294967295 at this
      omega
    simp only [Wasm.wp_localGet_cons, Wasm.wp_localSet_cons, Wasm.Locals.get, Wasm.Locals.set?, List.length_cons,
      List.length_nil, List.getElem?_cons_succ, List.getElem?_cons_zero, List.set_cons_succ, List.set_cons_zero, Nat.reduceAdd,
      Nat.reduceSub, Nat.reduceLT, ite_true, ite_false, Wasm.wp_const_cons, Wasm.wp_sub_cons, Wasm.wp_memoryGrow_cons, grown,
      Wasm.wp_eq_cons, show st.mem.pages.toUInt32 = UInt32.ofNat st.mem.pages from rfl, valid]
    refine Wasm.wp_iff_cons rfl ?_
    rw [ite_eq_right (by decide)]
    simp only [bumped, setFrontierStore, Nat.max_eq_right (Nat.le_of_lt grows)] at done
    simpa [global] using done
  · rw [ite_eq_right (c := UInt32.ofNat st.mem.pages < _) (by rw [UInt32.lt_iff_toNat_lt, oldNat, needNat]; exact grows),
      ite_eq_right (by decide)]
    simp only [bumped, setFrontierStore, Nat.max_eq_left (Nat.le_of_not_lt grows)] at done
    simpa [global] using done

/-- Without enough memory the allocator marks the frontier and traps. -/
theorem wp_oom {bytes : Nat} {e s c n p g : UInt32} (memory32 : m.memIs64 = false) (here : AtFrontier st frontierIndex frontier)
    (small : frontier < UInt32.size) (fits : bytes < UInt32.size)
    (full : UInt32.size ≤ frontier + bytes ∨
      st.mem.pages < pagesFor (frontier + bytes) ∧ st.memoryCap m 0 < pagesFor (frontier + bytes))
    (trap : Q (.Trap (setFrontierStore st frontierIndex Fir.Wasm.Emit.ResidentAllocator.oomFrontierMark) "unreachable")) :
    Wasm.wp m (allocateSuffixProgram frontierIndex) Q st
      (searchFrame (UInt32.ofNat bytes) (UInt32.ofNat frontier) e s g c p n) env := by
  have size : UInt32.size = 4294967296 := rfl
  have base : 1024 ≤ frontier := here.base
  have page : wasmPageBytes = 65536 := rfl
  have pages := here.pages
  have global := here.global
  have sum : UInt32.ofNat frontier + UInt32.ofNat bytes = UInt32.ofNat (frontier + bytes) := (UInt32.ofNat_add ..).symm
  have smallNat : (UInt32.ofNat frontier).toNat = frontier := UInt32.toNat_ofNat_of_lt' small
  simp only [allocateSuffixProgram, oomWhenTrueProgram, pagesForEndProgram, List.cons_append, List.nil_append]
  refine wp_sum (x := UInt32.ofNat frontier) (y := UInt32.ofNat bytes) rfl rfl
    (L' := searchFrame (UInt32.ofNat bytes) (UInt32.ofNat frontier) (UInt32.ofNat (frontier + bytes)) s g c p n)
    (fun _ => by rw [sum]; rfl) rfl ?_
  by_cases wraps : UInt32.size ≤ frontier + bytes
  · simp only [Wasm.wp_localGet_cons, searchFrame, Wasm.Locals.get, List.length_cons,
      List.length_nil, List.getElem?_cons_succ, List.getElem?_cons_zero, Nat.reduceAdd,
      Nat.reduceSub, Nat.reduceLT, ite_true, ite_false, Wasm.wp_ltU_cons]
    refine Wasm.wp_iff_cons rfl ?_
    rw [ite_eq_left (c := UInt32.ofNat (frontier + bytes) < _) (by
      rw [UInt32.lt_iff_toNat_lt, smallNat, UInt32.toNat_ofNat']
      change (frontier + bytes) % 4294967296 < _
      omega), ite_eq_left (by decide)]
    simpa [global, setFrontierStore] using trap
  have fits : frontier + bytes < UInt32.size := by omega
  have full : st.mem.pages < pagesFor (frontier + bytes) ∧ st.memoryCap m 0 < pagesFor (frontier + bytes) := by omega
  refine wp_not_less (x := UInt32.ofNat (frontier + bytes)) (y := UInt32.ofNat frontier) rfl rfl (by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' fits, smallNat]; omega) ?_
  have need : pagesFor (frontier + bytes) ≤ 65536 := by simp only [pagesFor, page]; omega
  have oldNat : (UInt32.ofNat st.mem.pages).toNat = st.mem.pages := UInt32.toNat_ofNat_of_lt' (by omega)
  have needNat : (UInt32.ofNat (pagesFor (frontier + bytes))).toNat = pagesFor (frontier + bytes) := UInt32.toNat_ofNat_of_lt' (by omega)
  have needWord : (1 : UInt32) + (UInt32.ofNat (frontier + bytes) - 1) >>> (16 % 32) = UInt32.ofNat (pagesFor (frontier + bytes)) := by
    rw [UInt32.add_comm]
    apply UInt32.toNat_inj.mp
    rw [needNat]
    exact ResidentAllocatorRel.pagesForEnd_word_toNat (by omega) fits
  simp only [searchFrame, Wasm.wp_localGet_cons, Wasm.wp_localSet_cons, Wasm.Locals.get, Wasm.Locals.set?, List.length_cons,
    List.length_nil, List.getElem?_cons_succ, List.getElem?_cons_zero, List.set_cons_succ, List.set_cons_zero, Nat.reduceAdd,
    Nat.reduceSub, Nat.reduceLT, ite_true, ite_false, Wasm.wp_const_cons, Wasm.wp_sub_cons, Wasm.wp_shrU_cons, Wasm.wp_add_cons,
    Wasm.wp_memorySize_cons, memory32, Wasm.sizeValue_false, Wasm.wp_ltU_cons, needWord]
  refine Wasm.wp_iff_cons rfl ?_
  rw [ite_eq_left (c := UInt32.ofNat st.mem.pages < _) (by rw [UInt32.lt_iff_toNat_lt, oldNat, needNat]; exact full.1),
    ite_eq_left (by decide)]
  have grown : st.mem.grow (UInt32.ofNat (pagesFor (frontier + bytes)) - UInt32.ofNat st.mem.pages) (st.memoryCap m 0) = none := by
    rw [← UInt32.ofNat_sub (Nat.le_of_lt full.1), Wasm.Mem.grow, UInt32.toNat_ofNat_of_lt' (by omega)]
    exact ite_eq_right (by omega)
  simp only [Wasm.wp_localGet_cons, Wasm.wp_localSet_cons, Wasm.Locals.get, Wasm.Locals.set?, List.length_cons,
    List.length_nil, List.getElem?_cons_succ, List.getElem?_cons_zero, List.set_cons_succ, List.set_cons_zero, Nat.reduceAdd,
    Nat.reduceSub, Nat.reduceLT, ite_true, ite_false, Wasm.wp_const_cons, Wasm.wp_sub_cons, Wasm.wp_memoryGrow_cons, grown,
    Wasm.wp_eq_cons]
  refine Wasm.wp_iff_cons rfl ?_
  rw [ite_eq_left (by decide)]
  simpa [global, setFrontierStore] using trap

section Allocator
variable {sourceModule : Fir.Wasm.Module} {target : Wasm.Function} {functionIndex bytes : Nat}

/-- The function returns what its body returns. -/
theorem allocate_returns
    (adapted : FirTalos.function sourceModule (Fir.Wasm.Emit.ResidentAllocator.allocateFunction frontierIndex) = .ok target)
    (notImport : m.imports[functionIndex]? = none) (found : m.funcs[functionIndex - m.imports.length]? = some target)
    {final : Wasm.Store host} {value : UInt32}
    (body : Wasm.wp m (allocateProgram sourceModule frontierIndex) (fun c => c = .Return final [.i32 value]) st
      (allocateEntry (UInt32.ofNat bytes)) env) :
    Wasm.TerminatesWith env m functionIndex st [.i32 (UInt32.ofNat bytes)] (fun st' values => st' = final ∧ values = [.i32 value]) := by
  obtain rfl := adaptedAllocateFunction_eq adapted
  refine FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found ?_
  refine Wasm.wp.conseq ?_ (FirTalos.Correctness.Wasm.wp_append_of_no_fallthrough (by simp) body)
  rintro _ rfl
  exact ⟨rfl, rfl⟩

theorem traps_of_wp {function : Wasm.Function} {args : List Wasm.Value} {final : Wasm.Store host} {message : String}
    (notImport : m.imports[functionIndex]? = none) (found : m.funcs[functionIndex - m.imports.length]? = some function)
    (body : Wasm.wp m function.body (fun c => c = .Trap final message) st
      (function.toLocals (args.take function.numParams).reverse) env) :
    ∃ fuel, ∀ more ≥ fuel, Wasm.run more m functionIndex st args env = .Trap final message := by
  unfold Wasm.wp at body
  obtain ⟨fuel, body⟩ := body
  refine ⟨fuel, fun more enough => ?_⟩
  rw [Wasm.run_eq notImport]
  simp only [found, body more enough]

/-- With a released block of the size, the allocator returns the first one. It changes one word:
the table entry, or the link of another released block. -/
theorem alloc_reuse
    (adapted : FirTalos.function sourceModule (Fir.Wasm.Emit.ResidentAllocator.allocateFunction frontierIndex) = .ok target)
    (notImport : m.imports[functionIndex]? = none) (found : m.funcs[functionIndex - m.imports.length]? = some target)
    (here : AtFrontier st frontierIndex frontier) (lists : FreeLists st.mem frontier blocks) {b : ReleasedBlock}
    {rest : ReleasedBlockIndex} (take : blocks.takeExact bytes = some (b, rest)) :
    ∃ place value, (place = entryAt (slot bytes) ∨ ∃ y ∈ rest, place = linkAt y) ∧
      FreeLists (st.mem.write32 place value) frontier rest ∧
      Wasm.TerminatesWith env m functionIndex st [.i32 (UInt32.ofNat bytes)]
        (fun st' values => st' = { st with mem := st.mem.write32 place value } ∧ values = [.i32 (UInt32.ofNat b.address.value)]) := by
  obtain ⟨before, after, eq, _, miss, size⟩ := takeExact_split take
  have member : b ∈ blocks := by simp [eq]
  have dead := lists.dead b member
  have limit := dead.limit
  have small := lists.fits
  have least : 32 ≤ b.bytes := dead.complete
  have missing : ∀ z ∈ inSlot before (slot bytes), z.bytes ≠ bytes := fun z at_ => miss z (List.mem_filter.mp at_).1
  have split : inSlot blocks (slot bytes) = inSlot before (slot bytes) ++ b :: inSlot after (slot bytes) := by
    simp [eq, inSlot, size]
  obtain ⟨_, sub, lists'⟩ := lists.unlink take split missing size
  refine ⟨_, _, ?_, lists', allocate_returns adapted notImport found ?_⟩
  · rcases List.eq_nil_or_concat' (inSlot before (slot bytes)) with nil | ⟨ds, y, eq⟩
    · exact .inl (by rw [nil]; rfl)
    · exact .inr ⟨y, sub y (by simp [eq]), by simp [eq, pointerTo]⟩
  · refine wp_allocate sourceModule here lists (by omega) (size ▸ dead.bytesAligned) (by omega)
      (fun done x todo split' miss' size' => ?_)
      fun none_ => absurd size (none_ b member)
    obtain ⟨rfl, rfl, _⟩ := first_unique (split'.symm.trans split) miss' missing size' size
    rfl

/-- Without a released block of the size, the allocator takes the block at the frontier. The lists do not change. -/
theorem alloc_bump
    (adapted : FirTalos.function sourceModule (Fir.Wasm.Emit.ResidentAllocator.allocateFunction frontierIndex) = .ok target)
    (notImport : m.imports[functionIndex]? = none) (found : m.funcs[functionIndex - m.imports.length]? = some target)
    (memory32 : m.memIs64 = false) (here : AtFrontier st frontierIndex frontier) (lists : FreeLists st.mem frontier blocks)
    (take : blocks.takeExact bytes = none) (least : headerBytes ≤ bytes) (aligned : bytes % 8 = 0)
    (fits : frontier + bytes < UInt32.size) (room : pagesFor (frontier + bytes) ≤ st.memoryCap m 0) :
    AtFrontier (bumped st frontierIndex (frontier + bytes)) frontierIndex (frontier + bytes) ∧
      FreeLists (bumped st frontierIndex (frontier + bytes)).mem (frontier + bytes) blocks ∧
      Wasm.TerminatesWith env m functionIndex st [.i32 (UInt32.ofNat bytes)]
        (fun st' values => st' = bumped st frontierIndex (frontier + bytes) ∧ values = [.i32 (UInt32.ofNat frontier)]) := by
  refine ⟨here.bumped aligned fits, free_lists_frame lists (Nat.le_add_right ..) fits fun _ _ => rfl,
    allocate_returns adapted notImport found ?_⟩
  refine wp_allocate sourceModule here lists least aligned (by omega) (fun done x todo split _ size => ?_)
    fun _ e s p n => wp_bump memory32 here fits room rfl
  have : x ∈ inSlot blocks (slot bytes) := by simp [split]
  exact absurd size (takeExact_none take x (List.mem_filter.mp this).1)

/-- Without a released block and without enough memory, the allocator traps. The memory does not change. -/
theorem alloc_oom
    (adapted : FirTalos.function sourceModule (Fir.Wasm.Emit.ResidentAllocator.allocateFunction frontierIndex) = .ok target)
    (notImport : m.imports[functionIndex]? = none) (found : m.funcs[functionIndex - m.imports.length]? = some target)
    (memory32 : m.memIs64 = false) (here : AtFrontier st frontierIndex frontier) (lists : FreeLists st.mem frontier blocks)
    (take : blocks.takeExact bytes = none) (least : headerBytes ≤ bytes) (aligned : bytes % 8 = 0) (fits : bytes < UInt32.size)
    (full : UInt32.size ≤ frontier + bytes ∨
      st.mem.pages < pagesFor (frontier + bytes) ∧ st.memoryCap m 0 < pagesFor (frontier + bytes)) :
    ∃ fuel, ∀ more ≥ fuel, Wasm.run more m functionIndex st [.i32 (UInt32.ofNat bytes)] env =
      .Trap (setFrontierStore st frontierIndex Fir.Wasm.Emit.ResidentAllocator.oomFrontierMark) "unreachable" := by
  obtain rfl := adaptedAllocateFunction_eq adapted
  have body : Wasm.wp m (allocateProgram sourceModule frontierIndex)
      (fun c => c = .Trap (setFrontierStore st frontierIndex Fir.Wasm.Emit.ResidentAllocator.oomFrontierMark) "unreachable")
      st (allocateEntry (UInt32.ofNat bytes)) env := by
    refine wp_allocate sourceModule here lists least aligned fits (fun done x todo split _ size => ?_)
      fun _ e s p n => wp_oom memory32 here lists.fits fits full rfl
    have : x ∈ inSlot blocks (slot bytes) := by simp [split]
    exact absurd size (takeExact_none take x (List.mem_filter.mp this).1)
  replace body := FirTalos.Correctness.Wasm.wp_append_of_no_fallthrough (suffix := FirTalos.functionTerminal sourceModule
    (Fir.Wasm.Emit.ResidentAllocator.allocateFunction frontierIndex)) (by simp) body
  exact traps_of_wp notImport found body

end Allocator

/-- The code of the recycler. Local 0 is the address of the block. -/
def recycleProgram (frontierIndex : Nat) : Wasm.Program :=
  [.globalGet frontierIndex, .localSet 1, .localGet 0, .localSet 5] ++ validateProgram 5 2 3 1 ++
    [.localGet 3, .const 3, .shrU, .const 1, .sub, .const 255, .and, .const 4, .mul, .localSet 4,
      .localGet 4, .load32 0, .localSet 6, .localGet 0, .localGet 6, .store32 28, .localGet 4, .localGet 0, .store32 0, .ret]

def recycleTarget (frontierIndex : Nat) (suffix : Wasm.Program) : Wasm.Function where
  params := [.i32]
  locals := [.i32, .i32, .i32, .i32, .i32, .i32]
  results := []
  body := recycleProgram frontierIndex ++ suffix

/-- The locals of the recycler. -/
def recycleFrame (address current end_ size entry candidate next : UInt32) : Wasm.Locals :=
  ⟨[.i32 address], [.i32 current, .i32 end_, .i32 size, .i32 entry, .i32 candidate, .i32 next], []⟩

section Recycler
open Fir.Wasm.Emit.ResidentAllocator (recycleFunction)
open FirTalos.Concrete.ResidentReleasedBlockReuse (addressId)
variable {sourceModule : Fir.Wasm.Module} {target : Wasm.Function} {functionIndex : Nat}

/-- Finds a local of the emitted recycler by computing with its concrete names. -/
local macro "find_recycler_local" : tactic => `(tactic|
  simp [FirTalos.findFVar?, recycleFunction, addressId, currentId, allocationEndId, allocationBytesId,
    bucketAddressId, candidateId, nextId, Fir.Wasm.Emit.ResidentAllocator.address, Fir.Wasm.Emit.ResidentAllocator.current,
    Fir.Wasm.Emit.ResidentAllocator.allocationEnd, Fir.Wasm.Emit.ResidentAllocator.allocationBytesLocal,
    Fir.Wasm.Emit.ResidentAllocator.bucketAddress, Fir.Wasm.Emit.ResidentAllocator.candidate,
    Fir.Wasm.Emit.ResidentAllocator.next])

set_option maxRecDepth 2048 in
theorem instructions_recycle : FirTalos.instructions sourceModule (recycleFunction frontierIndex) []
    (recycleFunction frontierIndex).body = .ok (recycleProgram frontierIndex) := by
  have zero : FirTalos.findFVar? ((recycleFunction frontierIndex).params.toList ++ (recycleFunction frontierIndex).locals.toList)
    addressId = some 0 := by find_recycler_local
  have one : FirTalos.findFVar? ((recycleFunction frontierIndex).params.toList ++ (recycleFunction frontierIndex).locals.toList)
    currentId = some 1 := by find_recycler_local
  have two : FirTalos.findFVar? ((recycleFunction frontierIndex).params.toList ++ (recycleFunction frontierIndex).locals.toList)
    allocationEndId = some 2 := by find_recycler_local
  have three : FirTalos.findFVar? ((recycleFunction frontierIndex).params.toList ++ (recycleFunction frontierIndex).locals.toList)
    allocationBytesId = some 3 := by find_recycler_local
  have four : FirTalos.findFVar? ((recycleFunction frontierIndex).params.toList ++ (recycleFunction frontierIndex).locals.toList)
    bucketAddressId = some 4 := by find_recycler_local
  have five : FirTalos.findFVar? ((recycleFunction frontierIndex).params.toList ++ (recycleFunction frontierIndex).locals.toList)
    candidateId = some 5 := by find_recycler_local
  have six : FirTalos.findFVar? ((recycleFunction frontierIndex).params.toList ++ (recycleFunction frontierIndex).locals.toList)
    nextId = some 6 := by find_recycler_local
  have checks : FirTalos.instructions sourceModule (recycleFunction frontierIndex) [] validateCandidateSource =
      .ok (validateProgram 5 2 3 1) := instructions_validate five two three one
  rw [FirTalos.Concrete.ResidentReleasedBlockReuse.recycleFunction_shape,
    FirTalos.Concrete.ResidentReleasedBlockReuse.recyclerSource]
  simp only [List.append_assoc]
  rw [FirTalos.Correctness.instructions_append, FirTalos.Correctness.instructions_append, checks]
  simp [FirTalos.instructions, FirTalos.instruction, Fir.Wasm.Emit.ResidentAllocator.bucketAddressBody, zero, one, three, four,
    five, six, Bind.bind, Except.bind, pure, Except.pure]
  rfl

theorem adaptedRecycle_eq (adapted : FirTalos.function sourceModule (recycleFunction frontierIndex) = .ok target) :
    target = recycleTarget frontierIndex (FirTalos.functionTerminal sourceModule (recycleFunction frontierIndex)) := by
  unfold FirTalos.function at adapted
  rw [instructions_recycle] at adapted
  simp only [Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at adapted
  simpa [recycleTarget, recycleFunction, FirTalos.abiKind, Fir.Wasm.AbiKind.valueType, FirTalos.valueType] using adapted.symm

/-- The memory after the recycler. Each complete block has room for the link. -/
def recycled (mem : Wasm.Mem) (b : ReleasedBlock) : Wasm.Mem := if leastReusable ≤ b.bytes then pushed mem b else mem

theorem recycled_pages (mem : Wasm.Mem) (b : ReleasedBlock) : (recycled mem b).pages = mem.pages := by
  unfold recycled
  split <;> rfl

theorem wp_recycle {b : ReleasedBlock} (here : AtFrontier st frontierIndex frontier) (fits : frontier < UInt32.size)
    (dead : DeadBlock st.mem frontier b) (done : Q (.Return { st with mem := recycled st.mem b } [])) :
    Wasm.wp m (recycleProgram frontierIndex) Q st (recycleFrame (word b) 0 0 0 0 0 0) env := by
  have size : UInt32.size = 4294967296 := rfl
  have base : 1024 ≤ b.address.value := dead.base
  have least : 32 ≤ b.bytes := dead.complete
  have limit := dead.limit
  have inside := here.inside
  have table : 1024 ≤ st.mem.pages * wasmPageBytes := Nat.le_trans here.base inside
  have entry := entry_toNat (slot_lt b.bytes)
  have lt := slot_lt b.bytes
  have wordNat : (word b).toNat = b.address.value := UInt32.toNat_ofNat_of_lt' (by omega)
  have bytesNat : (UInt32.ofNat b.bytes).toNat = b.bytes := UInt32.toNat_ofNat_of_lt' (by omega)
  have link : word b + 28 = linkAt b := (UInt32.ofNat_add ..).symm
  simp only [recycleProgram, List.cons_append, List.nil_append]
  rw [Wasm.wp_globalGet_cons, here.global]
  refine wp_set (L' := recycleFrame (word b) (UInt32.ofNat frontier) 0 0 0 0 0) (fun _ => rfl) rfl ?_
  rw [Wasm.wp_localGet_cons]
  refine wp_set (L' := recycleFrame (word b) (UInt32.ofNat frontier) 0 0 0 (word b) 0) (fun _ => rfl) rfl ?_
  refine wp_validate (frame := fun e s => recycleFrame _ _ e s _ _ _) dead fits inside (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) ?_
  rw [recycled, ite_eq_left (show leastReusable ≤ b.bytes from least)] at done
  refine wp_entry (L' := recycleFrame (word b) (UInt32.ofNat frontier) _ _ (entryAt (slot b.bytes)) (word b) 0) (by omega) (by omega)
    rfl (fun _ => rfl) rfl ?_
  refine wp_load (n := 4 * slot b.bytes) (x := entryAt (slot b.bytes)) rfl (by rw [entry]; rfl) (by omega) rfl ?_
  refine wp_set (L' := recycleFrame (word b) (UInt32.ofNat frontier) _ _ (entryAt (slot b.bytes)) (word b)
    (st.mem.read32 (entryAt (slot b.bytes)))) (fun _ => rfl) rfl ?_
  let last := recycleFrame (word b) (UInt32.ofNat frontier) (word b + UInt32.ofNat b.bytes) (UInt32.ofNat b.bytes)
    (entryAt (slot b.bytes)) (word b) (st.mem.read32 (entryAt (slot b.bytes)))
  refine ResidentMemoryRel.wp_store32_localGet_of_inBounds (locals := last) (address := word b) (tail := []) rfl rfl ?_ ?_
  · rw [wordNat]
    change _ + 28 + 4 ≤ _
    omega
  refine ResidentMemoryRel.wp_store32_localGet_of_inBounds (locals := last) (address := entryAt (slot b.bytes)) (tail := [])
    rfl rfl ?_ ?_
  · rw [entry, ResidentMemoryRel.write32Store_pages]
    change _ + 0 + 4 ≤ _
    omega
  simpa [ResidentMemoryRel.write32Store, link, pushed] using done

/-- The recycler puts a released block in front of the list, like `ReleasedBlockIndex.free`. By `pushed_bytes` it changes only
the link word of the block and one table entry. -/
theorem recycle_push (adapted : FirTalos.function sourceModule (recycleFunction frontierIndex) = .ok target)
    (notImport : m.imports[functionIndex]? = none) (found : m.funcs[functionIndex - m.imports.length]? = some target)
    (here : AtFrontier st frontierIndex frontier) (lists : FreeLists st.mem frontier blocks) {address : Word32} {hdr : Header}
    (dead : DeadBlock st.mem frontier ⟨address, hdr.allocationBytes.toNat⟩)
    (apart : ∀ x ∈ blocks, SpecHeap.Apart ⟨address, hdr.allocationBytes.toNat⟩ x) :
    FreeLists (recycled st.mem ⟨address, hdr.allocationBytes.toNat⟩) frontier (blocks.free address hdr) ∧
      Wasm.TerminatesWith env m functionIndex st [.i32 (UInt32.ofNat address.value)]
        (fun st' values => st' = { st with mem := recycled st.mem ⟨address, hdr.allocationBytes.toNat⟩ } ∧ values = []) := by
  constructor
  · unfold recycled ReleasedBlockIndex.free
    split
    · next least => exact lists.push dead least apart
    · exact lists
  · obtain rfl := adaptedRecycle_eq adapted
    refine FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found ?_
    refine Wasm.wp.conseq ?_ (FirTalos.Correctness.Wasm.wp_append_of_no_fallthrough
      (Q := fun c => c = .Return { st with mem := recycled st.mem ⟨address, hdr.allocationBytes.toNat⟩ } []) (by simp)
      (wp_recycle here lists.fits dead rfl))
    rintro _ rfl
    exact ⟨rfl, rfl⟩

end Recycler

end FirTalos.Resident.Reuse
