import FirTalos.Resident.FreeLists

/-!
# The search in the free lists

The allocator checks each block of a list before it reads the size and the
link. The checks pass on every block of the model. The search stops at the
first block of the right size and takes it out of the list.
-/

set_option autoImplicit false
namespace FirTalos.Resident.Reuse

open Fir.Wasm.Concrete
open FirTalos.Concrete FirTalos.Concrete.ResidentAllocator

/-- The checks on a candidate. The arguments are the indices of the locals. -/
def validateProgram (candidate end_ size current : Nat) : Wasm.Program :=
  let trap : Wasm.Instruction := .iff 0 0 [.unreachable] []
  [.localGet candidate, .const 1024, .ltU, trap, .localGet candidate, .const 7, .and, trap,
    .localGet candidate, .const 32, .add, .localSet end_,
    .localGet end_, .localGet candidate, .ltU, trap, .localGet current, .localGet end_, .ltU, trap,
    .localGet candidate, .load32 0, .const ObjectKind.freed.code, .ne, trap,
    .localGet candidate, .load32 4, trap, .localGet candidate, .load32 8, trap, .localGet candidate, .load32 16, trap,
    .localGet candidate, .load32 20, trap, .localGet candidate, .load32 24, trap, .localGet candidate, .load32 28, trap,
    .localGet candidate, .load32 12, .localSet size,
    .localGet size, .const 32, .ltU, trap, .localGet size, .const 7, .and, trap,
    .localGet candidate, .localGet size, .add, .localSet end_,
    .localGet end_, .localGet candidate, .ltU, trap, .localGet current, .localGet end_, .ltU, trap]

/-- What the search does with a candidate. -/
def candidateProgram : Wasm.Program :=
  validateProgram 8 2 6 1 ++ [.localGet 8, .load32 32, .localSet 10, .localGet 6, .localGet 0, .eq,
    .iff 0 0
      [.localGet 9, .eqz, .iff 0 0 [.localGet 7, .localGet 10, .store32 0] [.localGet 9, .localGet 10, .store32 32],
        .localGet 8, .ret]
      [.localGet 8, .localSet 9, .localGet 10, .localSet 8, .br 2]]

set_option maxRecDepth 2048 in
theorem instructions_validate {sourceModule : Fir.Wasm.Module} {source : Fir.Wasm.Function} {labels : List (Option Lean.FVarId)}
    {candidate end_ size current : Nat}
    (one : FirTalos.findFVar? (source.params.toList ++ source.locals.toList) candidateId = some candidate)
    (two : FirTalos.findFVar? (source.params.toList ++ source.locals.toList) allocationEndId = some end_)
    (three : FirTalos.findFVar? (source.params.toList ++ source.locals.toList) allocationBytesId = some size)
    (four : FirTalos.findFVar? (source.params.toList ++ source.locals.toList) currentId = some current) :
    FirTalos.instructions sourceModule source labels validateCandidateSource =
      .ok (validateProgram candidate end_ size current) := by
  simp [validateCandidateSource, trapWhenTrueSource, requireAlignedSource, FirTalos.instructions, FirTalos.instruction,
    one, two, three, four, Bind.bind, Except.bind, pure, Except.pure]
  rfl

set_option maxRecDepth 2048 in
theorem reuseCandidateProgram_eq (sourceModule : Fir.Wasm.Module) (frontierIndex : Nat) :
    reuseCandidateProgram sourceModule frontierIndex = candidateProgram := by
  have checks : FirTalos.instructions sourceModule (Fir.Wasm.Emit.ResidentAllocator.allocateFunction frontierIndex)
      [none, some freeListSearchLoopId] validateCandidateSource = .ok (validateProgram 8 2 6 1) :=
    instructions_validate rfl rfl rfl rfl
  have zero : FirTalos.findFVar? ((Fir.Wasm.Emit.ResidentAllocator.allocateFunction frontierIndex).params.toList ++
    (Fir.Wasm.Emit.ResidentAllocator.allocateFunction frontierIndex).locals.toList) requestedBytesId = some 0 := rfl
  have six : FirTalos.findFVar? ((Fir.Wasm.Emit.ResidentAllocator.allocateFunction frontierIndex).params.toList ++
    (Fir.Wasm.Emit.ResidentAllocator.allocateFunction frontierIndex).locals.toList) allocationBytesId = some 6 := rfl
  have seven : FirTalos.findFVar? ((Fir.Wasm.Emit.ResidentAllocator.allocateFunction frontierIndex).params.toList ++
    (Fir.Wasm.Emit.ResidentAllocator.allocateFunction frontierIndex).locals.toList) bucketAddressId = some 7 := rfl
  have eight : FirTalos.findFVar? ((Fir.Wasm.Emit.ResidentAllocator.allocateFunction frontierIndex).params.toList ++
    (Fir.Wasm.Emit.ResidentAllocator.allocateFunction frontierIndex).locals.toList) candidateId = some 8 := rfl
  have nine : FirTalos.findFVar? ((Fir.Wasm.Emit.ResidentAllocator.allocateFunction frontierIndex).params.toList ++
    (Fir.Wasm.Emit.ResidentAllocator.allocateFunction frontierIndex).locals.toList) previousId = some 9 := rfl
  have ten : FirTalos.findFVar? ((Fir.Wasm.Emit.ResidentAllocator.allocateFunction frontierIndex).params.toList ++
    (Fir.Wasm.Emit.ResidentAllocator.allocateFunction frontierIndex).locals.toList) nextId = some 10 := rfl
  unfold reuseCandidateProgram reuseCandidateSource
  rw [FirTalos.Correctness.instructions_append, checks]
  simp [FirTalos.instructions, FirTalos.instruction, zero, six, seven, eight, nine, ten, Bind.bind, Except.bind, pure,
    Except.pure]
  rfl

section Rules
variable {host : Type} {m : Wasm.Module} {env : Wasm.HostEnv host} {Q : Wasm.Assertion host} {st : Wasm.Store host}
  {L L' : Wasm.Locals} {vs : List Wasm.Value} {rest thn : Wasm.Program} {x y : UInt32} {i j : Nat}

theorem wp_pass (next : Wasm.wp m rest Q st { L with values := vs } env) :
    Wasm.wp m (.iff 0 0 thn [] :: rest) Q st { L with values := .i32 0 :: vs } env :=
  Wasm.wp_iff_cons rfl (by simpa using next)

/-- A check that compares two locals. -/
theorem wp_not_less (one : L.get i = some (.i32 x)) (two : L.get j = some (.i32 y)) (no : ¬ x < y)
    (next : Wasm.wp m rest Q st L env) :
    Wasm.wp m (.localGet i :: .localGet j :: .ltU :: .iff 0 0 thn [] :: rest) Q st L env := by
  have two' : ({ L with values := .i32 x :: L.values } : Wasm.Locals).get j = some (.i32 y) := two
  simp only [Wasm.wp_localGet_cons, one, two', Wasm.wp_ltU_cons, no, ite_false]
  exact wp_pass next

theorem wp_not_below {c : UInt32} (one : L.get i = some (.i32 x)) (no : ¬ x < c) (next : Wasm.wp m rest Q st L env) :
    Wasm.wp m (.localGet i :: .const c :: .ltU :: .iff 0 0 thn [] :: rest) Q st L env := by
  simp only [Wasm.wp_localGet_cons, one, Wasm.wp_const_cons, Wasm.wp_ltU_cons, no, ite_false]
  exact wp_pass next

theorem wp_aligned (one : L.get i = some (.i32 x)) (zero : x &&& 7 = 0) (next : Wasm.wp m rest Q st L env) :
    Wasm.wp m (.localGet i :: .const 7 :: .and :: .iff 0 0 thn [] :: rest) Q st L env := by
  simp only [Wasm.wp_localGet_cons, one, Wasm.wp_const_cons, Wasm.wp_and_cons, UInt32.and_comm 7 x, zero]
  exact wp_pass next

theorem wp_load {off : UInt32} {n : Nat} (one : L.get i = some (.i32 x)) (place : x.toNat + off.toNat = n)
    (inside : n + 4 ≤ st.mem.pages * wasmPageBytes) (read : st.mem.read32 (UInt32.ofNat n) = y)
    (next : Wasm.wp m rest Q st { L with values := .i32 y :: L.values } env) :
    Wasm.wp m (.localGet i :: .load32 off :: rest) Q st L env := by
  have sum : x + off = UInt32.ofNat n := by rw [← place, UInt32.ofNat_add, UInt32.ofNat_toNat, UInt32.ofNat_toNat]
  simp only [Wasm.wp_localGet_cons, one, Wasm.wp_load32_cons]
  rw [ite_eq_right (by unfold wasmPageBytes at inside; omega), sum, read]
  exact next

theorem wp_sum (one : L.get i = some (.i32 x)) (two : L.get j = some (.i32 y)) {k : Nat}
    (set : ∀ vs, ({ L with values := vs } : Wasm.Locals).set? k (.i32 (x + y)) = some { L' with values := vs })
    (values : L.values = L'.values) (next : Wasm.wp m rest Q st L' env) :
    Wasm.wp m (.localGet i :: .localGet j :: .add :: .localSet k :: rest) Q st L env := by
  have two' : ({ L with values := .i32 x :: L.values } : Wasm.Locals).get j = some (.i32 y) := two
  simp only [Wasm.wp_localGet_cons, one, two', Wasm.wp_add_cons, Wasm.wp_localSet_cons, UInt32.add_comm y x, set]
  rw [values]
  exact next

theorem wp_sum_const {c : UInt32} (one : L.get i = some (.i32 x)) {k : Nat}
    (set : ∀ vs, ({ L with values := vs } : Wasm.Locals).set? k (.i32 (x + c)) = some { L' with values := vs })
    (values : L.values = L'.values) (next : Wasm.wp m rest Q st L' env) :
    Wasm.wp m (.localGet i :: .const c :: .add :: .localSet k :: rest) Q st L env := by
  simp only [Wasm.wp_localGet_cons, one, Wasm.wp_const_cons, Wasm.wp_add_cons, Wasm.wp_localSet_cons,
    UInt32.add_comm c x, set, values]
  exact next

theorem wp_set (set : ∀ vs, ({ L with values := vs } : Wasm.Locals).set? i (.i32 x) = some { L' with values := vs })
    (values : L.values = L'.values) (next : Wasm.wp m rest Q st L' env) :
    Wasm.wp m (.localSet i :: rest) Q st { L with values := .i32 x :: L.values } env := by
  simp only [Wasm.wp_localSet_cons, set, values]
  exact next

/-- The checks pass on a released block, and leave its size and its end in the locals. -/
theorem wp_validate {frontier candidate end_ size current : Nat} {b : ReleasedBlock}
    {frame : UInt32 → UInt32 → Wasm.Locals} {e s : UInt32}
    (dead : DeadBlock st.mem frontier b) (fits : frontier < UInt32.size) (inside : frontier ≤ st.mem.pages * wasmPageBytes)
    (getC : ∀ e s, (frame e s).get candidate = some (.i32 (word b)))
    (getF : ∀ e s, (frame e s).get current = some (.i32 (UInt32.ofNat frontier)))
    (getE : ∀ e s, (frame e s).get end_ = some (.i32 e)) (getS : ∀ e s, (frame e s).get size = some (.i32 s))
    (setE : ∀ e s v vs, ({ frame e s with values := vs } : Wasm.Locals).set? end_ (.i32 v) = some { frame v s with values := vs })
    (setS : ∀ e s v vs, ({ frame e s with values := vs } : Wasm.Locals).set? size (.i32 v) = some { frame e v with values := vs })
    (values : ∀ e s e' s', (frame e s).values = (frame e' s').values)
    (next : Wasm.wp m rest Q st (frame (word b + UInt32.ofNat b.bytes) (UInt32.ofNat b.bytes)) env) :
    Wasm.wp m (validateProgram candidate end_ size current ++ rest) Q st (frame e s) env := by
  have base : 1024 ≤ b.address.value := dead.base
  have least : 32 ≤ b.bytes := dead.complete
  have limit := dead.limit
  have sizeMax : UInt32.size = 4294967296 := rfl
  have wordNat : (word b).toNat = b.address.value := UInt32.toNat_ofNat_of_lt' (by omega)
  have bytesNat : (UInt32.ofNat b.bytes).toNat = b.bytes := UInt32.toNat_ofNat_of_lt' (by omega)
  have frontierNat : (UInt32.ofNat frontier).toNat = frontier := UInt32.toNat_ofNat_of_lt' (by omega)
  have headNat : (word b + 32).toNat = b.address.value + 32 := by
    rw [UInt32.toNat_add, wordNat]
    change (_ + 32) % 4294967296 = _
    omega
  have endNat : (word b + UInt32.ofNat b.bytes).toNat = b.address.value + b.bytes := by
    rw [UInt32.toNat_add, wordNat, bytesNat]
    omega
  simp only [validateProgram, List.cons_append, List.nil_append]
  refine wp_not_below (getC ..) (by rw [UInt32.lt_iff_toNat_lt, wordNat]; simp; omega) ?_
  refine wp_aligned (getC ..) (alignedWord_of_mod8 (by omega) dead.aligned) ?_
  refine wp_sum_const (getC ..) (setE _ _ _) (values ..) ?_
  refine wp_not_less (getE ..) (getC ..) (by rw [UInt32.lt_iff_toNat_lt, wordNat, headNat]; omega) ?_
  refine wp_not_less (getF ..) (getE ..) (by rw [UInt32.lt_iff_toNat_lt, frontierNat, headNat]; omega) ?_
  refine wp_load (n := b.address.value + 4 * 0) (getC ..) (by rw [wordNat]; rfl) (by omega) (dead.header 0 _ rfl) ?_
  simp only [Wasm.wp_const_cons, Wasm.wp_ne_cons, ne_eq, not_true_eq_false, ite_false]
  refine wp_pass ?_
  refine wp_load (n := b.address.value + 4 * 1) (getC ..) (by rw [wordNat]; rfl) (by omega) (dead.header 1 _ rfl) (wp_pass ?_)
  refine wp_load (n := b.address.value + 4 * 2) (getC ..) (by rw [wordNat]; rfl) (by omega) (dead.header 2 _ rfl) (wp_pass ?_)
  refine wp_load (n := b.address.value + 4 * 4) (getC ..) (by rw [wordNat]; rfl) (by omega) (dead.header 4 _ rfl) (wp_pass ?_)
  refine wp_load (n := b.address.value + 4 * 5) (getC ..) (by rw [wordNat]; rfl) (by omega) (dead.header 5 _ rfl) (wp_pass ?_)
  refine wp_load (n := b.address.value + 4 * 6) (getC ..) (by rw [wordNat]; rfl) (by omega) (dead.header 6 _ rfl) (wp_pass ?_)
  refine wp_load (n := b.address.value + 4 * 7) (getC ..) (by rw [wordNat]; rfl) (by omega) (dead.header 7 _ rfl) (wp_pass ?_)
  refine wp_load (n := b.address.value + 4 * 3) (getC ..) (by rw [wordNat]; rfl) (by omega) (dead.header 3 _ rfl) ?_
  refine wp_set (setS _ _ _) (values ..) ?_
  refine wp_not_below (getS ..) (by rw [UInt32.lt_iff_toNat_lt, bytesNat]; simp; omega) ?_
  refine wp_aligned (getS ..) (alignedWord_of_mod8 (by omega) dead.bytesAligned) ?_
  refine wp_sum (getC ..) (getS ..) (setE _ _ _) (values ..) ?_
  refine wp_not_less (getE ..) (getC ..) (by rw [UInt32.lt_iff_toNat_lt, wordNat, endNat]; omega) ?_
  exact wp_not_less (getF ..) (getE ..) (by rw [UInt32.lt_iff_toNat_lt, frontierNat, endNat]; omega) next

end Rules

/-- The locals of the allocator. -/
def searchFrame (bytes current end_ size entry candidate previous next : UInt32) : Wasm.Locals :=
  ⟨[.i32 bytes], [.i32 current, .i32 end_, .i32 0, .i32 0, .i32 0, .i32 size, .i32 entry, .i32 candidate, .i32 previous,
    .i32 next], []⟩

/-- The block before the candidate, or 0. -/
def previousOf (done : ReleasedBlockIndex) : UInt32 :=
  match done.getLast? with
  | none => 0
  | some y => word y

/-- The number of blocks in the list from `head` on. -/
def steps (mem : Wasm.Mem) : Nat → UInt32 → Nat
  | 0, _ => 0
  | fuel + 1, head => if head = 0 then 0 else steps mem fuel (mem.read32 (head + 32)) + 1

theorem steps_chain {mem : Wasm.Mem} {todo : ReleasedBlockIndex} {head : UInt32} {fuel : Nat} (chain : Chain mem head todo)
    (nonzero : ∀ b ∈ todo, word b ≠ 0) (enough : todo.length ≤ fuel) : steps mem fuel head = todo.length := by
  induction todo generalizing head fuel with
  | nil =>
    cases fuel with
    | zero => rfl
    | succ => simp [steps, show head = 0 from chain]
  | cons b todo ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      have link : word b + 32 = linkAt b := (UInt32.ofNat_add ..).symm
      rw [steps, ite_eq_right (by rw [chain.1]; exact nonzero b (List.mem_cons_self ..)), chain.1, link,
        ih chain.2 (fun x mem => nonzero x (List.mem_cons_of_mem _ mem)) (Nat.le_of_succ_le_succ enough)]
      rfl

variable {host : Type} {m : Wasm.Module} {env : Wasm.HostEnv host} {Q : Wasm.Assertion host} {st : Wasm.Store host}
  {rest : Wasm.Program} {frontier : Nat} {blocks : ReleasedBlockIndex} {b : ReleasedBlock}

theorem FreeLists.word_ne (lists : FreeLists st.mem frontier blocks) (at_ : b ∈ blocks) : word b ≠ 0 := by
  obtain ⟨base, _, limit⟩ := lists.bounds at_
  intro zero
  have := congrArg UInt32.toNat zero
  rw [word, UInt32.toNat_ofNat_of_lt' (by omega)] at this
  simp at this
  omega

/-- The branch for a candidate: it is returned if the size is right, and skipped otherwise. -/
theorem wp_candidate {bytes : Nat} {done : ReleasedBlockIndex} {e s n : UInt32} (lists : FreeLists st.mem frontier blocks)
    (inside : frontier ≤ st.mem.pages * wasmPageBytes) (table : heapBase ≤ st.mem.pages * wasmPageBytes)
    (fits : bytes < UInt32.size) (at_ : b ∈ blocks) (before : ∀ y ∈ done, y ∈ blocks)
    (hit : b.bytes = bytes → Q (.Return
      { st with mem := st.mem.write32 (pointerTo (slot bytes) done) (st.mem.read32 (linkAt b)) } [.i32 (word b)]))
    (miss : b.bytes ≠ bytes → ∀ e s n, Q (.Break 1 st
      (searchFrame (UInt32.ofNat bytes) (UInt32.ofNat frontier) e s (entryAt (slot bytes)) (st.mem.read32 (linkAt b)) (word b) n))) :
    Wasm.wp m candidateProgram Q st
      (searchFrame (UInt32.ofNat bytes) (UInt32.ofNat frontier) e s (entryAt (slot bytes)) (word b) (previousOf done) n) env := by
  obtain ⟨base, least, limit⟩ := lists.bounds at_
  have dead := lists.dead b at_
  have limit' := dead.limit
  have sizeMax : UInt32.size = 4294967296 := rfl
  have header : headerBytes = 32 := rfl
  have wordNat {x : ReleasedBlock} (at_ : x ∈ blocks) : (word x).toNat = x.address.value :=
    UInt32.toNat_ofNat_of_lt' (by have := lists.bounds at_; omega)
  have linkSum (x : ReleasedBlock) : word x + 32 = linkAt x := (UInt32.ofNat_add ..).symm
  refine wp_validate (frame := fun e s => searchFrame _ _ e s _ _ _ _) dead lists.fits inside (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) ?_
  refine wp_load (n := b.address.value + headerBytes) rfl (by rw [wordNat at_]; rfl) (by omega) rfl ?_
  refine wp_set (L' := searchFrame _ _ _ _ _ _ _ (st.mem.read32 (linkAt b))) (fun _ => rfl) rfl ?_
  simp only [Wasm.wp_localGet_cons, Wasm.wp_eq_cons,
    show ∀ a b c d e f g h, (searchFrame a b c d e f g h).get 6 = some (.i32 d) from fun _ _ _ _ _ _ _ _ => rfl,
    show ∀ a b c d e f g h vs, ({ searchFrame a b c d e f g h with values := vs } : Wasm.Locals).get 0 = some (.i32 a) from
      fun _ _ _ _ _ _ _ _ _ => rfl]
  refine Wasm.wp_iff_cons rfl ?_
  by_cases same : b.bytes = bytes
  · rw [ite_eq_left (c := UInt32.ofNat b.bytes = _) (by rw [same]), ite_eq_left (by decide)]
    replace hit := hit same
    simp only [searchFrame, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ite_true, ite_false,
      Wasm.wp_eqz_cons]
    refine Wasm.wp_iff_cons rfl ?_
    rcases List.eq_nil_or_concat' done with rfl | ⟨ds, y, rfl⟩
    · have entry := entry_toNat (slot_lt bytes)
      have lt := slot_lt bytes
      have zero : previousOf [] = 0 := rfl
      have place : pointerTo (slot bytes) [] = entryAt (slot bytes) := rfl
      rw [place] at hit
      rw [zero, ite_eq_left (by decide)]
      refine ResidentMemoryRel.wp_store32_localGet_of_inBounds (address := entryAt (slot bytes)) (tail := []) rfl rfl ?_ ?_
      · change _ + 0 + 4 ≤ _
        simp only [heapBase] at table
        omega
      · simpa [ResidentMemoryRel.write32Store] using hit
    · have at' := before y (by simp)
      obtain ⟨base', least', _⟩ := lists.bounds at'
      have limit₂ := (lists.dead y at').limit
      have previous : previousOf (ds ++ [y]) = word y := by simp [previousOf]
      have place : pointerTo (slot bytes) (ds ++ [y]) = linkAt y := by simp [pointerTo]
      rw [place] at hit
      rw [previous, ite_eq_right (c := word y = 0) (lists.word_ne at'), ite_eq_right (by decide)]
      refine ResidentMemoryRel.wp_store32_localGet_of_inBounds (address := word y) (tail := []) rfl rfl ?_ ?_
      · rw [wordNat at']
        change _ + 32 + 4 ≤ _
        omega
      · simpa [ResidentMemoryRel.write32Store, linkSum] using hit
  · have differ : UInt32.ofNat b.bytes ≠ UInt32.ofNat bytes := fun eq => same (by
      have := congrArg UInt32.toNat eq
      rwa [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' fits] at this)
    rw [ite_eq_right (c := UInt32.ofNat b.bytes = _) differ, ite_eq_right (by decide)]
    simpa [searchFrame] using miss same (word b + UInt32.ofNat b.bytes) (UInt32.ofNat b.bytes) (st.mem.read32 (linkAt b))

/-- The search returns the first block of the size, or falls through when there is none. -/
theorem wp_search {bytes : Nat} (lists : FreeLists st.mem frontier blocks) (inside : frontier ≤ st.mem.pages * wasmPageBytes)
    (table : heapBase ≤ st.mem.pages * wasmPageBytes) (fits : bytes < UInt32.size)
    (hit : ∀ done x todo, inSlot blocks (slot bytes) = done ++ x :: todo → (∀ z ∈ done, z.bytes ≠ bytes) → x.bytes = bytes →
      Q (.Return { st with mem := st.mem.write32 (pointerTo (slot bytes) done) (st.mem.read32 (linkAt x)) } [.i32 (word x)]))
    (none_ : (∀ z ∈ inSlot blocks (slot bytes), z.bytes ≠ bytes) → ∀ e s p n, Wasm.wp m rest Q st
      (searchFrame (UInt32.ofNat bytes) (UInt32.ofNat frontier) e s (entryAt (slot bytes)) 0 p n) env) {e s n : UInt32} :
    Wasm.wp m (.loop 0 0 [.localGet 8, .iff 0 0 candidateProgram []] :: rest) Q st
      (searchFrame (UInt32.ofNat bytes) (UInt32.ofNat frontier) e s (entryAt (slot bytes)) (st.mem.read32 (entryAt (slot bytes))) 0 n)
      env := by
  have member : ∀ z ∈ inSlot blocks (slot bytes), z ∈ blocks := fun z at_ => (List.mem_filter.mp at_).1
  refine Wasm.wp_loop_cons
    (fun st' L => st = st' ∧ ∃ done todo c e s n, inSlot blocks (slot bytes) = done ++ todo ∧ (∀ z ∈ done, z.bytes ≠ bytes) ∧
      Chain st.mem c todo ∧
      L = searchFrame (UInt32.ofNat bytes) (UInt32.ofNat frontier) e s (entryAt (slot bytes)) c (previousOf done) n)
    (fun _ (L : Wasm.Locals) => match L.locals[7]? with
      | some (Wasm.Value.i32 c) => steps st.mem blocks.length c | _ => 0) ?_ ?_
  · exact ⟨rfl, [], _, _, _, _, _, rfl, by simp, lists.chain _ (slot_lt bytes), rfl⟩
  · rintro _ _ ⟨rfl, done, todo, c, e, s, n, split, miss, chain, rfl⟩
    have short : (done ++ todo).length ≤ blocks.length := split ▸ List.length_filter_le ..
    rw [List.length_append] at short
    have nonzero : ∀ z ∈ todo, word z ≠ 0 := fun z at_ => lists.word_ne (member z (by rw [split]; simp [at_]))
    simp only [Wasm.wp_localGet_cons, show ∀ a b c d e f g h, (searchFrame a b c d e f g h).get 8 = some (.i32 f) from
      fun _ _ _ _ _ _ _ _ => rfl]
    refine Wasm.wp_iff_cons rfl ?_
    cases todo with
    | nil =>
      obtain rfl : c = 0 := chain
      rw [ite_eq_right (by decide)]
      have := none_ (by simpa [split] using miss) e s (previousOf done) n
      simpa [searchFrame] using this
    | cons x todo =>
      rw [List.length_cons] at short
      have measure : steps st.mem blocks.length c = todo.length + 1 := steps_chain chain nonzero (by simp only [List.length_cons]; omega)
      obtain ⟨rfl, chain⟩ := chain
      rw [ite_eq_left (nonzero x (List.mem_cons_self ..))]
      refine wp_candidate lists inside table fits (member x (by rw [split]; simp))
        (fun y at_ => member y (by rw [split]; simp [at_])) (fun same => ?_) fun ne e' s' n' => ?_
      · exact hit done x todo split miss same
      · refine ⟨⟨rfl, done ++ [x], todo, _, e', s', n', by simp [split], ?_, chain, ?_⟩, ?_⟩
        · simpa [or_imp, forall_and] using ⟨miss, ne⟩
        · simp [searchFrame, previousOf]
        · change steps st.mem blocks.length (st.mem.read32 (linkAt x)) < steps st.mem blocks.length (word x)
          rw [measure, steps_chain chain (fun z at_ => nonzero z (List.mem_cons_of_mem _ at_)) (by omega)]
          exact Nat.lt_succ_self _

end FirTalos.Resident.Reuse
