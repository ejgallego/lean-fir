module

public import FirTalos.Binary.HeldBlocks
public import FirTalos.ResidentIncrement
import all Fir.Wasm.Emit.ResidentRelease

/-!
# `delete` in the linked module

The emitted function checks its argument, releases the header, and calls the
recycler. On every call that the guard of the hosted model accepts, it has the
same effect as the hosted `delete`: the object is dead and its block is in the
free lists. `delete` of an erased reference changes nothing.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking
open Fir.LeanIR Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Lean Wasm FirTalos.HostedSteps FirTalos.Concrete FirTalos.Correctness FirTalos.ExecSteps Fir.Compiler.Primitives FirTalos.Resident.Reuse
open FirTalos.Concrete.ResidentRelease Fir.Wasm.Emit.ResidentRelease
open Fir.Wasm.Emit.ResidentAllocator (recycleName recycleFunction)
open private deleteAlignedBody deleteLiveBody deleteReleasedBody from Fir.Wasm.Emit.ResidentRelease
open Fir.Wasm.Emit.ResidentRelease (deleteWrapper objectParam addressLocal)

/-- The emitted code for a dead object: release the header, then recycle the block. -/
def finishProgram (release recycle : Nat) : Program :=
  [.localGet 1, .call release, .localGet 1, .call recycle, .ret]

def deleteProgram (release recycle : Nat) : Program :=
  [.localGet 0, .const 0, .eq, .iff 0 0 [.ret]
    [.localGet 0, .const 1, .and, .iff 0 0 [.unreachable]
      [.localGet 0, .const 7, .and, .const 0, .eq, .iff 0 0
        [.localGet 0, .const 0, .add, .localSet 1, .localGet 1, .load32 (UInt32.ofNat (4 * 1)), .const liveFlag, .and, .const liveFlag, .eq,
          .iff 0 0
            [.localGet 1, .load32 (UInt32.ofNat (4 * 0)), .const ObjectKind.natural.code, .eq, .iff 0 0
              [.localGet 1, .load32 (UInt32.ofNat (4 * 1)), .const persistentFlag, .and, .const persistentFlag, .eq, .iff 0 0
                [.localGet 1, .load32 (UInt32.ofNat (4 * 4)), .const promotedTagMarker, .eq, .iff 0 0 [.unreachable] (finishProgram release recycle)]
                (finishProgram release recycle)]
              (finishProgram release recycle)]
            [.unreachable]]
        [.unreachable]]]]

theorem deleteWrapper_adapted {sm : Fir.Wasm.Module} {ordinal release recycle : Nat}
    (one : FirTalos.callIndex? sm (.declaration releaseHeaderName) = some release)
    (two : FirTalos.callIndex? sm (.declaration recycleName) = some recycle) :
    FirTalos.instructions sm (deleteWrapper ordinal true) [] (deleteWrapper ordinal true).body = .ok (deleteProgram release recycle) := by
  have o : FirTalos.findFVar? [(objectParam, Fir.Wasm.AbiKind.object), (addressLocal, .uint32)] objectParam = some 0 := by simp [FirTalos.findFVar?]
  have a : FirTalos.findFVar? [(objectParam, Fir.Wasm.AbiKind.object), (addressLocal, .uint32)] addressLocal = some 1 := by simp [FirTalos.findFVar?, objectParam, addressLocal]
  simp [deleteWrapper, deleteAlignedBody, deleteLiveBody, deleteReleasedBody, finishReleaseBody, equalsConst, Fir.Wasm.Emit.ResidentRelease.u32,
    FirTalos.instructions, FirTalos.instruction, o, a, one, two, Bind.bind, Except.bind, pure, Except.pure, deleteProgram, finishProgram]
  decide

variable {start g : Nat} {tables : ClosureTables} {h : Spec.Heap .bits32} {am : AddrMap}

/-- `delete` of an erased reference. -/
theorem wp_delete_zero {n : Wasm.Module} {b : Store Unit} {release recycle : Nat} {Q : Assertion Unit} (done : Q (.Return b [])) :
    wp n (deleteProgram release recycle) Q b ⟨[.i32 0], [.i32 0], []⟩ {} := by
  simp only [deleteProgram, Wasm.wp_localGet_cons, Locals.get, List.length_singleton, Nat.zero_lt_one, ite_true,
    List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_eq_cons]
  refine ResidentIncrement.wp_choose (locals := ⟨[.i32 0], [.i32 0], []⟩) done fun R done => ?_
  rw [ite_eq_left (by decide), Wasm.wp_ret_cons]
  exact done

/-- `delete` of a live object that is no natural number. -/
theorem wp_delete_live {n : Wasm.Module} {b b₁ b₂ : Store Unit} {release recycle : Nat} {w : UInt32} {hdr : Header} {Q : Assertion Unit}
    (at_ : ResidentArrayReads.HeaderAt b.mem w hdr) (live : hdr.live = true) (kind : hdr.kind ≠ .natural) (nonzero : w ≠ 0)
    (even : 1 &&& w = 0) (aligned : 7 &&& w = 0)
    (one : TerminatesWith {} n release b [.i32 w] fun b' out => b' = b₁ ∧ out = [])
    (two : TerminatesWith {} n recycle b₁ [.i32 w] fun b' out => b' = b₂ ∧ out = []) (done : Q (.Return b₂ [])) :
    wp n (deleteProgram release recycle) Q b ⟨[.i32 w], [.i32 0], []⟩ {} := by
  have first (l : List Value) : (⟨[.i32 w], [.i32 0], l⟩ : Locals).get 0 = some (.i32 w) := rfl
  have second (l : List Value) : (⟨[.i32 w], [.i32 w], l⟩ : Locals).get 1 = some (.i32 w) := rfl
  have set_ (l : List Value) : (⟨[.i32 w], [.i32 0], l⟩ : Locals).set? 1 (.i32 w) = some ⟨[.i32 w], [.i32 w], l⟩ := rfl
  have flags : hdr.flags &&& liveFlag = liveFlag := by
    unfold Header.flags; rw [live]; cases hdr.persistent <;> decide
  simp only [deleteProgram, Wasm.wp_localGet_cons, first, Wasm.wp_const_cons, Wasm.wp_eq_cons]
  refine ResidentIncrement.wp_choose (locals := ⟨[.i32 w], [.i32 0], []⟩) done fun R done => ?_
  rw [ite_eq_right (c := w = 0) nonzero, ite_eq_right (by decide)]
  simp only [Wasm.wp_localGet_cons, first, Wasm.wp_const_cons, Wasm.wp_and_cons]
  rw [even]
  refine ResidentIncrement.wp_choose (locals := ⟨[.i32 w], [.i32 0], []⟩) done fun R done => ?_
  rw [ite_eq_right (by decide)]
  simp only [Wasm.wp_localGet_cons, first, Wasm.wp_const_cons, Wasm.wp_and_cons]
  rw [aligned]
  simp only [Wasm.wp_eq_cons, ite_true]
  refine ResidentIncrement.wp_choose (locals := ⟨[.i32 w], [.i32 0], []⟩) done fun R done => ?_
  rw [ite_eq_left (by decide)]
  rw [Wasm.wp_localGet_cons]
  simp only [first, Wasm.wp_const_cons, Wasm.wp_add_cons, UInt32.zero_add, Wasm.wp_localSet_cons, set_]
  refine ResidentArrayReads.wp_field (x := 1) (i := 1) (locals := ⟨[.i32 w], [.i32 w], []⟩) (vs := []) at_ rfl rfl ?_
  simp only [Wasm.wp_const_cons, Wasm.wp_and_cons]
  rw [UInt32.and_comm, flags]
  simp only [Wasm.wp_eq_cons, ite_true]
  refine ResidentIncrement.wp_choose (locals := ⟨[.i32 w], [.i32 w], []⟩) done fun R done => ?_
  rw [ite_eq_left (by decide)]
  refine ResidentArrayReads.wp_field (x := 1) (i := 0) (locals := ⟨[.i32 w], [.i32 w], []⟩) (vs := []) at_ rfl rfl ?_
  simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons]
  refine ResidentIncrement.wp_choose (locals := ⟨[.i32 w], [.i32 w], []⟩) done fun R done => ?_
  have other : hdr.kind.code ≠ ObjectKind.natural.code := by
    intro same
    apply kind
    cases k : hdr.kind <;> rw [k] at same
    all_goals exact absurd same (by decide)
  rw [ite_eq_right (c := _ = _) other, ite_eq_right (by decide)]
  simp only [finishProgram, Wasm.wp_localGet_cons, second]
  apply Wasm.wp_call_tw one
  rintro _ _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localGet_cons]
  apply Wasm.wp_call_tw two
  rintro _ _ ⟨rfl, rfl⟩
  rw [Wasm.wp_ret_cons]
  exact done

/-- The emitted function that releases a header. -/
theorem releaseHeader_runs {sm : Fir.Wasm.Module} {n : Wasm.Module} {b : Store Unit} {i : Nat} {gf : Function} {w : UInt32}
    (adapted : FirTalos.function sm releaseHeaderFunction = .ok gf) (closed : n.imports = []) (found : n.funcs[i]? = some gf)
    (inside : w.toNat + headerBytes ≤ b.mem.pages * wasmPageBytes) :
    TerminatesWith {} n i b [.i32 w] fun b' out => b' = { b with mem := releaseHeaderMemory b.mem w } ∧ out = [] := by
  obtain rfl := adaptedReleaseHeaderFunction_eq adapted
  refine FirTalos.Correctness.terminatesWith_of_wp_body_at (by rw [closed]; rfl) (by rw [closed]; exact found) ?_
  refine Wasm.wp.conseq ?_ (FirTalos.Correctness.Wasm.wp_append_of_no_fallthrough
    (Q := fun c => c = .Return (releaseHeaderStore b w) []) (by simp) (wp_releaseHeaderProgram inside rfl))
  rintro _ rfl
  exact ⟨rfl, rfl⟩

/-! ## The operation -/

theorem specDel_cases {v : Spec.Value .bits32} {h' : Spec.Heap .bits32} (step : specDel h v = .ok h') :
    v = .erased ∨ ∃ l c o, v = .object (.heap l) ∧ h[l]? = some c ∧ c.live = true ∧ c.object = .ctor o := by
  unfold specDel at step
  split at step
  · exact .inl rfl
  · right
    simp only [bind, Except.bind] at step
    cases v with
    | object o =>
      cases o with
      | heap l =>
        simp only [Spec.Value.loc?, Spec.need] at step
        cases found : Spec.live h l with
        | error e => simp [found] at step
        | ok c =>
          obtain ⟨cell, live⟩ := spec_live_iff.mp found
          simp only [found, pure, Except.pure] at step
          split at step
          · next o is => exact ⟨l, c, o, rfl, cell, live, is⟩
          · cases step
      | _ => simp [Spec.Value.loc?, Spec.need] at step
    | _ => simp_all [Spec.Value.loc?, Spec.need]

theorem deleteIn_zero (r : MemoryState × ReleasedBlockIndex) : deleteIn r Word32.zero = .ok r := by
  have zero : (Word32.zero == Word32.zero) = true := rfl
  simp only [deleteIn, deleteObject_zero, Except.map, zero, ite_true]
  split <;> rfl

/-- The emitted function for `delete`, called with more values on the stack. -/
theorem delete_runs {sm : Fir.Wasm.Module} {n : Wasm.Module} {b b' : Store Unit} {ordinal i release recycle : Nat} {gf : Function}
    {w : UInt32} {tail : List Value} (adapted : FirTalos.function sm (deleteWrapper ordinal true) = .ok gf)
    (one : FirTalos.callIndex? sm (.declaration releaseHeaderName) = some release)
    (two : FirTalos.callIndex? sm (.declaration recycleName) = some recycle) (closed : n.imports = [])
    (found : n.funcs[i]? = some gf)
    (body : ∀ Q : Assertion Unit, Q (.Return b' []) → wp n (deleteProgram release recycle) Q b ⟨[.i32 w], [.i32 0], []⟩ {}) :
    TerminatesWith {} n i b (.i32 w :: tail) fun final out => out = tail ∧ final = b' := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  have code := ResidentPrimitives.adaptedFunction_body_of_exact adapted (deleteWrapper_adapted one two)
  have params : gf.params.length = 1 := by rw [paramsEq]; rfl
  have locals_ : gf.locals.map ValueType.zero = [.i32 0] := by rw [localsEq]; rfl
  have results : gf.results.length = 0 := by rw [resultsEq]; rfl
  refine FirTalos.Correctness.terminatesWith_of_wp_body_at (by rw [closed]; rfl) (by rw [closed]; exact found) ?_
  rw [code]
  simp only [Function.numParams, params, Function.toLocals, locals_, List.take_succ_cons, List.take_zero, List.reverse_cons,
    List.reverse_nil, List.nil_append]
  refine wp.conseq ?_ (FirTalos.Correctness.Wasm.wp_append_of_no_fallthrough (Q := fun c => c = .Return b' []) (by simp) (body _ rfl))
  rintro _ rfl
  simp only [FirTalos.Correctness.FunctionBodyPost, results, Function.numParams, params, List.take_zero, List.nil_append,
    List.drop_succ_cons, List.drop_zero]
  trivial

variable {V : Type} {m n : Wasm.Module} {env : HostEnv Host} {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
  {full : Store Unit → Prop} {ends : Store Host → Prop} {z : Shape} {k i : Nat} {imp : ImportDecl} {gf : Function}

/-- `delete` in the linked module does what the hosted `delete` does, with the block back in the free lists. -/
theorem operation_delete_linked {sm : Fir.Wasm.Module} {ordinal release recycle : Nat} {rf cf : Function}
    (writing : Writing R ends start g) (closed : n.imports = []) (emitted : Emitted n)
    (adapted : FirTalos.function sm (deleteWrapper ordinal true) = .ok gf) (found : n.funcs[i]? = some gf)
    (one : FirTalos.callIndex? sm (.declaration releaseHeaderName) = some release)
    (two : FirTalos.callIndex? sm (.declaration recycleName) = some recycle)
    (releaseAdapted : FirTalos.function sm releaseHeaderFunction = .ok rf) (releaseFound : n.funcs[release]? = some rf)
    (recycleAdapted : FirTalos.function sm (recycleFunction g) = .ok cf) (recycleFound : n.funcs[recycle]? = some cf)
    (imported : m.imports[k]? = some imp) (host : env.funcs[k]? = some (CallGuard.strict.wrap .delete { deleteFn with invoke := deleteReuse })) :
    Operation m n env R view full ends z k [.call i] := by
  refine operation_helper closed emitted found imported host ?_ ?_
  · intro a a' b args vs tail rel ran
    left
    obtain ⟨⟨tables, h, am, mem, ⟨w, v, h', rfl, val, step⟩⟩, raw⟩ := strict_return ran
    change deleteReuse a [objectArg w] = .Return vs a' at raw
    have store := writing.store rel
    rcases specDel_cases step with rfl | ⟨l, c, o, rfl, cell, live, ctor⟩
    · cases val
      have eq : a' = clearFailure a ∧ vs = [] := by
        simp only [deleteReuse, releaseStep, Word32.ofUInt32_ofNat_value, deleteIn_zero] at raw
        injection raw with e₁ e₂
        exact ⟨e₂.symm, e₁.symm⟩
      obtain ⟨rfl, rfl⟩ := eq
      obtain ⟨N, runs⟩ := delete_runs (tail := tail) (b := b) (w := 0) adapted one two closed found fun Q done => wp_delete_zero done
      refine ⟨N, fun fuel le => ?_⟩
      obtain ⟨out, final, ran, rfl, rfl⟩ := runs fuel le
      exact ⟨_, _, ran, by simp, writing.clear rel⟩
    · cases val with
      | heap _ _ map class_ =>
      obtain ⟨hdr, read, limit, _, obj⟩ := mem.1.at_live cell live map
      have kind : hdr.kind = .constructor := by
        simp only [ObjectRel, ctor] at obj
        obtain ⟨r, get, kind, _⟩ := obj.header
        rw [read] at get
        cases get
        exact kind
      have nonzero : (w == Word32.zero) = false := by
        change (w.value == 0) = false
        apply beq_eq_false_iff_ne.mpr
        intro zero
        simp [Word32.classify, zero] at class_
      cases wrote : writeLiveHeader a.host.runtime.heap w hdr.forRelease with
      | error e =>
        simp [deleteReuse, releaseStep, deleteIn, deleteObject, clearFailure, nonzero, class_, read, liftMemory, bind, Except.bind,
          obj.not_promoted read, wrote, Except.map, trap] at raw
      | ok s' =>
      have eq : a' = setHeap a s' (ReleasedBlockIndex.free a.host.runtime.heap.released w hdr) ∧ vs = [] := by
        simp [deleteReuse, releaseStep, deleteIn, deleteObject, clearFailure, nonzero, class_, read, liftMemory, bind, Except.bind,
          obj.not_promoted read, wrote, Except.map] at raw
        exact ⟨raw.2.symm, raw.1⟩
      obtain ⟨rfl, rfl⟩ := eq
      obtain ⟨view₁, dead⟩ := store.markDead mem.1 mem.2 writing.base cell live map read wrote
      have same : s'.heapCursor = a.host.runtime.heap.heapCursor ∧ s'.released = a.host.runtime.heap.released := by
        simp only [writeLiveHeader, bind, Except.bind, pure, Except.pure] at wrote
        split at wrote <;> cases wrote
        exact ⟨rfl, rfl⟩
      have apart : ∀ x ∈ a.host.runtime.heap.released, Apart ⟨w, hdr.allocationBytes.toNat⟩ x := fun x mem_ =>
        (mem.2.blocks.live x mem_ l c w hdr cell live map read).symm
      have view₂ := view₁.push (w := w) (hdr := hdr) (by
        show DeadBlock _ s'.heapCursor _
        rw [same.1]; exact dead) writing.base (by
        show ∀ x ∈ s'.released, _
        rw [same.2]; exact apart)
      obtain ⟨u, sameU, mirrors⟩ := store.memory
      have facts := MemoryState.PrefixExtension.readLiveHeader_facts _ w hdr read
      have readU := mirrors.sameHeader mem.2.blocks cell live map read
      have factsU := MemoryState.PrefixExtension.readLiveHeader_facts _ w hdr readU
      have exact_ := mirrors.exactWords mem.2 (.inr ⟨l, c, cell, live, map⟩) mem.1 readU
      have bound : w.value + headerBytes ≤ u.memory.size := by
        have := factsU.2.2.2.1; have := factsU.2.2.2.2.2; omega
      have at_ := ResidentArrayReads.headerAt sameU exact_ bound
      have word : (UInt32.ofNat w.value).toNat = w.value := UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using w.isLt)
      have shape : w.value ≠ 0 ∧ w.value % 2 ≠ 1 ∧ w.value % 8 = 0 := by
        unfold Word32.classify at class_
        split at class_ <;> try cases class_
        split at class_ <;> try cases class_
        split at class_
        case isFalse => cases class_
        exact ⟨by assumption, by assumption, by assumption⟩
      have frontier : AtFrontier { b with mem := releaseHeaderMemory b.mem (UInt32.ofNat w.value) } g a.host.runtime.heap.heapCursor :=
        ⟨store.frontier, by have := mirrors.above read; have := writing.base; omega, by
          rw [← mirrors.cursor]; exact mirrors.frontier.cursorAligned, by
          show _ ≤ b.mem.pages * wasmPageBytes
          rw [← mirrors.cursor, ← sameU.size_eq]; exact mirrors.frontier.cursorInBounds, by
          show b.mem.pages ≤ 65536
          have one := sameU.size_eq; have two := sameU.size_le
          unfold wasmPageBytes at one; unfold UInt32.size at two; omega⟩
      have lists : FreeLists (releaseHeaderMemory b.mem (UInt32.ofNat w.value)) a.host.runtime.heap.heapCursor a.host.runtime.heap.released := by
        have := view₁.lists
        change FreeLists _ s'.heapCursor s'.released at this
        rwa [same.1, same.2] at this
      have first := releaseHeader_runs (b := b) (w := UInt32.ofNat w.value) releaseAdapted closed releaseFound at_.bound
      have second := (recycle_push (env := {}) recycleAdapted (by rw [closed]; rfl) (by rw [closed]; exact recycleFound) frontier lists dead apart).2
      obtain ⟨N, runs⟩ := delete_runs (tail := tail) (b := b) adapted one two closed found fun Q done =>
        wp_delete_live (Q := Q) at_ facts.2.2.1 (by rw [kind]; intro no; cases no) (by
          intro zero; exact shape.1 (by rw [← word, zero]; rfl))
          (by
            apply UInt32.toNat_inj.mp
            rw [UInt32.and_comm, UInt32.toNat_and, word]
            exact (Nat.and_two_pow_sub_one_eq_mod w.value 1).trans (by simp; omega))
          (by
            apply UInt32.toNat_inj.mp
            rw [UInt32.and_comm, UInt32.toNat_and, word]
            exact (Nat.and_two_pow_sub_one_eq_mod w.value 3).trans shape.2.2) first second done
      refine ⟨N, fun fuel le => ?_⟩
      obtain ⟨out, final, ran, rfl, rfl⟩ := runs fuel le
      refine ⟨_, _, ran, by simp, ?_⟩
      have view₃ := view₂
      rw [show (replaceHeap a s').host.runtime.heap.released = a.host.runtime.heap.released from same.2] at view₃
      have above := mirrors.above read
      have room : w.value + hdr.allocationBytes.toNat ≤ b.mem.pages * wasmPageBytes := by
        rw [← sameU.size_eq]; exact factsU.2.2.2.2.2
      have fits : w.value + hdr.allocationBytes.toNat < UInt32.size := Nat.lt_of_le_of_lt dead.limit store.lists.fits
      exact writing.replace (b := b) (s' := { s' with released := ReleasedBlockIndex.free a.host.runtime.heap.released w hdr })
        (mem := recycled (releaseHeaderMemory b.mem (UInt32.ofNat w.value)) ⟨w, hdr.allocationBytes.toNat⟩) rel
        ⟨writeLiveHeader_size (t := s') wrote (Nat.le_trans (Nat.add_le_add_left facts.2.2.2.1 _) facts.2.2.2.2.2), same.1, fun x mem => by
          simp only [ReleasedBlockIndex.free] at mem
          split at mem
          · rcases List.mem_cons.mp mem with rfl | mem
            · exact .inr above
            · exact .inl mem
          · exact .inl mem,
        (keeps_releaseHeader facts.2.2.2.1 fits (by simp) above room).trans
          (keeps_recycled dead store.lists.fits (by simp) (by simp) above room)⟩ view₃
  · intro a a' b args tail msg rel ran ended
    rcases strict_trap ran with rfl | ⟨⟨tables, h, am, mem, ⟨w, v, h', rfl, val, step⟩⟩, raw⟩
    · exact absurd ended (writing.refusal _)
    exfalso
    change deleteReuse a [objectArg w] = .Trap a' msg at raw
    rcases specDel_cases step with rfl | ⟨l, c, o, rfl, cell, live, ctor⟩
    · cases val
      simp only [deleteReuse, releaseStep, Word32.ofUInt32_ofNat_value, deleteIn_zero] at raw
      cases raw
    · obtain ⟨t, rest, ok, _⟩ := mem.1.delete_in mem.2 (by cases val with | heap _ _ map class_ => exact .heap _ _ map class_) (spec_live_iff.mpr ⟨cell, live⟩)
      simp only [deleteReuse, releaseStep, clearFailure, Word32.ofUInt32_ofNat_value, ok] at raw
      cases raw

end FirTalos.Linking
