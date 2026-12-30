import Batteries.Tactic.OpenPrivate
import FirTalos.Binary.ArrayCall
import FirTalos.Binary.ArrayPushFailure
import FirTalos.Binary.ArrayPushStep
import FirTalos.Binary.JointArrayWrite
import FirTalos.Binary.ArrayPushGrow
import FirTalos.Binary.ArrayPushLoop

/-!
# Execution of a private Array.push helper

The hosted reply fixes the receiver and the branch. Use the same allocation
frame for both kinds of copy. A shared copy retains each old slot and then
consumes the receiver. An exclusive copy transfers its slots and recycles
the old block.
-/

set_option autoImplicit false

namespace FirTalos.Binary.ArrayPushRun

open Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.Linking FirTalos.Linking.Joint
open FirTalos.Linking.Joint.ArrayWrite
open FirTalos.Binary.LinkerArrayWrite FirTalos.Binary.LinkerArrayWriteFull
open FirTalos.Binary.ArrayPushInit FirTalos.Binary.ArrayPushStart FirTalos.Binary.ArrayPushInput
open FirTalos.Binary.ArrayPushFailure FirTalos.Binary.ArrayPushObserve
open FirTalos.Binary.ArrayPushGrow FirTalos.Binary.ArrayPushRetain FirTalos.Binary.ArrayPushLoop
open FirTalos.Binary.HelperStays
open private incrementOnceFunction from Fir.Wasm.Emit.ResidentReferenceCount

variable {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {start g idx oomIdx allocIdx recycleIdx incIdx : Nat} {gf gAlloc gOom gInc : Wasm.Function}
    {R : Store Host → Store Unit → Prop} {ends : Store Host → Prop}
    {a : Store Host} {b b₁ : Store Unit} {tail : List Wasm.Value}
    {tables : ClosureTables} {h : Spec.Heap .bits32} {am : AddrMap}
    {source dst w erased : Word32}

/-- Project the element relation from the same reads used to classify the input. -/
private theorem elements {excl : Bool} (input : Facts start g a b h am source w excl) :
    ∀ (i : Nat) x, input.elems[i]? = some x →
      ∃ p, input.words[i]? = some p ∧ SpecObjectRel am p x := by
  intro i x at_
  obtain ⟨p, read, rel, _⟩ := input.slot i x at_
  exact ⟨p, read, rel⟩

/-- A shared push, including aliasing elements and a persistent receiver. -/
theorem shared {t u : MemoryState} {blocks : ReleasedBlockIndex}
    (code : Decoded sm n g idx oomIdx allocIdx recycleIdx incIdx gf gAlloc gOom)
    (writing : Writing R ends start g)
    (mem : MemRel true tables h a.host.runtime.heap am)
    (input : Facts start g a b h am source w false)
    (ok : allocateIn (allocateResidentArray · (input.words.push w)
      (2 * (input.header.aux1.toNat + 1))) a.host.runtime.heap.released a.host.runtime.heap =
      .ok (t, blocks, dst))
    (inc : incrementMany { t with released := blocks } input.words.toList = .ok u)
    (stage : Frame R n start g allocIdx a b b₁ t blocks dst (input.words.push w).size
      (2 * (input.header.aux1.toNat + 1)))
    (incSame : ∃ kInc, Same incrementOnceFunction kInc ∧ FirTalos.function sm kInc = .ok gInc)
    (incFound : n.funcs[incIdx]? = some gInc) :
    Wasm.TerminatesWith {} n idx b
      ([.i32 (UInt32.ofNat w.value), .i32 (UInt32.ofNat source.value),
        .i32 (UInt32.ofNat erased.value)] ++ tail)
      (fun b' out => out = .i32 (UInt32.ofNat dst.value) :: tail ∧
        R (replaceHeap a (consumeSharedHost u source)) b') := by
  obtain ⟨ext, post, placed, complete, rel, ready⟩ :=
    prepare writing mem input.cell_at input.live input.array input.mapped input.size input.words_size
      (by rw [input.size]; omega) (elements input) input.pushed_rel ok stage
  have entered := enter (source := source) (dst := dst) (w := w)
    writing input.size input.words_size post rel ready
  unfold initialized at entered
  rw [next_size] at entered
  have many : input.header.refCount ≠ 1 := by
    intro one
    exact Bool.false_ne_true (input.plan_exclusive.trans (input.exclusive.mp one))
  obtain ⟨incActual, same, adapted⟩ := incSame
  have run := pushTrusted_runs_shared_ok
    (tail := tail) (val := UInt32.ofNat w.value) (e0 := UInt32.ofNat erased.value)
    (b1 := b₁) (dst := UInt32.ofNat dst.value)
    (Inv := copyRetainInv R start g a { t with released := blocks } tables
      (h.push { object := .array (input.elems.push input.pushed) }) (am.extend h.size dst)
      input.elems.toList input.words.toList (UInt32.ofNat source.value)
      (UInt32.ofNat dst.value) input.header.aux1.toNat)
    (Post := R (replaceHeap a (consumeSharedHost u source)))
    code.closed code.oom code.alloc code.recycle code.inc code.adapted code.found input.header_at
    many stage.fits stage.run entered
    (fun _ _ lt inv =>
      ArrayPushStep.step writing code.closed same adapted incFound input.size
        placed.old input.live input.array (ext _ _ input.mapped)
        placed.dest rfl rfl (am.extend_self _ _) placed.distinct
        (old_slots ext (elements input) input.alive) inv lt)
    (fun _ inv =>
      after_copy writing post.1 placed.old input.live input.plan_exclusive.symm (ext _ _ input.mapped)
        placed.dest rfl rfl (am.extend_self _ _) placed.distinct (input.pushed_rel.mono ext)
        input.size inc inv)
  obtain ⟨N, runs⟩ := run
  refine ⟨N, fun fuel enough => ?_⟩
  obtain ⟨out, st, ran, related, returned⟩ := runs fuel enough
  exact ⟨_, _, ran, returned, related⟩

/-- Every non-refused typed push gives the owned table its call step.
The linked allocator can fail before the host only in the permitted mode. -/
theorem step {V : Type} {mod : Spec.Module} {view : Store Unit → V}
    {full cut : Store Unit → Prop} {reply : TargetReply}
    (code : Decoded sm n g idx oomIdx allocIdx recycleIdx incIdx gf gAlloc gOom)
    (recycler : ClosureRecycler sm n g)
    (incSame : ∃ kInc, Same incrementOnceFunction kInc ∧ FirTalos.function sm kInc = .ok gInc)
    (incFound : n.funcs[incIdx]? = some gInc)
    (writing : Writing R ends start g) (alloc : Allocating n R view full ends start g)
    (rel : R a b)
    (call : TypedCall mod tables ``Array.push
      #[.word32 erased, .word32 source, .word32 w] a.host.runtime.heap)
    (ran : arrayWriteHostIn #[] mod ``Array.push
      #[.word32 erased, .word32 source, .word32 w] a.host.runtime.heap a.host.runtime.world = reply)
    (accepted : ∀ reason, reply ≠ .refuse reason) :
    CallStep n idx g R view cut a b
      ([.i32 (UInt32.ofNat w.value), .i32 (UInt32.ofNat source.value),
        .i32 (UInt32.ofNat erased.value)] ++ tail) tail reply := by
  obtain ⟨h, am, excl, input, mem, result⟩ :=
    classify (writing.store rel) call ran accepted
  cases result with
  | inPlace room push =>
    exact CallStep.word (arrayPush_inPlace_storeView writing rel code.closed code.adapted code.found
      mem input.cell_at input.live input.array input.mapped input.header_read
      (input.exclusive.mpr input.plan_exclusive.symm) room push)
  | copy noRoom ok transfer =>
    rcases frame_of_success alloc rel code.closed code.mem32
        code.allocAdapted code.allocFound ok with ⟨b₁, stage⟩ | ⟨short, impossible⟩
    · apply CallStep.word
      cases transfer with
      | exclusive retire =>
        exact grow code.closed code.oom code.alloc code.recycle code.inc recycler
          code.adapted code.found writing mem input.cell_at input.live input.array
          input.mapped input.header_read input.header_at input.size input.size_le_capacity
          input.words_size (elements input) input.pushed_rel
          (input.exclusive.mpr input.plan_exclusive.symm) (noRoom rfl) ok retire stage
      | shared inc =>
        exact shared (erased := erased) code writing mem input ok inc stage incSame incFound
    · obtain ⟨_, same, trap⟩ :=
        marked (tail := tail) (erased := erased) code alloc rel input noRoom short
      refine .inr ⟨trap, same, ?_⟩
      intro x u w' ev eq mode
      cases eq
      rw [transfer.cursor] at mode
      exact mode.resolve_left impossible
  | full noRoom short =>
    obtain ⟨_, same, trap⟩ :=
      marked (tail := tail) (erased := erased) code alloc rel input noRoom (short _)
    exact .inr ⟨trap, same, by intro x u w' ev eq; cases eq⟩
  | refuse => exact (accepted _ rfl).elim

end FirTalos.Binary.ArrayPushRun
