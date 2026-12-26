import FirTalos.HostedClosureSite
import FirTalos.ClosureReuseHeap
import FirTalos.HostedDecrement

/-!
# A closure transfer at a suspended application

Preserve the caller's memory charge across the exclusive and shared
paths, including the retain of each repeated capture. Recover the header
used by the matcher and the snapshot used by the selected branch from
one source step. The branch then extends the closure or calls its code.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace


variable {source : Fir.Wasm.Module} {ctx : Fir.Wasm.Context} {fn : Fir.Wasm.Function}
  {labels : LabelContext} {d : LCNF.LetDecl .impure} {x : FVarId} {raw : Array Spec.Arg}
  {tail : Spec.Code} {sc : Spec.Scope .bits32} {rt : Spec.Runtime .bits32}
  {saved : List (Spec.Frame .bits32)} {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32}
  {policy : Spec.ExclusivityPolicy .bits32} {pending next : Spec.State .bits32}
  {seed m : AddrMap} {stack : List Wasm.Value} {outer : Wasm.Program}
  {frames : List StructuredWasmFrame} {before : StructuredWasmState Host}
  {E : Type} {view : Array ConcreteExternalEvent → Array E} {event : E → Observed → Prop}
  {table : ClosureTables} {code : List Fir.Wasm.Instruction} {program : Wasm.Program}
  {args fixed : Array (Spec.Value .bits32)} {arity : Nat} {f : Name}

variable (site : ClosureSite table seed ctx source fn labels stack outer frames
  sc d tail x raw rt saved pending before)

/-- The matcher consumes the reference exactly once. Its snapshot has
the original fields even when the live header has been retired. -/
structure ClosureTransfer (site : ClosureSite table seed ctx source fn labels stack outer frames
    sc d tail x raw rt saved pending before) (mod : Spec.Module) (next : Spec.State .bits32) where
  f : Name
  arity : Nat
  decl : Spec.Decl
  cell : Spec.HeapCell .bits32
  fixed : Array (Spec.Value .bits32)
  md : ClosureMetadata
  ks : Array AbiKind
  lanes : Array LaneValue
  mem : MemoryState
  heap : Spec.Heap .bits32
  lookup : mod.program.findDecl? f = some decl
  boxed : Spec.boxedABI decl = true
  size : decl.params.size = arity
  shorter : fixed.size < arity
  binding : ∃ env, Spec.bindParams [] (decl.params.extract 0 (fixed ++ site.args).size)
    ((fixed ++ site.args).extract 0 arity) = .ok env
  decoded : Decoded table before.store.host.runtime.heap site.am site.ptr cell f arity fixed md
  live : Spec.live rt.heap site.loc = .ok cell
  shape : cell.object = .closure f arity fixed
  takes : Takeable rt.heap site.loc cell arity fixed
  taken : takeClosureApplication before.store.host.runtime.heap table.dispatch table.descriptors
    site.ptr = .ok (mem,⟨site.ptr,f,arity,ks,lanes⟩)
  captures : Captures site.am ks fixed lanes
  cursor : mem.heapCursor = before.store.host.runtime.heap.heapCursor
  charge : WithinCharge mem heap
  related : HeapRel table heap mem site.am
  outcome :
    let all := fixed ++ site.args
    next = if all.size < arity then
        let (out,v) := Spec.alloc heap (.closure f arity all)
        {pending with control := .ret v,rt.heap := out}
      else
        let fr := if arity < all.size then
            Spec.Frame.apply (all.extract arity all.size) :: pending.frames else pending.frames
        {pending with control := .call f (all.extract 0 arity),frames := fr,rt.heap := heap}

private theorem transfer_charge {h k : Spec.Heap .bits32} {l : Spec.Location}
    {cell : Spec.HeapCell .bits32}
    (live : Spec.live h l = .ok cell)
    (transfer : Transferred h l cell fixed k) : heapBytes k = heapBytes h := by
  unfold Transferred at transfer
  split at transfer
  · subst k
    exact heapBytes_setIfInBounds_of_same_objectBytes (Spec.live_ok live).1 rfl
  · obtain ⟨mid,retain,release⟩ := transfer
    rw [heapBytes_release release]
    rw [Array.foldlM_toList] at retain
    exact Spec.fold_ok (P := fun t => heapBytes t = heapBytes h)
      (fun _ _ _ eq step => (heapBytes_retains step).trans eq) rfl retain

theorem ClosureSite.consume {roots : Spec.Roots}
    (wf : Spec.HeapWF mod rt roots)
    (step : Spec.step mod policy oracle pending = .inr next) :
    Nonempty (ClosureTransfer site mod next) := by
  have ctrl : pending.control = .apply (.object (.heap site.loc)) site.args := by
    exact congrArg Spec.State.control site.suspended
  have runtime : pending.rt = rt := by rw [site.suspended]
  have run : Spec.applyClosure mod pending (.object (.heap site.loc)) site.args = .ok next := by
    have advance : Spec.advance mod policy oracle pending = .ok (.inr next) := by
      unfold Spec.step at step
      split at step <;> cases step; assumption
    simp only [Spec.advance,ctrl] at advance
    obtain ⟨out,run,done⟩ := Spec.bind_ok advance
    cases done
    exact run
  unfold Spec.applyClosure at run
  obtain ⟨loc,ptr,run⟩ := Spec.bind_ok run
  have eq : site.loc = loc := Option.some.inj (Spec.need_ok ptr)
  subst loc
  obtain ⟨cell,live,run⟩ := Spec.bind_ok run
  rw [runtime] at live
  split at run
  next f arity fixed shape =>
    obtain ⟨decl,find,run⟩ := Spec.bind_ok run
    obtain ⟨_,guard,run⟩ := Spec.bind_ok run
    have checks := Spec.ensure_ok guard
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at checks
    obtain ⟨⟨⟨⟨_,_⟩,boxed⟩,count⟩,lt⟩ := checks
    obtain ⟨env,bound,run⟩ := Spec.bind_ok run
    have pull {α β γ : Type} (b : Prop) [Decidable b] (u : Spec.Exec α) (v : Spec.Exec β)
        (z : β → Spec.Exec α) (j : α → Spec.Exec γ) :
        (if b then u >>= j else v >>= fun a => z a >>= j) =
        ((if b then u else v >>= z) >>= j) := by split <;> simp [bind_assoc]
    dsimp only at run
    rw [pull] at run
    obtain ⟨heap,consume,run⟩ := Spec.bind_ok run
    rw [runtime] at consume
    have effect : Transferred rt.heap site.loc cell fixed heap := by
      unfold Transferred
      split at consume
      next ex => rw [ite_eq_left ex]; cases consume; rfl
      next shared =>
        rw [ite_eq_right shared]
        obtain ⟨mid,keep,drop⟩ := Spec.bind_ok consume
        rw [← Array.foldlM_toList] at keep
        exact ⟨mid,keep,drop⟩
    obtain ⟨md,decoded⟩ := site.heap.read_closure site.pointer live shape lt
    obtain ⟨mem,ks,lanes,taken,cursor,related,caps⟩ :=
      site.heap.take wf site.pointer live shape lt effect
    have charge : WithinCharge mem heap := by
      unfold WithinCharge
      rw [cursor,transfer_charge live effect]
      exact site.budget
    refine ⟨⟨f,arity,decl,cell,fixed,md,ks,lanes,mem,heap,Spec.need_ok find,
      boxed,count,lt,⟨env,bound⟩,decoded,live,shape,takeable_of_wf wf live shape lt effect,taken,caps,cursor,charge,related,?_⟩⟩
    dsimp only
    split at run
    next under => rw [ite_eq_left under]; cases run; rfl
    next full => rw [ite_eq_right full]; cases run; rfl
  next => contradiction

variable {site : ClosureSite table seed ctx source fn labels stack outer frames
  sc d tail x raw rt saved pending before}

/-- Every test of a candidate at this site is justified, the misses before the selected one too: the argument is the
live source closure, no projection is pending, and no test before the match changes the store. -/
theorem ClosureTransfer.matchFine (t : ClosureTransfer site mod next)
    (idle : before.store.host.closureRemaining = 0)
    (dispatchEq : before.store.host.closureDispatch = table.dispatch)
    (descriptors : before.store.host.closureDescriptors = table.descriptors)
    (g : Name) (n k : Nat) :
    Fine table rt.heap site.am before.store [objectArg site.ptr] (.closureMatches g n k) :=
  ⟨idle,dispatchEq,descriptors,site.ptr,site.loc,t.cell,t.f,t.arity,t.fixed,rfl,site.pointer,t.live,t.shape,t.takes⟩

theorem ClosureTransfer.arityFits (t : ClosureTransfer site mod next) :
    t.arity < UInt32.size := by
  have bound := t.boxed
  simp only [Spec.boxedABI,Bool.and_eq_true,decide_eq_true_eq] at bound
  rw [← t.size]
  exact lt_trans bound.1.1.2 (by decide)

theorem ClosureTransfer.objects (t : ClosureTransfer site mod next)
    (within : t.fixed.size + site.args.size ≤ t.arity) :
    ∀ x ∈ site.args, x.matchesType .tobject = true := by
  obtain ⟨env,bound⟩ := t.binding
  have le : (t.fixed ++ site.args).size ≤ t.arity := by simpa using within
  have whole : (t.fixed ++ site.args).extract 0 t.arity = t.fixed ++ site.args := by
    rcases Nat.lt_or_eq_of_le le with lt | eq
    · rw [Array.extract_of_size_lt lt,Array.extract_size]
    · rw [← eq,Array.extract_size]
  rw [whole] at bound
  have all := (Spec.RC.boxed_prefix_fields t.boxed bound).2
  intro v mem
  exact all _ (Array.mem_append.mpr (.inr mem))

theorem ClosureTransfer.saturated (t : ClosureTransfer site mod next)
    (full : t.fixed.size + site.args.size = t.arity) :
    next = ⟨.call t.f (t.fixed ++ site.args),.bind sc d.fvarId site.ty tail :: saved,
      {rt with heap := t.heap}⟩ := by
  have count : (t.fixed ++ site.args).size = t.arity := by simpa using full
  have eq := t.outcome
  have runtime := congrArg Spec.State.rt site.suspended
  have fr := congrArg Spec.State.frames site.suspended
  simp only [count,lt_self_iff_false,↓reduceIte,runtime,fr] at eq
  simpa only [← count,Array.extract_size] using eq

theorem ClosureTransfer.under (t : ClosureTransfer site mod next)
    (less : t.fixed.size + site.args.size < t.arity) :
    let result := Spec.alloc t.heap (.closure t.f t.arity (t.fixed ++ site.args))
    next = ⟨.ret result.2,.bind sc d.fvarId site.ty tail :: saved,{rt with heap := result.1}⟩ := by
  have count : (t.fixed ++ site.args).size < t.arity := by simpa using less
  have eq := t.outcome
  have runtime := congrArg Spec.State.rt site.suspended
  have fr := congrArg Spec.State.frames site.suspended
  simpa only [count,↓reduceIte,runtime,fr] using eq

end FirTalos.HostedSteps
