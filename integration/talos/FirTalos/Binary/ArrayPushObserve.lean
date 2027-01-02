module

public import FirTalos.Binary.ArrayPushDispatch
public import FirTalos.Binary.ArrayPushInput
public import FirTalos.Binary.ArrayPushPlan
public import FirTalos.Binary.JointTable

/-!
# Relating the input of an Array.push call to its actual reply

The call's own request fixes the declaration and parameters. Recover the
source cell, reads, and branch from that one witness. There is no assumption
that two independently chosen requests agree on their type information.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.ArrayPushObserve

open Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Linking FirTalos.Linking.Joint
open FirTalos.Binary.ArrayPushDispatch FirTalos.Binary.ArrayPushInput FirTalos.Binary.ArrayPushPlan

variable {m : Spec.Module} {tables : ClosureTables} {a : Store Host} {b : Store Unit}
    {start g : Nat} {erased source val : Word32} {desc : ClosureDescriptorTable}

/-- Classify the actual accepted or exhausted call over a linked heap. All
facts about the receiver come from the request witnessing this typed call. -/
theorem classify {reply : TargetReply}
    (sv : StoreView start g a b)
    (call : TypedCall m tables ``Array.push
      #[.word32 erased, .word32 source, .word32 val] a.host.runtime.heap)
    (ran : arrayWriteHostIn desc m ``Array.push
      #[.word32 erased, .word32 source, .word32 val] a.host.runtime.heap a.host.runtime.world = reply)
    (accepted : ∀ reason, reply ≠ .refuse reason) :
    ∃ (h : Spec.Heap .bits32) (am : AddrMap) (excl : Bool)
        (input : Facts start g a b h am source val excl),
      MemRel true tables h a.host.runtime.heap am ∧
      Outcome a.host.runtime.heap source val input.words input.header a.host.runtime.world excl reply := by
  obtain ⟨q, h, am, name, wf, _, liveArgs, _, mem, values⟩ := call
  obtain ⟨_, d, found, _, params, _⟩ := (show q.wellFormed m from wf)
  rw [← name] at found
  obtain ⟨excl, plan, exec⟩ := plan_of_reply found ran accepted
  rw [← params] at plan
  obtain ⟨input⟩ := of_planWrite sv mem wf liveArgs values plan
  refine ⟨h, am, excl, input, mem, ?_⟩
  rw [← exec]
  exact outcome sv.lists input.header_read input.capacity.1
    (by rw [input.size]; exact input.host_words) (input.words_size.trans input.size.symm)

/-- The successful response returns an address and leaves the world alone. -/
theorem success_shape {v : ConcreteValue} {t : MemoryState} {world : Nat}
    {ev : Option Observed}
    (sv : StoreView start g a b)
    (call : TypedCall m tables ``Array.push
      #[.word32 erased, .word32 source, .word32 val] a.host.runtime.heap)
    (ran : arrayWriteHostIn desc m ``Array.push
      #[.word32 erased, .word32 source, .word32 val] a.host.runtime.heap a.host.runtime.world =
      .ok v t world ev) :
    ∃ dst, v = .word32 dst ∧ world = a.host.runtime.world ∧ ev = none := by
  obtain ⟨_, _, _, _, _, casesOf⟩ := classify sv call ran (by intro reason no; cases no)
  cases casesOf <;> exact ⟨_, rfl, rfl, rfl⟩

end FirTalos.Binary.ArrayPushObserve
