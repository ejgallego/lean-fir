module

public import Fir.Compiler.ArrayWriteHost

/-! # Inverting the actual Array.push request

Both the external result shape and the linked execution use the selected
host plan. Recover it once, without presupposing which request parameters
were zipped or how the primitive will treat the receiver.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.ArrayPushDispatch

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap

variable {s : MemoryState} {source val erased : Word32} {world : Nat}

/-- Recover the host plan from a non-refusal. This uses the actual zipped
request parameters. No typed-signature coincidence between different calls
or assumption that all array writes succeed is needed. -/
theorem plan_of_reply {m : Spec.Module} {d : Spec.Decl}
    {desc : ClosureDescriptorTable} {reply : TargetReply}
    (found : m.program.findDecl? ``Array.push = some d)
    (ran : arrayWriteHostIn desc m ``Array.push
      #[.word32 erased, .word32 source, .word32 val] s world = reply)
    (accepted : ∀ reason, reply ≠ .refuse reason) :
    ∃ excl,
      planWrite (hostWriteReader s) .push (d.params.toList.zip
        (#[.word32 erased, .word32 source, .word32 val] : Array ConcreteValue).toList) =
        some (.push (.word32 source) (.word32 val) excl) ∧
      execWriteHost desc s world (.push (.word32 source) (.word32 val) excl) = reply := by
  have row : writeOp ``Array.push = some .push := rfl
  simp only [arrayWriteHostIn, found, row, Option.bind_some] at ran
  split at ran
  · split at ran
    · exact (accepted _ ran.symm).elim
    · next plan chosen =>
      have shape : ∃ excl, plan = .push (.word32 source) (.word32 val) excl := by
        match ps : d.params.toList with
        | p₀ :: p₁ :: p₂ :: rest =>
          rw [ps] at chosen
          change planWrite (hostWriteReader s) .push
            ((p₀, .word32 erased) :: (p₁, .word32 source) :: (p₂, .word32 val) :: rest.zip []) =
            some plan at chosen
          simp only [List.zip_nil_right] at chosen
          rw [planWrite] at chosen
          split at chosen
          · obtain ⟨⟨_, excl⟩, _, rfl⟩ := Option.map_eq_some_iff.mp chosen
            exact ⟨excl, rfl⟩
          · cases chosen
        | [] | [_] | [_, _] => rw [ps] at chosen; cases chosen
      obtain ⟨excl, rfl⟩ := shape
      exact ⟨excl, chosen, ran⟩
  · exact (accepted _ ran.symm).elim

end FirTalos.Binary.ArrayPushDispatch
