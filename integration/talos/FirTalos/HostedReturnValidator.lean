module

public import FirTalos.HostedReturnInterface
import all FirTalos.HostedReturnInterface

@[expose] public section

namespace FirTalos.HostedSteps

open Wasm

open private successfulList from FirTalos.HostedReturnInterface

/-- Direct-return functions with checked straight-line stacks and in-range
parameter reads pass the actual Talos module validator. -/
theorem validateReturns (fs : List Wasm.Function) (es : List Wasm.Export)
    (iface : ({ funcs := fs, exports := es } : Wasm.Module).checkInterface = .ok ())
    (plain : ∀ f ∈ fs, PlainTypes f)
    (shape : ∀ f ∈ fs, ∃ i, f.body = [.localGet i, .ret] ∧ i < f.params.length)
    (types : ∀ f ∈ fs,
      ({ funcs := fs, exports := es } : Wasm.Module).checkFuncStraight f = .ok ()) :
    ({ funcs := fs, exports := es } : Wasm.Module).validate = .ok () := by
  unfold Wasm.Module.validate
  simp only [iface, checkPlainTypes fs es plain, Option.toList_none, List.append_nil, List.zipIdx_nil, List.forIn_nil, Bool.false_eq_true, ite_false,
    bind, Except.bind, pure, Except.pure]
  rw [successfulList]
  · rw [successfulList]
    intro f h
    obtain ⟨i, body, lt⟩ := shape f h
    rw [types f h, body, Wasm.Program.checkBranchDepth]
    rfl
  intro f h
  obtain ⟨i, body, lt⟩ := shape f h
  rw [body]
  have bound : i < f.params.length + f.locals.length := by omega
  have flat : Wasm.Program.allInstrs [.localGet i, .ret] = [.localGet i, .ret] := by
    rw [Wasm.Program.allInstrs]
    rfl
  rw [flat, successfulList]
  intro ins member
  simp at member
  rcases member with rfl | rfl
  · simp only [Wasm.Instruction.checkLocalRefs, Nat.not_le.mpr bound, ite_false]
    rfl
  · rfl

end FirTalos.HostedSteps
