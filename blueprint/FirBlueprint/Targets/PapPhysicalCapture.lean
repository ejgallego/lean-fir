import FirBlueprint.Targets.PapPhysicalLayout
import FirBlueprint.Targets.ObjectDispatchRun
import Batteries.Tactic.OpenPrivate

open private read_slot write_slot from FirBlueprint.Targets.ObjectDispatchRun

open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

/-- Executing the capture prefix `[.localGet 0, .call cap, .localSet 2]` calls
`cap` on the first parameter `a` and writes the returned address into local
slot `2`, leaving the continuation `rest` with the updated store and locals. -/
theorem exec_capture_prefix
    {m : Wasm.Module} {env : Wasm.HostEnv Host}
    {start live : Wasm.Store Host}
    {cap f : Nat} {a b addr : Wasm.Value} {rest : Wasm.Program}
    (captured : Wasm.run f m cap start [a] env = .Success [addr] live) :
    Wasm.exec (f + 1) m start ⟨[a, b], [.i32 0, .i32 0], []⟩
      ([Wasm.Instruction.localGet 0, .call cap, .localSet 2] ++ rest) env =
      Wasm.exec (f + 1) m live ⟨[a, b], [addr, .i32 0], []⟩ rest env := by
  simp only [List.cons_append, List.nil_append]
  rw [read_slot (v := a) rfl, Wasm.exec_call_cons]
  simp only [captured]
  exact write_slot (v := addr) (updated := ⟨[a, b], [addr, .i32 0], [addr]⟩) rfl rfl

/-- Chained execution of a sequence of void-returning reference-count calls on
a captured closure address `addr`. -/
inductive CountRuns (m : Wasm.Module) (env : Wasm.HostEnv Host)
    (addr : Wasm.Value) (fuel : Nat) :
    List Nat → Wasm.Store Host → Wasm.Store Host → Prop
  /-- With no updates the store is unchanged. -/
  | nil (s : Wasm.Store Host) : CountRuns m env addr fuel [] s s
  /-- An update consumes the address and passes its new store to the remaining calls. -/
  | cons {j : Nat} {js : List Nat} {s s' last : Wasm.Store Host} :
      Wasm.run fuel m j s [addr] env = .Success [] s' →
      CountRuns m env addr fuel js s' last →
      CountRuns m env addr fuel (j :: js) s last

/-- Reference-count calls replay wherever the individual host runs agree. -/
theorem CountRuns.transfer {m m' : Wasm.Module} {env env' : Wasm.HostEnv Host}
    {addr : Wasm.Value} {f : Nat} {ids : List Nat} {s last : Wasm.Store Host}
    (runs : CountRuns m env addr f ids s last)
    (agree : ∀ j ∈ ids, ∀ st, Wasm.run f m j st [addr] env = Wasm.run f m' j st [addr] env') :
    CountRuns m' env' addr f ids s last := by
  induction runs with
  | nil => exact .nil _
  | cons step _ ih =>
    exact .cons ((agree _ List.mem_cons_self _).symm.trans step)
      (ih fun _ mem => agree _ (List.mem_cons_of_mem _ mem))

/-- Executing the lowered count tape `(ids.flatMap fun j => [.localGet 2, .call j])`
threads the store according to `CountRuns` while preserving the locals and empty
value stack for the continuation `rest`. -/
theorem exec_count_tape
    {m : Wasm.Module} {env : Wasm.HostEnv Host}
    {live last : Wasm.Store Host}
    {ids : List Nat} {f : Nat} {a b addr : Wasm.Value} {rest : Wasm.Program}
    (runs : CountRuns m env addr f ids live last) :
    Wasm.exec (f + 1) m live ⟨[a, b], [addr, .i32 0], []⟩
      ((ids.flatMap fun j => [Wasm.Instruction.localGet 2, .call j]) ++ rest) env =
      Wasm.exec (f + 1) m last ⟨[a, b], [addr, .i32 0], []⟩ rest env := by
  induction runs with
  | nil s =>
    simp only [List.flatMap_nil, List.nil_append]
  | cons hcall _ ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append]
    rw [read_slot (v := addr) rfl, Wasm.exec_call_cons]
    simp only [hcall]
    exact ih

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
