import FirBlueprint.Targets.PapFuelStore
import FirTalos.ConcreteStructuredSimulation

/-!
# Fuel-invariant execution of closure argument-assembly prefixes

A compiled closure argument-assembly prefix consists solely of `.const 0`,
`.localGet j`, and imported calls `.call j` (`j < m.imports.length`).
In Talos's `Wasm.exec`, none of these instructions inspect or decrement fuel
once positive fuel `f + 1` is available. Consequently, any finite-fuel
fallthrough witnessed by `ClosureArgumentAssembly.structuredExecutes` holds at
every positive fuel `f + 1` and commutes with any continuation `rest`.
-/

open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

private theorem execOne_succ_eq_of_argRead
    {α : Type} {m : Wasm.Module} {host : Wasm.HostEnv α}
    {st : Wasm.Store α} {s : Wasm.Locals} {i : Wasm.Instruction}
    (hRead : i = .const 0 ∨ (∃ j, i = .localGet j) ∨
      ∃ j, i = .call j ∧ j < m.imports.length)
    (f₁ f₂ : Nat) :
    Wasm.execOne (f₁ + 1) m st s i host =
      Wasm.execOne (f₂ + 1) m st s i host := by
  rcases hRead with rfl | ⟨j, rfl⟩ | ⟨j, rfl, hLt⟩
  · simp only [Wasm.execOne.eq_def]
  · simp only [Wasm.execOne.eq_def]
  · have hImp : m.imports[j]? = some m.imports[j] := List.getElem?_eq_getElem hLt
    simp only [Wasm.execOne.eq_def, Wasm.run, hImp]

/-- Any fallthrough of a program composed purely of `.const 0`, `.localGet j`,
and imported `.call j` (`j < m.imports.length`) holds identically at every
positive fuel `f + 1`. -/
theorem exec_succ_fallthrough_of_argReads
    {α : Type} {m : Wasm.Module} {host : Wasm.HostEnv α}
    {fuel f : Nat} {st st' : Wasm.Store α} {s s' : Wasm.Locals}
    {code : Wasm.Program}
    (hShape : ∀ i ∈ code, i = .const 0 ∨ (∃ j, i = .localGet j) ∨
      ∃ j, i = .call j ∧ j < m.imports.length)
    (hExec : Wasm.exec fuel m st s code host = .Fallthrough st' s') :
    Wasm.exec (f + 1) m st s code host = .Fallthrough st' s' := by
  induction code generalizing st s with
  | nil =>
      simp only [Wasm.exec] at hExec ⊢
      exact hExec
  | cons i is ih =>
      have hHead := hShape i List.mem_cons_self
      have hTail : ∀ x ∈ is, x = .const 0 ∨ (∃ j, x = .localGet j) ∨
          ∃ j, x = .call j ∧ j < m.imports.length :=
        fun x hx => hShape x (List.mem_cons_of_mem i hx)
      cases fuel with
      | zero =>
          rcases hHead with rfl | ⟨j, rfl⟩ | ⟨j, rfl, _⟩ <;>
            simp only [Wasm.exec, Wasm.execOne.eq_def] at hExec <;>
            cases hExec
      | succ k =>
          simp only [Wasm.exec] at hExec ⊢
          rw [execOne_succ_eq_of_argRead hHead f k]
          cases hOne : Wasm.execOne (k + 1) m st s i host with
          | Fallthrough st₁ s₁ =>
              simp only [hOne] at hExec
              exact ih hTail hExec
          | Break _ _ _ => simp only [hOne] at hExec; cases hExec
          | Return _ _ => simp only [hOne] at hExec; cases hExec
          | Trap _ _ => simp only [hOne] at hExec; cases hExec
          | Invalid _ => simp only [hOne] at hExec; cases hExec
          | OutOfFuel => simp only [hOne] at hExec; cases hExec
          | ReturnCall _ _ _ => simp only [hOne] at hExec; cases hExec
          | Throwing _ _ _ _ => simp only [hOne] at hExec; cases hExec

/-- Executing an argument-assembly prefix before any continuation `rest` at
any positive fuel `f + 1` pushes `args.reverse` onto an arbitrary initial
operand stack `tail` without modifying the store. -/
theorem exec_closureArgumentAssembly_withValues_append
    {m : Wasm.Module} {host : Wasm.HostEnv Host}
    {code rest : Wasm.Program} {args tail : List Wasm.Value}
    {start : Wasm.Store Host} {locals : Wasm.Locals} {f : Nat}
    (hAsm : ClosureArgumentAssembly m host code args start locals)
    (hShape : ∀ i ∈ code, i = .const 0 ∨ (∃ j, i = .localGet j) ∨
      ∃ j, i = .call j ∧ j < m.imports.length) :
    Wasm.exec (f + 1) m start { locals with values := tail } (code ++ rest) host =
      Wasm.exec (f + 1) m start
        { locals with values := args.reverse ++ tail } rest host := by
  obtain ⟨fuel, hExec⟩ := hAsm.structuredExecutes (tail := tail)
  have hPos : Wasm.exec (f + 1) m start { locals with values := tail } code host =
      .Fallthrough start { locals with values := args.reverse ++ tail } :=
    exec_succ_fallthrough_of_argReads hShape hExec
  rw [exec_append, hPos]

/-- Executing an argument-assembly prefix before any continuation `rest` at
any positive fuel `f + 1` pushes `args.reverse` onto `locals.values` without
modifying the store. -/
theorem exec_closureArgumentAssembly_append
    {m : Wasm.Module} {host : Wasm.HostEnv Host}
    {code rest : Wasm.Program} {args : List Wasm.Value}
    {start : Wasm.Store Host} {locals : Wasm.Locals} {f : Nat}
    (hAsm : ClosureArgumentAssembly m host code args start locals)
    (hShape : ∀ i ∈ code, i = .const 0 ∨ (∃ j, i = .localGet j) ∨
      ∃ j, i = .call j ∧ j < m.imports.length) :
    Wasm.exec (f + 1) m start locals (code ++ rest) host =
      Wasm.exec (f + 1) m start
        { locals with values := args.reverse ++ locals.values } rest host := by
  have hLoc : ({ locals with values := locals.values } : Wasm.Locals) = locals := by
    cases locals
    rfl
  simpa only [hLoc] using
    exec_closureArgumentAssembly_withValues_append (rest := rest)
      (tail := locals.values) (f := f) hAsm hShape

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
