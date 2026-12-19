namespace FirBlueprint.Targets

/-- Separate the two successful computations in a monadic bind. -/
theorem exceptBindOk {ε α β : Type} {step : Except ε α}
    {next : α → Except ε β} {result : β} (ok : step >>= next = .ok result) :
    ∃ value, step = .ok value ∧ next value = .ok result := by
  cases step with
  | error _ => cases ok
  | ok value => exact ⟨value, rfl, ok⟩

end FirBlueprint.Targets
