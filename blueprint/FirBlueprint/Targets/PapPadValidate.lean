import FirBlueprint.Targets.PapResumeFiltered

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

private theorem list_foldlM_unit_ok {α ε : Type} (f : α → Except ε Unit) :
    ∀ (xs : List α), (∀ a ∈ xs, f a = .ok ()) →
      xs.foldlM (fun (_ : Unit) a => f a) () = .ok ()
  | [], _ => rfl
  | a :: rest, h => by
      have ha : f a = .ok () := h a List.mem_cons_self
      simp only [List.foldlM_cons, ha, Bind.bind, Except.bind]
      exact list_foldlM_unit_ok f rest (fun b hb => h b (List.mem_cons_of_mem a hb))

private theorem array_forM_unit_ok {α ε : Type} (xs : Array α) (f : α → Except ε Unit)
    (h : ∀ a ∈ xs, f a = .ok ()) :
    xs.forM f = .ok () := by
  change xs.foldlM (fun _ a => f a) () = .ok ()
  rw [← Array.foldlM_toList]
  exact list_foldlM_unit_ok f xs.toList (fun a ha => h a (Array.mem_toList_iff.mp ha))

/-- Any `WasmSupported` impure program passes executable `validateSupported`. -/
theorem validateSupported_of_wasmSupported (prog : ImpureProgram)
    (hSupported : WasmSupported prog) :
    validateSupported prog = .ok () := by
  unfold WasmSupported supportedProgram at hSupported
  simp only [Bool.and_eq_true] at hSupported
  rcases hSupported with ⟨⟨hDecls, _⟩, hReuse⟩
  unfold validateSupported
  apply array_forM_unit_ok
  intro d hMem
  have hdSup : supportedDecl prog d = true := (Array.all_eq_true'.mp hDecls) d hMem
  unfold validateSupportedDecl
  cases hVal : d.value with
  | extern _ =>
      simp only [hdSup, ↓reduceIte]
      rfl
  | code code =>
      have hdReuse : reuseCapacitySafeCode [] code = true :=
        reuseCapacitySafeProgram_code prog d code hReuse hMem hVal
      simp only [hdSup, hdReuse, Bool.and_self, ↓reduceIte]
      rfl

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
