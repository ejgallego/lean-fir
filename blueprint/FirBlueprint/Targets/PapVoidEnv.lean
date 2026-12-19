import Fir.Wasm.Lower
import Fir.LeanIR.Runtime

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

open Lean.Compiler
open Fir.Wasm
open Fir.LeanIR.Impure

/-- Replace arguments at `void` (`checkedAbiKind? = .ok none`) parameter positions
with `.erased`, leaving all other arguments unchanged. -/
def normalizePapArgs (ps : List (LCNF.Param .impure)) (args : List (LCNF.Arg .impure)) :
    List (LCNF.Arg .impure) :=
  (ps.zip args).map fun (p, a) =>
    match checkedAbiKind? p.type with
    | .ok none => .erased
    | _ => a

theorem normalizePapArgs_length
    (ps : List (LCNF.Param .impure)) (args : List (LCNF.Arg .impure)) :
    (normalizePapArgs ps args).length = min ps.length args.length := by
  simp [normalizePapArgs]

/-- A read of a fixed row is unchanged by void normalization if it
already agrees with reading an erased literal at each void slot. -/
theorem mapM_normalizePapArgs {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (read : LCNF.Arg .impure → m α)
    {ps : List (LCNF.Param .impure)} {args : List (LCNF.Arg .impure)}
    (len : ps.length = args.length)
    (same : ∀ pair ∈ ps.zip args, checkedAbiKind? pair.1.type = .ok none →
      read pair.2 = read .erased) :
    (normalizePapArgs ps args).mapM read = args.mapM read := by
  have eq : (normalizePapArgs ps args).map read = ((ps.zip args).map Prod.snd).map read := by
    rw [normalizePapArgs, List.map_map, List.map_map]
    apply List.map_congr_left
    intro pair mem
    simp only [Function.comp_apply]
    split
    · exact (same pair mem (by assumption)).symm
    · rfl
  rw [List.map_snd_zip (Nat.le_of_eq len.symm)] at eq
  simpa only [List.mapM_map, Function.id_comp] using
    congrArg (List.mapM (m := m) (id (α := m α))) eq

/-- Normalizing arguments at `void` parameter positions to `.erased` preserves
argument evaluation whenever the original arguments at those positions already
evaluate to `.erased`. -/
theorem papVoid_eval_normalize
    (env : Env)
    (ps : List (LCNF.Param .impure)) (args : List (LCNF.Arg .impure))
    (hLen : ps.length = args.length)
    (hVoid : ∀ pair ∈ ps.zip args,
      checkedAbiKind? pair.1.type = .ok none → evalArg env pair.2 = .ok .erased) :
    evalArgs env (normalizePapArgs ps args).toArray = evalArgs env args.toArray := by
  simp only [evalArgs, List.mapM_toArray]
  rw [mapM_normalizePapArgs (evalArg env) hLen hVoid]

/-- After `normalizePapArgs`, every parameter whose ABI kind is `void` is paired
with `.erased`. -/
theorem papVoid_normalize_erased
    (ps : List (LCNF.Param .impure)) (args : List (LCNF.Arg .impure)) :
    ∀ pair ∈ ps.zip (normalizePapArgs ps args),
      checkedAbiKind? pair.1.type = .ok none → pair.2 = .erased := by
  induction ps generalizing args with
  | nil =>
      intro pair hMem
      simp at hMem
  | cons p ps ih =>
      cases args with
      | nil =>
          intro pair hMem
          simp [normalizePapArgs] at hMem
      | cons a args =>
          intro pair hMem hAbi
          simp only [normalizePapArgs, List.zip_cons_cons, List.map_cons, List.mem_cons] at hMem
          rcases hMem with rfl | hTail
          · simp [hAbi]
          · exact ih args pair hTail hAbi

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
