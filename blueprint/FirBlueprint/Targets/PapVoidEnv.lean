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

private theorem mapM_evalArg_normalizePapArgs
    (env : Env)
    (ps : List (LCNF.Param .impure)) (args : List (LCNF.Arg .impure))
    (hLen : ps.length = args.length)
    (hVoid : ∀ pair ∈ ps.zip args,
      checkedAbiKind? pair.1.type = .ok none → evalArg env pair.2 = .ok .erased) :
    (normalizePapArgs ps args).mapM (evalArg env) = args.mapM (evalArg env) := by
  induction ps generalizing args with
  | nil =>
      cases args with
      | nil => rfl
      | cons _ _ => simp at hLen
  | cons p ps ih =>
      cases args with
      | nil => simp at hLen
      | cons a args =>
          simp only [List.length_cons, Nat.succ.injEq] at hLen
          have hHead :
              evalArg env (match checkedAbiKind? p.type with | .ok none => .erased | _ => a) =
                evalArg env a := by
            cases hAbi : checkedAbiKind? p.type with
            | error _ => rfl
            | ok kind? =>
                cases kind? with
                | none =>
                    have hEval : evalArg env a = .ok .erased := hVoid (p, a) (by simp) hAbi
                    exact hEval.symm
                | some _ => rfl
          have hTail :
              (normalizePapArgs ps args).mapM (evalArg env) = args.mapM (evalArg env) := by
            apply ih args hLen
            intro pair hMem hAbi
            exact hVoid pair (List.mem_cons_of_mem (p, a) hMem) hAbi
          simp only [normalizePapArgs, List.zip_cons_cons, List.map_cons, List.mapM_cons]
          change
            (evalArg env (match checkedAbiKind? p.type with | .ok none => .erased | _ => a) >>=
              fun hd => (normalizePapArgs ps args).mapM (evalArg env) >>= fun tl => pure (hd :: tl)) =
            (evalArg env a >>= fun hd => args.mapM (evalArg env) >>= fun tl => pure (hd :: tl))
          rw [hHead, hTail]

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
  rw [mapM_evalArg_normalizePapArgs env ps args hLen hVoid]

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
