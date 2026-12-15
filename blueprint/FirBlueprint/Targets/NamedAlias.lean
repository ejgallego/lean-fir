import Fir.Wasm.WellFormed
import Fir.LeanIR.Interpreter

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

private def foldBind (init : Env) (ps : List (LCNF.Param .impure))
    (vs : List Value) : Env :=
  (ps.zip vs).foldl (fun env pair => bind env pair.fst.fvarId pair.snd) init

private theorem fvarId_name_ne_of_ne {a b : FVarId} (h : a ≠ b) :
    a.name ≠ b.name := by
  cases a
  cases b
  intro hname
  exact h (congrArg FVarId.mk hname)

private theorem lookup_foldBind_of_not_mem
    (init : Env) (ps : List (LCNF.Param .impure)) (vs : List Value)
    (f : FVarId) (hnot : f ∉ ps.map (·.fvarId)) :
    lookup (foldBind init ps vs) f = lookup init f := by
  induction ps generalizing init vs with
  | nil =>
      simp [foldBind]
  | cons p ps ih =>
      cases vs with
      | nil =>
          simp [foldBind]
      | cons v vs =>
          simp only [List.map_cons, List.mem_cons, not_or] at hnot
          have hstep : foldBind init (p :: ps) (v :: vs) =
              foldBind (bind init p.fvarId v) ps vs := rfl
          rw [hstep, ih (bind init p.fvarId v) vs hnot.2]
          have hne : p.fvarId.name ≠ f.name :=
            fvarId_name_ne_of_ne (Ne.symm hnot.1)
          simp [Fir.LeanIR.Impure.bind, lookup, hne]

private theorem lookup_foldBind_getElem
    (init : Env) (ps : List (LCNF.Param .impure)) (vs : List Value)
    (hlen : ps.length = vs.length)
    (hnodup : (ps.map (·.fvarId)).Nodup)
    (i : Nat) (hi : i < ps.length) :
    lookup (foldBind init ps vs) ps[i].fvarId = some (vs[i]'(hlen ▸ hi)) := by
  induction ps generalizing init vs i with
  | nil =>
      cases hi
  | cons p ps ih =>
      cases vs with
      | nil =>
          simp at hlen
      | cons v vs =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          simp only [List.map_cons, List.nodup_cons] at hnodup
          have hstep : foldBind init (p :: ps) (v :: vs) =
              foldBind (bind init p.fvarId v) ps vs := rfl
          rw [hstep]
          cases i with
          | zero =>
              simp only [List.getElem_cons_zero]
              rw [lookup_foldBind_of_not_mem (bind init p.fvarId v) ps vs
                p.fvarId hnodup.1]
              exact lookup_bind_self init p.fvarId v
          | succ j =>
              exact ih (bind init p.fvarId v) vs hlen hnodup.2 j
                (Nat.lt_of_succ_lt_succ hi)

/-- Successful parameter binding fixes the argument array's length to the
declaration's parameter arity. -/
theorem bindParams_size_eq
    {params : Array (LCNF.Param .impure)} {args : Array Value} {env : Env}
    (hbind : bindParams params args = .ok env) :
    args.size = params.size := by
  unfold bindParams at hbind
  split at hbind
  · rename_i h
    exact (beq_iff_eq.mp h).symm
  · cases hbind

/-- Exact positional argument readback for `bindParams` when the parameter
binders have distinct `FVarId`s. -/
theorem lookup_bindParams_getElem
    {params : Array (LCNF.Param .impure)} {args : Array Value} {env : Env}
    (hnodup : (params.map (·.fvarId)).toList.Nodup)
    (hbind : bindParams params args = .ok env)
    (i : Nat) (hi : i < params.size) :
    lookup env params[i].fvarId =
      some (args[i]'((bindParams_size_eq hbind).symm ▸ hi)) := by
  have hsize : params.size = args.size := (bindParams_size_eq hbind).symm
  have henv : env = foldBind [] params.toList args.toList := by
    unfold bindParams at hbind
    have hbeq : (params.size == args.size) = true := beq_iff_eq.mpr hsize
    rw [ite_eq_left hbeq] at hbind
    exact (Except.ok.inj hbind).symm
  have hlen : params.toList.length = args.toList.length := by
    simp only [Array.length_toList]
    exact hsize
  have hnodup' : (params.toList.map (·.fvarId)).Nodup := by
    rw [← Array.toList_map]
    exact hnodup
  have hres := lookup_foldBind_getElem [] params.toList args.toList hlen hnodup'
    i (by simp only [Array.length_toList]; exact hi)
  exact (congrArg (fun e => lookup e params[i].fvarId) henv).trans hres

/-- Every declaration found in a `WasmSupported` program has distinct
parameter `FVarId`s, derived from the impure-hygiene invariant carried by
`WasmSupported`. -/
theorem wasmSupported_decl_param_fvarIds_nodup
    {p : Fir.LeanIR.ImpureProgram} {name : Name} {d : LCNF.Decl .impure}
    (hsup : WasmSupported p) (hfind : p.findDecl? name = some d) :
    (d.params.map (·.fvarId)).toList.Nodup := by
  have hmem : d ∈ p.decls := by
    unfold Fir.LeanIR.Program.findDecl? at hfind
    exact Array.mem_of_find?_eq_some hfind
  have hhyg : Fir.LeanIR.ImpureHygiene.declHygienic d = true :=
    (Array.all_eq_true'.mp hsup.impureHygienic) d hmem
  have hbinders := Fir.LeanIR.ImpureHygiene.declHygienic_binderNamesUnique hhyg
  have hparams :
      Fir.LeanIR.ImpureHygiene.BinderNamesUnique
        (Fir.LeanIR.ImpureHygiene.paramIds d.params) := by
    unfold Fir.LeanIR.ImpureHygiene.declBinders at hbinders
    cases hval : d.value with
    | extern _ =>
        rw [hval] at hbinders
        exact hbinders
    | code _ =>
        rw [hval] at hbinders
        exact hbinders.left_of_append
  have hnodup : (Fir.LeanIR.ImpureHygiene.paramIds d.params).Nodup :=
    hparams.imp fun hne heq => hne (congrArg FVarId.name heq)
  rw [Array.toList_map]
  exact hnodup

/-- Exact positional argument readback for any declaration in a `WasmSupported`
program. -/
theorem lookup_bindParams_of_wasmSupported
    {p : Fir.LeanIR.ImpureProgram} {name : Name} {d : LCNF.Decl .impure}
    {args : Array Value} {env : Env}
    (hsup : WasmSupported p) (hfind : p.findDecl? name = some d)
    (hbind : bindParams d.params args = .ok env)
    (i : Nat) (hi : i < d.params.size) :
    lookup env d.params[i].fvarId =
      some (args[i]'((bindParams_size_eq hbind).symm ▸ hi)) :=
  lookup_bindParams_getElem (wasmSupported_decl_param_fvarIds_nodup hsup hfind)
    hbind i hi

/-- Under distinct parameter `FVarId`s, `bindParams` is injective on argument
arrays (in fact determined up to lookup-equivalence of the resulting
environment). -/
theorem bindParams_args_injective
    {params : Array (LCNF.Param .impure)} {args₁ args₂ : Array Value}
    {env : Env}
    (hnodup : (params.map (·.fvarId)).toList.Nodup)
    (hbind₁ : bindParams params args₁ = .ok env)
    (hbind₂ : bindParams params args₂ = .ok env) :
    args₁ = args₂ := by
  have hs₁ : args₁.size = params.size := bindParams_size_eq hbind₁
  have hs₂ : args₂.size = params.size := bindParams_size_eq hbind₂
  apply Array.ext (hs₁.trans hs₂.symm)
  intro i h₁ _
  have hp : i < params.size := hs₁ ▸ h₁
  have hl₁ := lookup_bindParams_getElem hnodup hbind₁ i hp
  have hl₂ := lookup_bindParams_getElem hnodup hbind₂ i hp
  exact Option.some.inj (hl₁.symm.trans hl₂)

/-- Injectivity of `bindParams` on argument arrays for any declaration in a
`WasmSupported` program. -/
theorem bindParams_args_injective_of_wasmSupported
    {p : Fir.LeanIR.ImpureProgram} {name : Name} {d : LCNF.Decl .impure}
    {args₁ args₂ : Array Value} {env : Env}
    (hsup : WasmSupported p) (hfind : p.findDecl? name = some d)
    (hbind₁ : bindParams d.params args₁ = .ok env)
    (hbind₂ : bindParams d.params args₂ = .ok env) :
    args₁ = args₂ :=
  bindParams_args_injective (wasmSupported_decl_param_fvarIds_nodup hsup hfind)
    hbind₁ hbind₂

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
