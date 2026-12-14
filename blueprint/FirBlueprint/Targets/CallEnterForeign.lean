import Fir.LeanIR.Interpreter

open Lean Lean.Compiler Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Exactly saturated non-empty invocation of an external declaration binds the
callee parameters and suspends at `.external` with the exact request, empty join
environment, and unchanged call frames. -/
theorem invokeDecl_exact_external
    {s : MachineState} {fn : Name} {d : LCNF.Decl .impure}
    {info : ExternAttrData} {args : Array Value}
    (found : s.program.findDecl? fn = some d)
    (ext : d.value = .extern info)
    (arity : args.size = d.params.size)
    (nonempty : args.isEmpty = false) :
    ∃ env,
      bindParams d.params args = .ok env ∧
      invokeDecl s fn args =
        .external
          { name := fn
            paramTypes := d.params.map (·.type)
            resultType := d.type
            args := args }
          { s with env, joins := [], frames := s.frames } := by
  have hnotlt : ¬ args.size < d.params.size := by omega
  have hcall : args.extract 0 d.params.size = args := by
    rw [← arity]
    simp
  have hextra : (args.extract d.params.size args.size).isEmpty = true := by
    rw [← arity]
    simp
  have hbind :
      bindParams d.params args =
        .ok ((d.params.toList.zip args.toList).foldl
          (fun env pair => bind env pair.fst.fvarId pair.snd) []) := by
    simp [bindParams, arity]
  refine ⟨(d.params.toList.zip args.toList).foldl
    (fun env pair => bind env pair.fst.fvarId pair.snd) [], hbind, ?_⟩
  unfold invokeDecl
  simp only [found, hnotlt, ↓reduceIte, hcall, hbind, hextra, nonempty, Bool.and_false,
    Bool.false_eq_true, ext]

/-- Executing a closure invocation whose target is an exactly saturated
non-empty foreign declaration with a succeeding host call steps directly to the
exact `resumeExternal` state and trace without assuming host purity. -/
theorem executeStep_invokeValue_exact_external
    {impl : ExternalImpl} {s : MachineState} {location : Location}
    {vs : Array Value} {rt' : RuntimeState} {fn : Name} {arity : Nat}
    {fixed : Array Value} {d : LCNF.Decl .impure} {info : ExternAttrData}
    {response : ExternalResponse}
    (control : s.control = .invokeValue (.object (.heap location)) vs)
    (take : takeClosureApplication s.runtime location = .ok (rt', fn, arity, fixed))
    (found : s.program.findDecl? fn = some d)
    (ext : d.value = .extern info)
    (saturated : (fixed ++ vs).size = d.params.size)
    (nonempty : (fixed ++ vs).isEmpty = false)
    (host :
      impl.call
        { name := fn
          paramTypes := d.params.map (·.type)
          resultType := d.type
          args := fixed ++ vs }
        rt' = .ok response) :
    ∃ env,
      let request : ExternalRequest :=
        { name := fn
          paramTypes := d.params.map (·.type)
          resultType := d.type
          args := fixed ++ vs }
      let waiting : MachineState :=
        { s with env, joins := [], frames := s.frames, runtime := rt' }
      bindParams d.params (fixed ++ vs) = .ok env ∧
      coreStep s = .external request waiting ∧
      executeStep impl s = .next (resumeExternal request waiting response) ∧
      resumeExternal request waiting response =
        { s with
          control := .yielded response.value
          env
          joins := []
          frames := s.frames
          runtime :=
            { rt' with
              heap := response.heap
              nextLocation := response.nextLocation
              world := response.world
              trace := rt'.trace.push
                { name := fn, args := fixed ++ vs, result := response.value } } } := by
  obtain ⟨env, hbind, hinv⟩ :=
    invokeDecl_exact_external (s := { s with runtime := rt' }) found ext saturated nonempty
  have hcore :
      coreStep s =
        .external
          { name := fn
            paramTypes := d.params.map (·.type)
            resultType := d.type
            args := fixed ++ vs }
          { s with env, joins := [], frames := s.frames, runtime := rt' } := by
    calc
      coreStep s = invokeClosure s (.object (.heap location)) vs := by
        unfold coreStep
        rw [control]
      _ = invokeDecl { s with runtime := rt' } fn (fixed ++ vs) := by
        simp only [invokeClosure, take]
      _ = _ := hinv
  refine ⟨env, hbind, hcore, ?_, rfl⟩
  unfold executeStep
  rw [hcore]
  dsimp only
  rw [host]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
