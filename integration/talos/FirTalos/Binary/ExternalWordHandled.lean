module

public import FirTalos.Binary.ExternalWordReply
public import FirTalos.Binary.ExternalWordTable

/-!
# Total replies for well-typed word declarations

A finite statement about the source declarations suffices for every
request, independently of the source oracle, input and execution time.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalWords

open Lean (Name)
open Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.Linking FirTalos.HostedSteps

/-- Static evidence for each external declaration. A row fixes both the
primitive table lookup and the types used to decode its arguments. -/
def WordDeclarations (m : Spec.Module) : Prop :=
  ∀ n d, m.program.findDecl? n = some d → ∀ attr, d.value = .extern attr →
    Spec.isPanicCore n attr = false ∧
    ∃ ts r, WordRow n ts r ∧
      d.params.toList.map (fun p => ImpureType.ofExpr? p.type) =
        ts.map (fun t => some (.scalar t)) ∧
      ImpureType.ofExpr? d.type = some (.scalar r)

theorem WordDeclarations.dispatch {m : Spec.Module} {entry : Name}
    (typed : WordDeclarations m) (accepted : Accepted m entry)
    {n : Name} {args : Array (Spec.Value .bits32)} {q : Spec.Request .bits32}
    (dispatch : Spec.Dispatched m n args q) :
    q.wellFormed m ∧ (∀ v ∈ q.args, ∃ x, v = .scalar x) ∧
      ∃ x : Spec.ScalarValue .bits32, q.result = .scalar x.type ∧
        ∀ heap world, scalarPrimitives.meaning q heap world = .ok (.scalar x) heap world := by
  have ordinary : Spec.isPanicCore q.name q.attr = false := by
    obtain ⟨eq, d, found, external, _⟩ := dispatch
    rw [eq]
    exact (typed n d found q.attr external).1
  have wf := dispatched_wellFormed_of_accepted accepted dispatch ordinary
  refine ⟨wf, ?_⟩
  obtain ⟨_, d, found, external, params, result, _, mode, env, bound⟩ := wf
  obtain ⟨_, ts, r, row, tags, ret⟩ := typed q.name d found q.attr external
  have owned : q.resultMode = .owned :=
    mode.symm.trans (((Spec.checkModule_sound (accepted_start accepted).1).mode found).trans
      row.owned)
  have resultEq := Option.some.inj (result.symm.trans ret)
  obtain ⟨argsScalar, x, tag, reply⟩ := row.scalars (q := q)
    (by rw [params]; exact tags) resultEq owned bound
  exact ⟨argsScalar, x, tag.symm ▸ resultEq, reply⟩

theorem WordDeclarations.handled {m : Spec.Module} {entry : Name}
    (typed : WordDeclarations m) (accepted : Accepted m entry)
    (src : Spec.ExternalOracle .bits32) (input : SourceInput) :
    ScalarHandled m src entry input := by
  intro _ st _ n args _ q dispatch
  obtain ⟨wf, _, x, _, reply⟩ := typed.dispatch accepted dispatch
  exact ⟨wf.1, _, _, _, _, reply st.rt.heap st.rt.world⟩

end FirTalos.Binary.ExternalWords
