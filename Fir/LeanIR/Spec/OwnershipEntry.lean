import Fir.LeanIR.Spec.OwnershipCall

/-! At a nullary entry there is no caller to consume the cached value.
A cache hit needs permanence for observation. A miss checks the entire
initializer body and its subsequent persistence walk. -/
namespace Fir.LeanIR.Spec.RC
open Lean Lean.Compiler
variable {a : WordSize} {m : Module} {f : Name} {d : Decl} {t : ImpureType}
  {k : Code} {base : List Location} {rt : Runtime a} {ps : Array Param}
  {tier clo lax : Bool} {R : Assumptions a tier clo lax} {J : Sites}

def Target {a : WordSize} {tier clo lax : Bool} (R : Assumptions a tier clo lax) (m : Module) (f : Name) (ps : Array Param) : Prop :=
  ∀ {base : List Location} (xs : Array (Value a)) rt, Inputs ps.toList xs.toList →
    (∀ i ∈ (actuals ps.toList xs.toList {owned := base}).borrowed, i ∈ base) →
    Ready R m base ⟨.call f xs,[],rt⟩ (cut [])

theorem Enters.target (call : Enters R m f ps t) : Target R m f ps := by
  intro base xs rt inputs back
  exact call (hold := []) ⟨rfl,fun _ => rfl,by simp [locals]⟩ (fun v rt _ => finish v rt) xs rt inputs back

private theorem persist {frame : Frame a} (plan : GroundFrame m rt f frame) :
    Returns R m base [frame] [] (a := a) t := by
  intro v out _
  apply ready
  intro _ p
  cases plan with
  | ground =>
    refine ⟨cut [],.ground .ground,?_⟩
    intro o _ next e
    simp only [step,advance] at e
    cases act : persistAt out.heap.size out.heap v with
    | error fault => rw [act] at e; cases fault <;> contradiction
    | ok h => rw [act] at e; cases e; exact finish _ _
  | load =>
    refine ⟨cut [],.ground .cache,?_⟩
    intro o _ next e
    simp only [step,advance] at e
    cases act : cache out f v with
    | error fault => rw [act] at e; cases fault <;> contradiction
    | ok r => rw [act] at e; cases e; exact finish _ _

private theorem cold {frame : Frame a} (found : m.program.findDecl? f = some d)
    (empty : d.params = #[]) (ty : ImpureType.ofExpr? d.type = some t)
    (body : d.value = .code k) (proof : Body R m t [] k)
    (plan : GroundFrame m rt f frame) :
    Ready R m base ⟨.call f #[],[],rt⟩ (cut []) := by
  apply ready
  intro _ p
  refine ⟨cut [],.ground (.enter found empty ty body plan),?_⟩
  intro o _ next e
  rw [step,plan.enter found empty ty body] at e
  cases e
  have stack : Stack m base [frame] ([] : Locals a) :=
    ⟨by cases plan <;> rfl,by cases plan <;> intro <;> rfl,by simp [locals]⟩
  exact proof stack (persist plan) rt {result := some t} [] .nil rfl rfl .nil

theorem constant (found : m.program.findDecl? f = some d) (empty : d.params = #[])
    (ty : ImpureType.ofExpr? d.type = some t) (body : d.value = .code k)
    (proof : Body R m t [] k)
    (kind : (m.metaOf f).initClass = .simpleGround ∨
      (m.metaOf f).initClass = .closedLazy ∧ (m.metaOf f).eager = false) :
    Target R m f d.params := by
  intro base xs rt inputs _
  have len := inputs.length
  rw [empty] at len
  have nil : xs = #[] := by simpa using len.symm
  subst xs
  rcases kind with ground | ⟨lazyClass,eager⟩
  · exact cold found empty ty body proof (.ground ground)
  cases cached : rt.globals.lookup f with
  | none => exact cold found empty ty body proof (.load lazyClass eager cached)
  | some v =>
    apply ready
    intro _ p
    refine ⟨cut [],.ground (.hit found empty ty body lazyClass cached),?_⟩
    intro o _ next e
    rw [step,ground_hit found empty ty lazyClass cached] at e
    cases e; exact finish _ _

end Fir.LeanIR.Spec.RC
