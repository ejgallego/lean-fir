import Fir.LeanIR.Spec.Host
import Fir.LeanIR.Spec.Execution

/-! Source soundness for an annotated run. A guide chooses the roles at
each cut and checks only the local instruction rules there. Ownership of
all later heaps and exclusion of undefined behavior follow by induction.
Producing such a guide for arbitrary captured programs remains separate. -/
namespace Fir.LeanIR.Spec
open Lean
variable {a : WordSize} {m : Module} {policy : ExclusivityPolicy a}
  {oracle : ExternalOracle a} {st next : State a} {b : Outcome a}

structure Cut (a : WordSize) where
  vars : Locals a
  slots : OpenSlots := noSlots

inductive Instruction (m : Module) : State a → Cut a → Cut a → Prop where
  | data {rt sc fr γ δ k} : DataRule m rt fr sc γ δ k →
      Instruction m ⟨.code sc k,fr,rt⟩ ⟨γ,noSlots⟩ ⟨δ,noSlots⟩
  | control {rt ctrl fr γ δ o} : ControlRule m rt γ δ o ctrl fr →
      Instruction m ⟨ctrl,fr,rt⟩ ⟨γ,o⟩ ⟨δ,o⟩
  | host {rt fr γ} (q : Request a) : HostRule m q →
      Instruction m ⟨.call q.name q.args,fr,rt⟩ ⟨γ,noSlots⟩ ⟨γ,noSlots⟩
  | finish {v mode rt γ δ} :
      Instruction m ⟨.ret v mode,[],rt⟩ ⟨γ,noSlots⟩ ⟨δ,noSlots⟩

theorem Instruction.progress {src dst : Cut a} (rule : Instruction m st src dst)
    (wf : m.WF a) (adm : ExternalOracle.Admissible m oracle)
    (pre : Owned m st src.vars src.slots) :
    Progress m policy oracle st src.vars dst.vars src.slots dst.slots := by
  cases rule with
  | data r => exact r.progress wf adm pre
  | control r => exact r.progress wf adm pre
  | host q r => exact r.progress wf adm pre
  | finish => exact final_progress pre

/-- A proof annotation, not a replacement execution relation. Only the
initial cut requires an ownership proof. Every instruction sees the exact
annotation produced by its predecessor, including on infinite paths. -/
structure Guided (m : Module) (policy : ExclusivityPolicy a) (oracle : ExternalOracle a)
    (st : State a) (guide : Nat → Cut a) : Prop where
  initial : Owned m st (guide 0).vars (guide 0).slots
  check : ∀ n s, atTime m policy oracle st n = .inr s →
    Instruction m s (guide n) (guide (n+1))

variable {guide : Nat → Cut a}

theorem Guided.owned (typed : Guided m policy oracle st guide) (wf : m.WF a)
    (adm : ExternalOracle.Admissible m oracle) {n : Nat}
    (atN : atTime m policy oracle st n = .inr next) :
    Owned m next (guide n).vars (guide n).slots := by
  induction n generalizing next with
  | zero => rw [atTime] at atN; cases atN; exact typed.initial
  | succ n ih =>
    rw [atTime] at atN
    cases eq : atTime m policy oracle st n with
    | inl => rw [eq] at atN; contradiction
    | inr s =>
      rw [eq] at atN
      change step m policy oracle s = .inr next at atN
      cases (typed.check n s eq).progress (policy := policy) wf adm (ih eq) with
      | done act => rw [act] at atN; contradiction
      | more act _ ok => rw [act] at atN; cases atN; exact ok

theorem Guided.stepUse (typed : Guided m policy oracle st guide) (wf : m.WF a)
    (adm : ExternalOracle.Admissible m oracle) {n : Nat} {s : State a}
    (atN : atTime m policy oracle st n = .inr s) (run : step m policy oracle s = .inr next) :
    StepUse m s next (guide n).slots (guide (n+1)).slots
      (locals (guide n).vars) (locals (guide (n+1)).vars) := by
  cases (typed.check n s atN).progress (policy := policy) wf adm (typed.owned wf adm atN) with
  | done e => rw [e] at run; contradiction
  | more e use => rw [e] at run; cases run; exact use

theorem Guided.safe (typed : Guided m policy oracle st guide) (wf : m.WF a)
    (adm : ExternalOracle.Admissible m oracle) (run : Runs m policy oracle st b) :
    Fir.Compiler.Behavior.isSafe b := by
  cases run with
  | reactive | silent => trivial
  | @finite n b stop =>
    induction n with
    | zero => rw [atTime] at stop; contradiction
    | succ n ih =>
      rw [atTime] at stop
      cases eq : atTime m policy oracle st n with
      | inl => rw [eq] at stop; cases stop; exact ih eq
      | inr s =>
        rw [eq] at stop
        change step m policy oracle s = .inl b at stop
        have ok := typed.owned wf adm eq
        cases (typed.check n s eq).progress (policy := policy) wf adm ok with
        | done e safe => rw [e] at stop; cases stop; exact safe
        | more e => rw [e] at stop; contradiction

theorem public_safe {initial : Nat} (safe : Fir.Compiler.Behavior.isSafe b) :
    Fir.Compiler.Behavior.isSafe (publicBehavior m initial b) := by
  cases b <;> simp only [publicBehavior] <;> try exact safe
  split <;> trivial

theorem executes_safe {entry : Name} {args : Array (Value a)} {rt : Runtime a}
    (wf : m.WF a) (adm : ExternalOracle.Admissible m oracle)
    (typed : Guided m policy oracle (start m entry args rt) guide)
    (run : Executes m policy oracle entry args rt b) : Fir.Compiler.Behavior.isSafe b := by
  obtain ⟨_,raw,path,rfl⟩ := run
  exact public_safe (typed.safe wf adm path)

/-- A local rule for proving a whole family of executions at once. The
invariant may describe control, variables, and data. It must select an
instruction before the oracle replies. It may depend on the policy,
which decides the flag bound by isShared, and need only
re-establish itself on continuing transitions. Terminal safety, StepUse
and preservation of ownership are conclusions of the rules. -/
def WellOwned (m : Module) (inv : State a → Cut a → Prop) : Prop :=
  ∀ s src, inv s src → Owned m s src.vars src.slots →
    ∀ p : ExclusivityPolicy a, ∃ dst, Instruction m s src dst ∧
      ∀ o : ExternalOracle a, ExternalOracle.Admissible m o →
        ∀ next, step m p o s = .inr next → inv next dst

variable {inv : State a → Cut a → Prop} {src : Cut a}

theorem WellOwned.guided (rules : WellOwned m inv)
    (wf : m.WF a) (adm : ExternalOracle.Admissible m oracle)
    (entry : inv st src) (init : Owned m st src.vars src.slots)
    (policy : ExclusivityPolicy a) :
    ∃ g, g 0 = src ∧ Guided m policy oracle st g := by
  let valid := fun n (c : Cut a) => ∀ s, atTime m policy oracle st n = .inr s →
    inv s c ∧ Owned m s c.vars c.slots
  have zero : valid 0 src := by
    intro s e; rw [atTime] at e; cases e; exact ⟨entry,init⟩
  have extend (n : Nat) (c : {c // valid n c}) :
      ∃ d : {d // valid (n+1) d}, ∀ s, atTime m policy oracle st n = .inr s →
        Instruction m s c.val d.val := by
    cases atN : atTime m policy oracle st n with
    | inl b =>
      refine ⟨⟨src,?_⟩,by intros; contradiction⟩
      intro s e; rw [atTime,atN] at e; contradiction
    | inr s =>
      obtain ⟨live,pre⟩ := c.property s atN
      obtain ⟨dst,rule,closed⟩ := rules s c.val live pre policy
      refine ⟨⟨dst,?_⟩,fun t e => by cases e; exact rule⟩
      intro t e
      rw [atTime,atN] at e
      change step m policy oracle s = .inr t at e
      refine ⟨closed oracle adm t e,?_⟩
      cases rule.progress (policy := policy) wf adm pre with
      | done act => rw [act] at e; contradiction
      | more act _ ok => rw [act] at e; cases e; exact ok
  let seq : ∀ n, {c // valid n c} := Nat.rec (motive := fun n => {c // valid n c})
    ⟨src,zero⟩ (fun n c => (extend n c).choose)
  exact ⟨fun n => (seq n).val,rfl,init,fun n => (extend n (seq n)).choose_spec⟩

theorem WellOwned.safe {entry : Name} {args : Array (Value a)} {rt : Runtime a}
    (rules : WellOwned m inv) (wf : m.WF a) (adm : ExternalOracle.Admissible m oracle)
    (beginAt : inv (start m entry args rt) src)
    (init : Owned m (start m entry args rt) src.vars src.slots)
    (run : Executes m policy oracle entry args rt b) : Fir.Compiler.Behavior.isSafe b := by
  obtain ⟨_,_,typed⟩ := rules.guided wf adm beginAt init policy
  exact executes_safe wf adm typed run

end Fir.LeanIR.Spec
