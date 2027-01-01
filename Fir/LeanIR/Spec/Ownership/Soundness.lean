module

public import Fir.LeanIR.Spec.Proofs.Ground
public import Fir.LeanIR.Spec.Proofs.Host
public import Fir.LeanIR.Spec.Proofs.OpenStep
public import Fir.LeanIR.Spec.Proofs.Execution

/-! Source soundness for an annotated run. A guide chooses the roles at
each cut and checks only the local instruction rules there. Ownership of
all later heaps and exclusion of undefined behavior follow by induction.
OwnershipCheck constructs such a guide for each accepted entry. -/

@[expose] public section
namespace Fir.LeanIR.Spec
open Lean
variable {a : WordSize} {base : List Location} {m : Module} {policy : ExclusivityPolicy a}
  {oracle : ExternalOracle a} {st next : State a} {b : Outcome a}

structure Cut (a : WordSize) where
  vars : Locals a
  slots : OpenSlots := noSlots

inductive Instruction (m : Module) (base : List Location) : State a → Cut a → Cut a → Prop where
  | data {rt sc fr γ δ k} : DataRule m base rt fr sc γ δ k →
      Instruction m base ⟨.code sc k,fr,rt⟩ ⟨γ,noSlots⟩ ⟨δ,noSlots⟩
  /-- A data step while the frames below have open objects. -/
  | framed {rt sc fr γ δ k o} : DataRule m base rt fr sc γ δ k →
      Framed rt.heap o (codeRoots m fr δ base) →
      Instruction m base ⟨.code sc k,fr,rt⟩ ⟨γ,o⟩ ⟨δ,o⟩
  /-- A projection while the frames below have open objects. -/
  | framedProject {rt sc fr γ δ k o} {d : Lean.Compiler.LCNF.LetDecl .impure} {idx : Nat} {x : Lean.FVarId} :
      d.value = .oproj idx x → (∀ i, Operand γ sc x (.object (.heap i)) → Closed o i) →
      DataRule m base rt fr sc γ δ (.let d k) → (∀ i ∈ (codeRoots m fr δ base).borrowed, Closed o i) →
      Instruction m base ⟨.code sc (.let d k),fr,rt⟩ ⟨γ,o⟩ ⟨δ,o⟩
  | framedRetain {rt sc fr γ δ x n k check o} {v : Value a} :
      Operand γ sc x v → v.matchesType .tobject → 0 < n → (check || v.loc?.isSome) →
      Destination m base rt.heap sc fr δ →
      (codeRoots m fr δ base).owned.Perm (tokens v n ++ (codeRoots m fr γ base).owned) →
      (∀ i, (∃ j, o i j) → v.loc? ≠ some i) →
      (∀ i ∈ (codeRoots m fr δ base).borrowed, i ∈ (codeRoots m fr γ base).borrowed) →
      Instruction m base ⟨.code sc (.inc x n check false k),fr,rt⟩ ⟨γ,o⟩ ⟨δ,o⟩
  | control {rt ctrl fr γ δ o} : ControlRule m base rt γ δ o ctrl fr →
      Instruction m base ⟨ctrl,fr,rt⟩ ⟨γ,o⟩ ⟨δ,o⟩
  | host {rt fr γ} (q : Request a) : HostRule m q → q.typed rt.heap = true →
      CallerBacked rt.heap noSlots (codeRoots m fr γ base) q →
      Instruction m base ⟨.call q.name q.args,fr,rt⟩ ⟨γ,noSlots⟩ ⟨γ,noSlots⟩
  /-- An import that runs while the frames below have open objects. -/
  | framedHost {rt fr γ o} (q : Request a) : HostRule m q → q.typed rt.heap = true →
      Reserved o (codeRoots m fr γ base).shares →
      CallerBacked rt.heap o (codeRoots m fr γ base) q →
      Instruction m base ⟨.call q.name q.args,fr,rt⟩ ⟨γ,o⟩ ⟨γ,o⟩
  | ground {rt ctrl fr} : GroundRule m rt ctrl fr →
      Instruction m base ⟨ctrl,fr,rt⟩ ⟨[],noSlots⟩ ⟨[],noSlots⟩
  | finish {v mode rt γ δ} :
      Instruction m base ⟨.ret v mode,[],rt⟩ ⟨γ,noSlots⟩ ⟨δ,noSlots⟩

private theorem retainsResultAt {sc : Scope a} {fr : List (Frame a)} {rt : Runtime a}
    {body : Code} {γ : Locals a} {o : OpenSlots} {x : FVarId} {n : Nat} {check : Bool}
    {v : Value a} (ok : Owned m ⟨.code sc body,fr,rt⟩ γ o base)
    (op : Operand γ sc x v) (obj : v.matchesType .tobject) (pos : 0 < n)
    (guarded : check || v.loc?.isSome) : ∃ h, retains rt.heap v n check = .ok h := by
  cases v with
  | scalar => contradiction
  | erased =>
    simp [Value.loc?] at guarded
    simp [retains,ensure,pos,guarded]; exact ⟨_,rfl⟩
  | object ref =>
    cases ref with
    | tagged =>
      simp [Value.loc?] at guarded
      simp [retains,ensure,pos,guarded]; exact ⟨_,rfl⟩
    | heap l =>
      obtain ⟨c,cell,lc⟩ := ok.live op.live (i := l) rfl
      simp [retains,ensure,pos,live_of cell lc,bind,Except.bind]; exact ⟨_,rfl⟩

private theorem retainCodeStep {out : State a} {sc : Scope a} {fr : List (Frame a)}
    {rt : Runtime a} {body : Code}
    (run : runCode m policy ⟨.code sc body,fr,rt⟩ sc body = .ok out) :
    advance m policy oracle ⟨.code sc body,fr,rt⟩ = .ok (.inr out) := by
  simp only [advance,run]; rfl

theorem retainFacts (c : HeapCell a) (n : Nat) :
    (c.retain n).live = c.live ∧ (c.retain n).object = c.object ∧
      (c.persistent → (c.retain n).persistent) ∧
      (c.frozen → (c.retain n).frozen) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold HeapCell.retain
    split
    · rfl
    · split <;> rfl
  · unfold HeapCell.retain
    split
    · rfl
    · split <;> rfl
  · intro persistent
    unfold HeapCell.retain
    simp [persistent]
  · intro frozen
    unfold HeapCell.retain
    simp [frozen]

theorem slotCount_retainRun {h k : Heap a} {v : Value a} {n : Nat} {check : Bool}
    (run : retains h v n check = .ok k) (o : OpenSlots) (i : Location) :
    slotCount k o i = slotCount h o i := by
  unfold retains at run
  obtain ⟨_,_,run⟩ := bind_ok run
  cases v with
  | scalar => contradiction
  | erased =>
    obtain ⟨_,_,run⟩ := bind_ok run
    cases run; rfl
  | object ref =>
    cases ref with
    | tagged =>
      obtain ⟨_,_,run⟩ := bind_ok run
      cases run; rfl
    | heap l =>
      obtain ⟨c,cell,finish⟩ := bind_ok run
      obtain ⟨old,live⟩ := live_ok cell
      cases finish
      have row : outgoing o l i (some c) = outgoing o l i (some (c.retain n)) := by
        change (if c.live then
          (List.range c.object.fields.size).countP (fun j => !o l j && c.object.fields[j]?.bind Value.loc? == some i)
          else 0) = (if (c.retain n).live then
          (List.range (c.retain n).object.fields.size).countP
            (fun j => !o l j && (c.retain n).object.fields[j]?.bind Value.loc? == some i)
          else 0)
        have facts := retainFacts c n
        rw [facts.1]
        have fieldsSame := congrArg HeapObject.fields facts.2.1
        rw [fieldsSame]
      have eq := slot_replace (i := l) (l := i) (p := o) (o := o)
        old (c.retain n) (fun _ _ => rfl)
      rw [row] at eq
      omega

theorem retainFrameCell {h k : Heap a} {v : Value a} {n : Nat} {check : Bool}
    {i : Location} (run : retains h v n check = .ok k) (away : v.loc? ≠ some i) :
    k[i]? = h[i]? := by
  unfold retains at run
  obtain ⟨_,_,run⟩ := bind_ok run
  cases v with
  | scalar => contradiction
  | erased =>
    obtain ⟨_,_,run⟩ := bind_ok run
    cases run; rfl
  | object ref =>
    cases ref with
    | tagged =>
      obtain ⟨_,_,run⟩ := bind_ok run
      cases run; rfl
    | heap l =>
      obtain ⟨c,cell,finish⟩ := bind_ok run
      cases finish
      have ne : l ≠ i := by
        intro same
        apply away
        simp [Value.loc?,same]
      simp [ne]

theorem retainsPreserveCell {h k : Heap a} {v : Value a} {n : Nat} {check : Bool}
    {i : Location} {c : HeapCell a}
    (run : retains h v n check = .ok k) (old : h[i]? = some c) :
    ∃ d, k[i]? = some d ∧ d.live = c.live ∧ d.object = c.object ∧
      (c.persistent → d.persistent) ∧ (c.frozen → d.frozen) := by
  unfold retains at run
  obtain ⟨_,_,run⟩ := bind_ok run
  cases v with
  | scalar => contradiction
  | erased =>
    obtain ⟨_,_,run⟩ := bind_ok run
    cases run; exact ⟨c,old,rfl,rfl,fun p => p,fun f => f⟩
  | object ref =>
    cases ref with
    | tagged =>
      obtain ⟨_,_,run⟩ := bind_ok run
      cases run; exact ⟨c,old,rfl,rfl,fun p => p,fun f => f⟩
    | heap l =>
      obtain ⟨d,cell,finish⟩ := bind_ok run
      obtain ⟨oldD,liveD⟩ := live_ok cell
      cases finish
      by_cases same : l = i
      · subst l
        rw [old] at oldD
        cases oldD
        have facts := retainFacts c n
        have lt := (Array.getElem?_eq_some_iff.mp old).choose
        refine ⟨c.retain n,?_,facts.1,facts.2.1,facts.2.2.1,facts.2.2.2⟩
        simp [lt]
      · exact ⟨c,by simp [same,old],rfl,rfl,
          fun p => p,fun f => f⟩

theorem DataRule.retainProgressAt (wf : m.WF a) (adm : ExternalOracle.Admissible m oracle)
    {sc : Scope a} {fr : List (Frame a)} {rt : Runtime a} {γ δ : Locals a}
    {o : OpenSlots} {x : FVarId} {n : Nat} {k : Code} {v : Value a} {check : Bool}
    (ok : Owned m ⟨.code sc (.inc x n check false k),fr,rt⟩ γ o base)
    (op : Operand γ sc x v) (obj : v.matchesType .tobject) (pos : 0 < n)
    (guard : check || v.loc?.isSome) (dest : Destination m base rt.heap sc fr δ)
    (move : (codeRoots m fr δ base).owned.Perm
      (tokens v n ++ (codeRoots m fr γ base).owned))
    (away : ∀ i, (∃ j, o i j) → v.loc? ≠ some i)
    (borrowKeep : ∀ i ∈ (codeRoots m fr δ base).borrowed,
      i ∈ (codeRoots m fr γ base).borrowed) :
    Progress m base policy oracle ⟨.code sc (.inc x n check false k),fr,rt⟩ γ δ o o := by
  obtain ⟨h,act⟩ := retainsResultAt ok op obj pos guard
  have post : Maintained m h o (codeRoots m fr δ base).shares := by
    rw [tokenShares move]; exact ok.heap.maintained.retain act
  have rights : Permissions h o (codeRoots m fr δ base) := by
    refine ⟨?_, ?_⟩
    · intro i mem
      rcases ok.heap.permissions.borrow i (borrowKeep i mem) with own | edge | permanent
      · exact .inl (move.mem_iff.mpr (List.mem_append_right _ own))
      · obtain ⟨j,c,b,w,old,live,field,closed,points⟩ := edge
        obtain ⟨d,new,liveEq,shape,_,_⟩ := retainsPreserveCell act old
        have newLive : d.live := by rw [liveEq]; exact live
        exact .inr (.inl ⟨j,d,b,w,new,newLive,by rw [shape]; exact field,closed,points⟩)
      · obtain ⟨c,old,live,kind⟩ := permanent
        obtain ⟨d,new,liveEq,_,persistent,frozen⟩ := retainsPreserveCell act old
        have newLive : d.live := by rw [liveEq]; exact live
        exact .inr (.inr ⟨d,new,newLive,kind.elim (fun p => Or.inl (persistent p))
          (fun f => Or.inr (frozen f))⟩)
    intro i j opened
    obtain ⟨one,empty,unloaned,fields⟩ := ok.heap.permissions.openSlot i j opened
    have count : (codeRoots m fr δ base).owned.count i =
        (codeRoots m fr γ base).owned.count i := by
      have eq := congrFun (tokenShares move) i
      simpa [Roots.shares,pay,away i ⟨j,opened⟩] using eq
    have keepCell : h[i]? = rt.heap[i]? :=
      retainFrameCell act (away i ⟨j,opened⟩)
    refine ⟨by rw [count]; exact one,
      by rw [slotCount_retainRun act o i]; exact empty,
      fun mem => unloaned (borrowKeep i mem), fun c get => ?_⟩
    exact fields c (keepCell.symm.trans get)
  let out : State a := ⟨.code sc k,fr,{rt with heap := h}⟩
  refine progress_more (next := out) wf adm ok (retainCodeStep ?_) (dest.aligned k) ?_ rights
  · simp only [runCode,op.lookup,bind,Except.bind,act]; rfl
  · refine ⟨rfl,?_⟩
    intro u eq
    rw [op.lookup] at eq; cases eq; exact tokenShares move

theorem Instruction.progress {src dst : Cut a} (rule : Instruction m base st src dst)
    (wf : m.WF a) (adm : ExternalOracle.Admissible m oracle)
    (pre : Owned m st src.vars src.slots base) :
    Progress m base policy oracle st src.vars dst.vars src.slots dst.slots := by
  cases rule with
  | data r => exact r.progress wf adm pre
  | framedProject proj source r away => exact r.progressProject wf adm proj source pre away
  | framed r keep => exact r.progressFramed wf adm pre keep
  | framedRetain op obj pos guard dest move away borrowKeep =>
    exact DataRule.retainProgressAt wf adm pre op obj pos guard dest move away borrowKeep
  | control r => exact r.progress wf adm pre
  | host q r typed back => exact r.progress wf adm typed back pre
  | framedHost q r typed reserve back => exact r.progressReserved wf adm typed reserve back pre
  | ground r => exact r.progress wf adm pre
  | finish => exact final_progress pre

/-- A proof annotation, not a replacement execution relation. Only the
initial cut requires an ownership proof. Every instruction sees the exact
annotation produced by its predecessor, including on infinite paths. -/
structure Guided (m : Module) (policy : ExclusivityPolicy a) (oracle : ExternalOracle a)
    (st : State a) (guide : Nat → Cut a) (base : List Location := []) : Prop where
  initial : Owned m st (guide 0).vars (guide 0).slots base
  check : ∀ n s, atTime m policy oracle st n = .inr s →
    Instruction m base s (guide n) (guide (n+1))

variable {guide : Nat → Cut a}

theorem Guided.owned (typed : Guided m policy oracle st guide base) (wf : m.WF a)
    (adm : ExternalOracle.Admissible m oracle) {n : Nat}
    (atN : atTime m policy oracle st n = .inr next) :
    Owned m next (guide n).vars (guide n).slots base := by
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

theorem Guided.stepUse (typed : Guided m policy oracle st guide base) (wf : m.WF a)
    (adm : ExternalOracle.Admissible m oracle) {n : Nat} {s : State a}
    (atN : atTime m policy oracle st n = .inr s) (run : step m policy oracle s = .inr next) :
    StepUse m s next (guide n).slots (guide (n+1)).slots
      (locals (guide n).vars base) (locals (guide (n+1)).vars base) := by
  cases (typed.check n s atN).progress (policy := policy) wf adm (typed.owned wf adm atN) with
  | done e => rw [e] at run; contradiction
  | more e use => rw [e] at run; cases run; exact use

theorem Guided.safe (typed : Guided m policy oracle st guide base) (wf : m.WF a)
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
    (typed : Guided m policy oracle (start m entry args rt) guide base)
    (run : Executes m policy oracle entry args rt b) : Fir.Compiler.Behavior.isSafe b := by
  obtain ⟨_,raw,path,rfl⟩ := run
  exact public_safe (typed.safe wf adm path)

/-- A local rule for proving a whole family of executions at once. The
invariant may describe control, variables, and data. It must select an
instruction before the oracle replies. It may depend on the policy,
which decides the flag bound by isShared, and need only
re-establish itself on continuing transitions. Terminal safety, StepUse
and preservation of ownership are conclusions of the rules. -/
def WellOwned (m : Module) (inv : State a → Cut a → Prop) (base : List Location := []) : Prop :=
  ∀ s src, inv s src → Owned m s src.vars src.slots base →
    ∀ p : ExclusivityPolicy a, ∃ dst, Instruction m base s src dst ∧
      ∀ o : ExternalOracle a, ExternalOracle.Admissible m o →
        ∀ next, step m p o s = .inr next → inv next dst

variable {inv : State a → Cut a → Prop} {src : Cut a}

theorem WellOwned.guided (rules : WellOwned m inv base)
    (wf : m.WF a) (adm : ExternalOracle.Admissible m oracle)
    (entry : inv st src) (init : Owned m st src.vars src.slots base)
    (policy : ExclusivityPolicy a) :
    ∃ g, g 0 = src ∧ Guided m policy oracle st g base := by
  let valid := fun n (c : Cut a) => ∀ s, atTime m policy oracle st n = .inr s →
    inv s c ∧ Owned m s c.vars c.slots base
  have zero : valid 0 src := by
    intro s e; rw [atTime] at e; cases e; exact ⟨entry,init⟩
  have extend (n : Nat) (c : {c // valid n c}) :
      ∃ d : {d // valid (n+1) d}, ∀ s, atTime m policy oracle st n = .inr s →
        Instruction m base s c.val d.val := by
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
    (rules : WellOwned m inv base) (wf : m.WF a) (adm : ExternalOracle.Admissible m oracle)
    (beginAt : inv (start m entry args rt) src)
    (init : Owned m (start m entry args rt) src.vars src.slots base)
    (run : Executes m policy oracle entry args rt b) : Fir.Compiler.Behavior.isSafe b := by
  obtain ⟨_,_,typed⟩ := rules.guided wf adm beginAt init policy
  exact executes_safe wf adm typed run

end Fir.LeanIR.Spec
