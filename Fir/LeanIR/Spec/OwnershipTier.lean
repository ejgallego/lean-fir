import Fir.LeanIR.Spec.OwnershipArgs

/-! Tier 1 admits data guards that cannot be discharged from erased LCNF
representations. The stricter checker never uses this alternative. -/
namespace Fir.LeanIR.Spec
open Lean Lean.Compiler
variable {a : WordSize} {m : Module} {base : List Location} {s : State a} {c : Cut a}


/-- Diagnostics for the boundary with typed source data. The discriminator
and heap reads must have an operand. Dead references do not qualify. -/
def Readable (rt : Runtime a) (v : Value a) := ∀ i, pointsTo v i → LiveAt rt.heap i

/-- Representation checks for data extracted from an erased value.
These predicates mention payloads and scalar widths only. -/
def ReadShape (h : Heap a) (v : Value a) (t : ImpureType) :
    LCNF.LetValue .impure → Prop
  | .oproj i _ => ∃ obj w, ctorAt h v = .ok obj ∧ obj.objectFields[i]? = some w ∧
      checkedValue w t = .ok w
  | .uproj i _ => ∃ obj j w, ctorAt h v = .ok obj ∧ obj.usizeIndex i = .ok j ∧
      obj.usizeFields[j]? = some (some w) ∧
      checkedValue (.scalar (.usize w) : Value a) t = .ok (.scalar (.usize w))
  | .sproj i off _ => ∃ obj st w, ctorAt h v = .ok obj ∧ t = .scalar st ∧
      obj.read i off st = .ok w ∧ checkedValue (.scalar w) t = .ok (.scalar w)
  | .unbox _ => ∃ st w, t = .scalar st ∧ unbox h v st = .ok w ∧
      checkedValue (.scalar w) t = .ok (.scalar w)
  | .isShared _ => v.loc?.isSome
  | _ => False

inductive ShapeGuard (m : Module) : State a → Prop where
  | cases {rt : Runtime a} {sc : Scope a} {fr} {cs : LCNF.Cases .impure} {v} : sc.get cs.discr = .ok v → Readable rt v →
      (¬ ∃ n alt, discriminator rt.heap v = .ok n ∧ cs.alts.find? (chooses n) = some alt ∧
        AltReady v alt) → ShapeGuard m ⟨.code sc (.cases cs),fr,rt⟩
  | unreach {sc fr rt e} : ShapeGuard m ⟨.code sc (.unreach e),fr,rt⟩
  | sized {rt : Runtime a} {sc : Scope a} {fr} {x k n check v} : sc.get x = .ok v → Readable rt v →
      ¬ ReleaseForm rt.heap v check (some n) →
      ShapeGuard m ⟨.code sc (.dec x 1 check false (some n) k),fr,rt⟩

  | read {rt : Runtime a} {sc : Scope a} {fr k v x t} {d : LCNF.LetDecl .impure} :
      sc.get x = .ok v → Readable rt v →
      ((∃ i, d.value = .oproj i x) ∨ (∃ i, d.value = .uproj i x) ∨
       (∃ i off, d.value = .sproj i off x) ∨ d.value = .unbox x ∨ d.value = .isShared x) →
      ImpureType.ofExpr? d.type = some t → ¬ ReadShape rt.heap v t d.value →
      ShapeGuard m ⟨.code sc (.let d k),fr,rt⟩
  | word {rt : Runtime a} {sc : Scope a} {fr x slot y k i c} :
      sc.get x = .ok (.object (.heap i)) → rt.heap[i]? = some c → c.exclusive →
      (¬ ∃ obj : Constructor a, c.object = .ctor obj ∧ obj.layout.numObjs ≤ slot ∧
        slot < obj.layout.numObjs + obj.layout.numUSizes) →
      ShapeGuard m ⟨.code sc (.uset x slot y k),fr,rt⟩
  | scalarSlot {rt : Runtime a} {sc : Scope a} {fr x slot off y e k i c st} :
      sc.get x = .ok (.object (.heap i)) → rt.heap[i]? = some c → c.exclusive →
      ImpureType.ofExpr? e = some (.scalar st) → st ≠ .usize →
      (¬ ∃ obj : Constructor a, c.object = .ctor obj ∧ slot = obj.layout.numObjs + obj.layout.numUSizes ∧
        off + st.byteWidth a ≤ obj.layout.scalarBytes) →
      ShapeGuard m ⟨.code sc (.sset x slot off y e k),fr,rt⟩
  | argument {rt : Runtime a} {fr f d} {args : Array (Value a)} :
      m.program.findDecl? f = some d → RC.Mismatch d.params.toList args.toList →
      ShapeGuard m ⟨.call f args,fr,rt⟩
  | jump {rt : Runtime a} {sc : Scope a} {fr j} {args : Array Arg} {vs : Array (Value a)} {jc : Join a} :
      sc.joins.lookup j = some jc → args.mapM sc.arg = .ok vs →
      RC.Mismatch jc.decl.params.toList vs.toList →
      ShapeGuard m ⟨.code sc (.jmp j args),fr,rt⟩
  | result {rt : Runtime a} {sc : Scope a} {fr x v t} :
      sc.get x = .ok v → Readable rt v → sc.result = some t →
      (t = .object ∨ t = .tagged) → RC.HasType v .tobject → checkedValue v t = .error .invalid →
      ShapeGuard m ⟨.code sc (.return x),fr,rt⟩
  | bind {rt : Runtime a} {sc fr x t k v} :
      checkedValue v t = .error .invalid →
      ShapeGuard m ⟨.ret v,.bind sc x t k :: fr,rt⟩

namespace RC

/-- A plain instruction or a checked Tier 1 step. The latter must account
for every continuing transition and explain any undefined behavior. -/
def Permitted (tier : Bool) (m : Module) (base : List Location) (p : ExclusivityPolicy a)
    (s : State a) (c dst : Cut a) : Prop :=
  Instruction m base s c dst ∨ tier = true ∧
    ∀ o : ExternalOracle a, ExternalOracle.Admissible m o → m.WF a →
      (∀ next, step m p o s = .inr next →
        Aligned dst.vars next.control next.frames ∧ StepUse m s next c.slots dst.slots
          (locals c.vars base) (locals dst.vars base)) ∧
      (∀ tr, step m p o s = .inl (.goesWrong tr) → ShapeGuard m s)

def Rules (tier : Bool) (m : Module) (inv : State a → Cut a → Prop)
    (base : List Location) : Prop :=
  ∀ s c, inv s c → Owned m s c.vars c.slots base → ∀ p : ExclusivityPolicy a,
    ∃ dst, Permitted tier m base p s c dst ∧
      ∀ o : ExternalOracle a, ExternalOracle.Admissible m o →
        ∀ next, step m p o s = .inr next → inv next dst

theorem Rules.strict {inv : State a → Cut a → Prop} (h : Rules false m inv base) :
    WellOwned m inv base := by
  intro s c mem own p
  obtain ⟨dst,rule,tail⟩ := h s c mem own p
  exact ⟨dst,rule.elim id (fun h => by cases h.1),tail⟩

structure Assumptions (a : WordSize) (_tier : Bool) where
  holds : List Location → State a → Cut a → Prop

instance {tier : Bool} : CoeFun (Assumptions a tier)
    (fun _ => List Location → State a → Cut a → Prop) := ⟨Assumptions.holds⟩

abbrev Sites := List (LCNF.FunDecl .impure × Nat)
abbrev Joins (a : WordSize) := List (FVarId × Join a)

/-- A bind extends the active environment but never changes the suffix
captured by a join. The number of saved registers is a static quantity. -/
inductive Captured : Sites → Joins a → Env a → Prop where
  | nil {e} : Captured [] [] e
  | cons {J js e} (d : LCNF.FunDecl .impure) (front : Env a) :
      Captured J js e →
      Captured ((d,e.length)::J) ((d.fvarId,⟨d,e,js⟩)::js) (front ++ e)

theorem Captured.prepend {J js e} (ok : Captured (a := a) J js e) (prefixEnv : Env a) :
    Captured J js (prefixEnv ++ e) := by
  cases ok with
  | nil => exact .nil
  | cons d front old => rw [← List.append_assoc]; exact .cons d _ old

theorem Captured.push {J js e} (ok : Captured (a := a) J js e) {x v} :
    Captured J js ((x,v) :: e) := ok.prepend [(x,v)]

end RC
end Fir.LeanIR.Spec
