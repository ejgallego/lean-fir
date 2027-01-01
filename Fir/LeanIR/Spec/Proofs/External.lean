module

public import Fir.LeanIR.Spec.Proofs.Preservation

@[expose] public section
namespace Fir.LeanIR.Spec
variable {a : WordSize} {m : Module} {rt out : Runtime a} {o : OpenSlots}
  {v : Value a} {q : Request a} {oracle : ExternalOracle a} {caller : Roots}

/-- An accepted result never changes its location by conversion. -/
theorem checkedValue_loc {u : Value a} {t : ImpureType}
    (e : checkedValue v t = .ok u) : u.loc? = v.loc? := by
  unfold checkedValue at e
  split at e
  · obtain ⟨_,good,e⟩ := bind_ok e
    have := ensure_ok good
    cases e
    simp only [Bool.and_eq_true,Option.isNone_iff_eq_none] at this
    exact this.1.symm
  · obtain ⟨_,_,e⟩ := bind_ok e
    cases e; rfl

theorem Ownership.withTrace {tr : Array (Event a)} (ok : Ownership m rt caller o) :
    Ownership m {rt with trace := tr} caller o :=
  ⟨ok.rootsLive,ok.loans,ok.global,ok.coherent,ok.opened,ok.graph⟩

/-- Recover the actual oracle outcome, including the optional report.
Snapshots cannot alter the mode or fabricate an owned result. -/
theorem external_preserves (adm : ExternalOracle.Admissible m oracle)
    (req : q.wellFormed m) (pre : CallState m rt caller q o)
    (run : external oracle q rt = .ok (out,v)) :
    Ownership m out (caller.add v (q.resultMode == .borrowed)) o := by
  unfold external at run
  obtain ⟨_,_,run⟩ := bind_ok run
  unfold ask at run
  simp only [req.1,Bool.false_eq_true,↓reduceIte] at run
  obtain ⟨reply,resp,run⟩ := bind_ok run
  cases reply with
  | refuse | panic => contradiction
  | ok u h w report =>
    have post := adm.preserves rt caller q o req pre u h w report (Except.ok.inj resp)
    obtain ⟨val,ev,run⟩ := bind_ok run
    obtain ⟨_,_,run⟩ := bind_ok run
    have eq := checkedValue_loc ev
    split at run
    · obtain ⟨_,_,run⟩ := bind_ok run
      obtain ⟨_,_,run⟩ := bind_ok run
      obtain ⟨_,_,run⟩ := bind_ok run
      cases run
      unfold Roots.add; rw [eq]; exact post.preserved.withTrace
    · obtain ⟨_,_,run⟩ := bind_ok run
      obtain ⟨_,_,run⟩ := bind_ok run
      cases run
      unfold Roots.add; rw [eq]; exact post.preserved.withTrace


/-- Resume a non-nullary external let with its actual returned value.
Here caller already includes the other saved frames. Binding the checked
result in the lexical environment neither loses a loan nor creates a share. -/
theorem external_let_preserves {d : Lean.Compiler.LCNF.LetDecl .impure}
    {args : Array Arg} {parent next : State a} {sc : Scope a} {ty : ImpureType} {k : Code}
    (adm : ExternalOracle.Admissible m oracle)
    (req : q.wellFormed m) (pre : CallState m rt caller q o)
    (call : d.value = .fap q.name args) (nonempty : args.isEmpty = false)
    (run : external oracle q rt = .ok (parent.rt,v))
    (resume : continueLet parent sc d.fvarId ty k v = .ok next) :
    ∃ val, next.control = .code {sc with env := (d.fvarId,val) :: sc.env} k ∧
      Ownership m next.rt (caller.bindLet m d val) o := by
  have post := external_preserves adm req pre run
  obtain ⟨_,_,_,_,_,_,_,mode,_⟩ := req
  unfold continueLet at resume
  obtain ⟨val,checked,resume⟩ := bind_ok resume
  cases resume
  refine ⟨val,rfl,?_⟩
  simp only [Roots.bindLet,bindingMode,call,nonempty,Bool.false_eq_true,↓reduceIte,mode,
    Roots.add,checkedValue_loc checked]
  exact post

def ReportInputs (q : Request a) (o : OpenSlots) (r s : Shares) : Prop :=
  ∀ value msg, q.args.toList = [.erased,value,msg] →
    ∃ frame, r = pay frame msg ∧ s = pay frame value ∧ Reserved o s

theorem report_preserves {r s : Shares}
    (panicReq : isPanicCore q.name q.attr = true)
    (pre : Maintained m rt.heap o r) (gl : Globals rt) (inputs : ReportInputs q o r s)
    (run : external oracle q rt = .ok (out,v)) :
    Maintained m out.heap o s ∧ Globals out := by
  unfold external at run
  obtain ⟨_,_,run⟩ := bind_ok run
  unfold ask at run
  simp only [panicReq,↓reduceIte] at run
  obtain ⟨reply,resp,run⟩ := bind_ok run
  unfold reportPanic at resp
  split at resp
  next value msg eq =>
    obtain ⟨frame,hr,hs,keep⟩ := inputs value msg eq
    split at resp
    · obtain ⟨_,_,resp⟩ := bind_ok resp
      obtain ⟨_,_,resp⟩ := bind_ok resp
      obtain ⟨_,_,resp⟩ := bind_ok resp
      split at resp
      · obtain ⟨h,inc,resp⟩ := bind_ok resp
        obtain ⟨k,dec,resp⟩ := bind_ok resp
        cases resp
        subst r; subst s
        have held := pre.retain inc
        rw [show pay (pay frame msg) value = pay (pay frame value) msg by
          funext i; simp [pay]; omega] at held
        have post := held.release keep dec
        have kept := (Subgraph.retain_run inc).trans (Subgraph.release_run dec)
        obtain ⟨_,_,run⟩ := bind_ok run
        obtain ⟨_,_,run⟩ := bind_ok run
        split at run
        · obtain ⟨_,_,run⟩ := bind_ok run
          obtain ⟨_,_,run⟩ := bind_ok run
          obtain ⟨_,_,run⟩ := bind_ok run
          cases run; exact ⟨post,gl.move rfl kept.perm⟩
        · obtain ⟨_,_,run⟩ := bind_ok run
          obtain ⟨_,_,run⟩ := bind_ok run
          cases run; exact ⟨post,gl.move rfl kept.perm⟩
      · contradiction
    · contradiction
  · contradiction

/-- A primitive without a condition on its arguments. -/
def unconditioned (a : WordSize) (f : Lean.Name) (publicIO : Bool) : Bool :=
  publicIO || ((argTypes a f).isNone && !provedIndex f)

theorem Request.typed_of_unconditioned (free : unconditioned a q.name q.publicIO = true)
    (h : Heap a) : q.typed h = true := by
  unfold unconditioned at free
  unfold Request.typed
  cases pub : q.publicIO <;> cases ts : argTypes a q.name <;> simp_all
  have entry : (argTypes a ``String.decodeChar).isSome := rfl
  exact .inl fun is => by simp [← is, ts] at entry

end Fir.LeanIR.Spec
