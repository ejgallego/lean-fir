import Batteries.Tactic.OpenPrivate
import FirTalos.HostedEntry
import FirTalos.HostedBalancedRC

/-!
# Return types and removal of a suspended frame

These source-machine invariants support both general return ownership
and the type of a value returned by a genuine cache initializer.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open private bind_success from FirTalos.HostedEntry

private theorem checkedValue_idem {v v' : Spec.Value .bits32} {ty : ImpureType}
    (h : Spec.checkedValue v ty = .ok v') : Spec.checkedValue v' ty = .ok v' := by
  unfold Spec.checkedValue at h ⊢
  by_cases hEv : (ty == .erased || ty == .void) = true
  · simp only [hEv, ↓reduceIte] at h ⊢
    obtain ⟨_, _, hOk⟩ := bind_success h
    cases hOk
    rfl
  · simp only [hEv, Bool.false_eq_true, ↓reduceIte] at h ⊢
    obtain ⟨_, hEns, hOk⟩ := bind_success h
    cases hOk
    simp [hEns]

private theorem continueLet_shape {c0 : Spec.Control .bits32} {fr0 : List (Spec.Frame .bits32)}
    {rt0 : Spec.Runtime .bits32} {next : Spec.State .bits32} {sc : Spec.Scope .bits32}
    {x : FVarId} {t : ImpureType} {k : Spec.Code} {v : Spec.Value .bits32}
    (h : Spec.continueLet ⟨c0, fr0, rt0⟩ sc x t k v = .ok next) :
    ∃ v', next = ⟨.code (Spec.boundScope sc x v') k, fr0, rt0⟩ := by
  unfold Spec.continueLet at h
  obtain ⟨v', _, h⟩ := bind_success h
  cases h
  exact ⟨v', rfl⟩

private theorem runCode_frames_and_result {mod : Spec.Module} {p : Spec.ExclusivityPolicy .bits32}
    {sc : Spec.Scope .bits32} {k : Spec.Code} {fr : List (Spec.Frame .bits32)}
    {rt : Spec.Runtime .bits32} {next : Spec.State .bits32}
    (h : Spec.runCode mod p ⟨.code sc k, fr, rt⟩ sc k = .ok next) :
    (next.frames = fr ∧
      (∀ sc' k', next.control = .code sc' k' → sc'.result = sc.result) ∧
      (∀ v m, next.control = .ret v m → ∀ t, sc.result = some t → Spec.checkedValue v t = .ok v) ∧
      (∀ f xs, next.control ≠ .call f xs) ∧
      (∀ fn xs, next.control ≠ .apply fn xs) ∧
      (∀ ns e xs, next.control ≠ .initialize ns e xs)) ∨
    (∃ x t tail, next.frames = .bind sc x t tail :: fr) := by
  have mkCode : ∀ {sc' : Spec.Scope .bits32} {k' : Spec.Code} {rt' : Spec.Runtime .bits32},
      ({ control := .code sc' k', frames := fr, rt := rt' } : Spec.State .bits32) = next →
      sc'.result = sc.result →
      (next.frames = fr ∧
        (∀ sc'' k'', next.control = .code sc'' k'' → sc''.result = sc.result) ∧
        (∀ v m, next.control = .ret v m → ∀ t, sc.result = some t → Spec.checkedValue v t = .ok v) ∧
        (∀ f xs, next.control ≠ .call f xs) ∧
        (∀ fn xs, next.control ≠ .apply fn xs) ∧
        (∀ ns e xs, next.control ≠ .initialize ns e xs)) := by
    intro sc' k' rt' hEq hRes; subst hEq
    refine ⟨rfl, fun _ _ hc => (by cases hc; exact hRes), fun _ _ hc => (by cases hc),
      fun _ _ hc => (by cases hc), fun _ _ hc => (by cases hc), fun _ _ _ hc => (by cases hc)⟩
  cases k with
  | «fun» _ _ hF => nomatch hF
  | unreach _ => simp [Spec.runCode, throw, throwThe, MonadExceptOf.throw] at h
  | «return» x =>
      unfold Spec.runCode at h
      dsimp only at h
      obtain ⟨v0, _, h⟩ := bind_success h
      cases hRes : sc.result with
      | none =>
          simp only [hRes] at h; cases h
          exact .inl ⟨rfl, fun _ _ hc => (by cases hc), fun _ _ _ _ ht => (by cases ht),
            fun _ _ hc => (by cases hc), fun _ _ hc => (by cases hc), fun _ _ _ hc => (by cases hc)⟩
      | some t0 =>
          simp only [hRes] at h
          obtain ⟨v1, hChk, h⟩ := bind_success h; cases h
          exact .inl ⟨rfl, fun _ _ hc => (by cases hc),
            fun _ _ hc t ht => (by cases hc; cases ht; exact checkedValue_idem hChk),
            fun _ _ hc => (by cases hc), fun _ _ hc => (by cases hc), fun _ _ _ hc => (by cases hc)⟩
  | «let» d tail =>
      unfold Spec.runCode Spec.evalLet at h
      dsimp only at h
      obtain ⟨t, _, h⟩ := bind_success h
      cases hLv : d.value with
      | proj _ _ hP | const _ _ hP => nomatch hP
      | lit _ =>
          simp only [hLv] at h; obtain ⟨⟨_, _⟩, _, h⟩ := bind_success h
          obtain ⟨_, hEq⟩ := continueLet_shape h; exact .inl (mkCode hEq.symm rfl)
      | erased =>
          simp only [hLv] at h; obtain ⟨_, hEq⟩ := continueLet_shape h; exact .inl (mkCode hEq.symm rfl)
      | oproj _ _ =>
          simp only [hLv] at h
          obtain ⟨_, _, h⟩ := bind_success h; obtain ⟨_, _, h⟩ := bind_success h
          obtain ⟨_, _, h⟩ := bind_success h
          obtain ⟨_, hEq⟩ := continueLet_shape h; exact .inl (mkCode hEq.symm rfl)
      | uproj _ _ =>
          simp only [hLv] at h
          obtain ⟨_, _, h⟩ := bind_success h; obtain ⟨_, _, h⟩ := bind_success h
          obtain ⟨_, _, h⟩ := bind_success h; obtain ⟨_, _, h⟩ := bind_success h
          obtain ⟨_, _, h⟩ := bind_success h
          obtain ⟨_, hEq⟩ := continueLet_shape h; exact .inl (mkCode hEq.symm rfl)
      | sproj _ _ _ =>
          simp only [hLv] at h
          cases t with
          | scalar ty =>
              obtain ⟨_, _, h⟩ := Spec.bind_ok h
              obtain ⟨_, _, h⟩ := Spec.bind_ok h
              obtain ⟨_, _, h⟩ := Spec.bind_ok h
              simp only [pure, Except.pure, bind, Except.bind] at h
              obtain ⟨_, hEq⟩ := continueLet_shape h; exact .inl (mkCode hEq.symm rfl)
          | _ => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      | fap _ _ =>
          simp only [hLv] at h; obtain ⟨_, _, h⟩ := Spec.bind_ok h; cases h
          exact .inr ⟨d.fvarId, t, tail, rfl⟩
      | pap _ _ =>
          simp only [hLv] at h
          obtain ⟨_, _, h⟩ := Spec.bind_ok h; obtain ⟨_, _, h⟩ := Spec.bind_ok h
          obtain ⟨_, _, h⟩ := Spec.bind_ok h; obtain ⟨_, _, h⟩ := Spec.bind_ok h
          simp only [pure, Except.pure, bind, Except.bind] at h
          obtain ⟨_, hEq⟩ := continueLet_shape h; exact .inl (mkCode hEq.symm rfl)
      | fvar _ _ =>
          simp only [hLv] at h
          obtain ⟨_, _, h⟩ := Spec.bind_ok h; obtain ⟨_, _, h⟩ := Spec.bind_ok h; cases h
          exact .inr ⟨d.fvarId, t, tail, rfl⟩
      | ctor info _ =>
          simp only [hLv] at h; obtain ⟨_, _, h⟩ := Spec.bind_ok h
          cases hRef : info.isRef with
          | false =>
              simp only [hRef, Bool.false_eq_true, ↓reduceIte] at h
              obtain ⟨_, _, h⟩ := Spec.bind_ok h
              simp only [pure, Except.pure, bind, Except.bind] at h
              obtain ⟨_, hEq⟩ := continueLet_shape h; exact .inl (mkCode hEq.symm rfl)
          | true =>
              simp only [hRef, ↓reduceIte] at h
              obtain ⟨_, _, h⟩ := Spec.bind_ok h
              simp only [pure, Except.pure, bind, Except.bind] at h
              obtain ⟨_, hEq⟩ := continueLet_shape h; exact .inl (mkCode hEq.symm rfl)
      | reset _ _ | reuse _ _ _ _ =>
          simp only [hLv] at h; cases h
      | box _ _ =>
          simp only [hLv] at h; obtain ⟨v0, _, h⟩ := Spec.bind_ok h
          cases v0 with
          | scalar sv =>
              obtain ⟨_, _, h⟩ := Spec.bind_ok h
              by_cases hTag : sv.type.boxIsTagged .bits32 = true
              · simp only [hTag, ↓reduceIte] at h
                obtain ⟨_, _, h⟩ := Spec.bind_ok h
                simp only [pure, Except.pure, bind, Except.bind] at h
                obtain ⟨_, hEq⟩ := continueLet_shape h; exact .inl (mkCode hEq.symm rfl)
              · simp only [hTag, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind] at h
                obtain ⟨_, hEq⟩ := continueLet_shape h; exact .inl (mkCode hEq.symm rfl)
          | erased | object _ => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      | unbox _ =>
          simp only [hLv] at h
          cases t with
          | scalar ty =>
              obtain ⟨_, _, h⟩ := Spec.bind_ok h
              obtain ⟨_, _, h⟩ := Spec.bind_ok h
              simp only [pure, Except.pure, bind, Except.bind] at h
              obtain ⟨_, hEq⟩ := continueLet_shape h; exact .inl (mkCode hEq.symm rfl)
          | _ => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      | isShared _ =>
          simp only [hLv] at h
          obtain ⟨_, _, h⟩ := Spec.bind_ok h; obtain ⟨_, _, h⟩ := Spec.bind_ok h
          obtain ⟨_, _, h⟩ := Spec.bind_ok h
          simp only [pure, Except.pure, bind, Except.bind] at h
          obtain ⟨_, hEq⟩ := continueLet_shape h; exact .inl (mkCode hEq.symm rfl)
  | jp _ _ =>
      unfold Spec.runCode at h; dsimp only at h; cases h; exact .inl (mkCode rfl rfl)
  | jmp _ _ =>
      unfold Spec.runCode at h; dsimp only at h
      obtain ⟨_, _, h⟩ := Spec.bind_ok h; obtain ⟨_, _, h⟩ := Spec.bind_ok h
      obtain ⟨_, _, h⟩ := Spec.bind_ok h; cases h; exact .inl (mkCode rfl rfl)
  | cases _ =>
      unfold Spec.runCode at h; dsimp only at h
      obtain ⟨_, _, h⟩ := Spec.bind_ok h; obtain ⟨_, _, h⟩ := Spec.bind_ok h
      obtain ⟨alt, _, h⟩ := Spec.bind_ok h
      cases alt with
      | default _ => cases h; exact .inl (mkCode rfl rfl)
      | alt _ _ _ hImp => nomatch hImp
      | ctorAlt info _ =>
          obtain ⟨_, _, h⟩ := Spec.bind_ok h; cases h; exact .inl (mkCode rfl rfl)
  | inc _ _ _ pers _ =>
      unfold Spec.runCode at h; dsimp only at h
      cases pers with
      | true =>
          simp only [↓reduceIte] at h; cases h; exact .inl (mkCode rfl rfl)
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨_, _, h⟩ := Spec.bind_ok h; obtain ⟨_, _, h⟩ := Spec.bind_ok h
          cases h; exact .inl (mkCode rfl rfl)
  | dec _ _ _ pers _ _ =>
      unfold Spec.runCode at h; dsimp only at h
      obtain ⟨_, _, h⟩ := Spec.bind_ok h
      cases pers with
      | true =>
          simp only [↓reduceIte] at h; cases h; exact .inl (mkCode rfl rfl)
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨_, _, h⟩ := Spec.bind_ok h; obtain ⟨_, _, h⟩ := Spec.bind_ok h
          cases h; exact .inl (mkCode rfl rfl)
  | del _ _ =>
      unfold Spec.runCode at h; dsimp only at h
      obtain ⟨v0, _, h⟩ := Spec.bind_ok h
      cases v0 with
      | erased => cases h; exact .inl (mkCode rfl rfl)
      | scalar _ | object _ =>
          obtain ⟨_, _, h⟩ := Spec.bind_ok h; obtain ⟨c, _, h⟩ := Spec.bind_ok h
          cases hObj : c.object with
          | ctor _ =>
              simp only [hObj] at h
              obtain ⟨_, _, h⟩ := Spec.bind_ok h; cases h; exact .inl (mkCode rfl rfl)
          | _ => simp [hObj, throw, throwThe, MonadExceptOf.throw] at h
  | oset _ _ _ _ =>
      unfold Spec.runCode at h; dsimp only at h
      obtain ⟨v0, _, h⟩ := Spec.bind_ok h
      cases v0 with
      | scalar _ => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      | erased | object _ =>
          obtain ⟨_, _, h⟩ := Spec.bind_ok h; obtain ⟨_, _, h⟩ := Spec.bind_ok h
          cases h; exact .inl (mkCode rfl rfl)
  | uset _ _ _ _ =>
      unfold Spec.runCode at h; dsimp only at h
      obtain ⟨v0, _, h⟩ := Spec.bind_ok h
      cases v0 with
      | scalar sv =>
          cases sv with
          | usize _ =>
              obtain ⟨_, _, h⟩ := Spec.bind_ok h; obtain ⟨_, _, h⟩ := Spec.bind_ok h; cases h
              exact .inl (mkCode rfl rfl)
          | _ => simp [throw, throwThe, MonadExceptOf.throw] at h
      | _ => simp [throw, throwThe, MonadExceptOf.throw] at h
  | sset _ _ _ _ _ _ =>
      unfold Spec.runCode at h; dsimp only at h
      obtain ⟨v0, _, h⟩ := Spec.bind_ok h
      cases v0 with
      | scalar _ =>
          obtain ⟨_, _, h⟩ := Spec.bind_ok h; obtain ⟨_, _, h⟩ := Spec.bind_ok h
          obtain ⟨_, _, h⟩ := Spec.bind_ok h; cases h; exact .inl (mkCode rfl rfl)
      | _ => simp [throw, throwThe, MonadExceptOf.throw] at h
  | setTag _ _ _ =>
      unfold Spec.runCode at h; dsimp only at h
      obtain ⟨_, _, h⟩ := bind_success h; obtain ⟨_, _, h⟩ := bind_success h
      obtain ⟨_, _, h⟩ := bind_success h; cases h; exact .inl (mkCode rfl rfl)

private def TopResultTy (allowCall : Option Name) (ty : ImpureType) (s : Spec.State .bits32) : Prop :=
  match s.frames with
  | [] =>
      match s.control with
      | .call f _ => allowCall = some f
      | .code sc _ => sc.result = some ty
      | .ret v _ => Spec.checkedValue v ty = .ok v
      | _ => False
  | f :: fs =>
      match (f :: fs).getLast (List.cons_ne_nil _ _) with
      | .bind sc _ _ _ => sc.result = some ty
      | _ => False

private theorem getLast_cons_cons {α : Type} (a b : α) (xs : List α) :
    (a :: b :: xs).getLast (List.cons_ne_nil _ _) = (b :: xs).getLast (List.cons_ne_nil _ _) := rfl

private theorem topResultTy_step {mod : Spec.Module} {allowCall : Option Name}
    {ty : ImpureType} {oracle : Spec.ExternalOracle .bits32}
    (hCallInfo : ∀ entry, allowCall = some entry →
      ∃ decl, mod.program.findDecl? entry = some decl ∧
        (mod.metaOf entry).initClass = .regular ∧
        ImpureType.ofExpr? decl.type = some ty)
    {s next : Spec.State .bits32}
    (hInv : TopResultTy allowCall ty s)
    (hStep : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle s = .inr next) :
    TopResultTy allowCall ty next := by
  have hAdv : Spec.advance mod (Spec.stickyRcPolicy .bits32) oracle s = .ok (.inr next) := by
    unfold Spec.step at hStep; split at hStep <;> cases hStep; assumption
  rcases s with ⟨ctrl, frames, rt⟩
  cases frames with
  | nil =>
      cases ctrl with
      | «initialize» _ _ _ | apply _ _ => cases hInv
      | ret _ _ =>
          simp only [Spec.advance] at hAdv
          obtain ⟨_, _, hAdv⟩ := bind_success hAdv; cases hAdv
      | call f xs =>
          dsimp only [TopResultTy] at hInv
          obtain ⟨decl, found, regular, repr⟩ := hCallInfo f hInv
          simp only [Spec.advance] at hAdv
          obtain ⟨_, hInvk, hDone⟩ := bind_success hAdv; cases hDone
          unfold Spec.invoke at hInvk
          rw [found] at hInvk
          obtain ⟨d0, hD0, hInvk⟩ := bind_success hInvk
          cases hD0
          obtain ⟨env, _, hInvk⟩ := bind_success hInvk
          rw [repr] at hInvk
          obtain ⟨r0, hR0, hInvk⟩ := bind_success hInvk
          cases hR0
          simp only [regular] at hInvk
          obtain ⟨_, _, hInvk⟩ := bind_success hInvk
          cases hVal : decl.value with
          | code body =>
              simp only [hVal, pure, Except.pure, Except.ok.injEq] at hInvk
              cases hInvk; exact rfl
          | extern attr =>
              simp only [hVal] at hInvk
              obtain ⟨args', _, hInvk⟩ := bind_success hInvk
              obtain ⟨⟨rt', v'⟩, hExt, hDone⟩ := bind_success hInvk
              cases hDone
              unfold Spec.external at hExt
              obtain ⟨_, _, hExt⟩ := Spec.bind_ok hExt
              unfold Spec.ask at hExt
              dsimp only at hExt
              split at hExt <;>
                (obtain ⟨reply, _, hM⟩ := Spec.bind_ok hExt
                 cases reply with
                 | refuse _ | panic _ => cases hM
                 | ok v0 h0 w0 rep0 =>
                     dsimp only at hM
                     obtain ⟨v1, hChk, hM⟩ := Spec.bind_ok hM
                     obtain ⟨_, _, hM⟩ := Spec.bind_ok hM
                     split at hM
                     · obtain ⟨_, _, hM⟩ := Spec.bind_ok hM
                       obtain ⟨_, _, hM⟩ := Spec.bind_ok hM
                       obtain ⟨_, _, hM⟩ := Spec.bind_ok hM
                       cases hM; exact checkedValue_idem hChk
                     · obtain ⟨_, _, hM⟩ := Spec.bind_ok hM
                       obtain ⟨_, _, hM⟩ := Spec.bind_ok hM
                       cases hM; exact checkedValue_idem hChk)
      | code sc k =>
          dsimp only [TopResultTy] at hInv
          simp only [Spec.advance] at hAdv
          obtain ⟨_, hRun, hDone⟩ := bind_success hAdv; cases hDone
          rcases runCode_frames_and_result hRun with
            ⟨hFr, hCode, hRet, hNoCall, hNoApp, hNoInit⟩ | ⟨x, t, tail, hFr⟩
          · rcases next with ⟨cN, fN, rN⟩
            dsimp only at hFr; subst fN
            cases cN with
            | «initialize» ns e xs => exact False.elim (hNoInit ns e xs rfl)
            | call f xs => exact False.elim (hNoCall f xs rfl)
            | apply fn xs => exact False.elim (hNoApp fn xs rfl)
            | code sc' k' => exact (hCode sc' k' rfl).trans hInv
            | ret v m => exact hRet v m rfl ty hInv
          · rcases next with ⟨cN, fN, rN⟩
            dsimp only at hFr; subst fN
            exact hInv
  | cons f fs =>
      dsimp only [TopResultTy] at hInv
      have hKeepCons : ∀ {top : Spec.Frame .bits32} {c' r'},
          TopResultTy allowCall ty ⟨c', top :: f :: fs, r'⟩ :=
        fun {_ _ _} => by simpa [TopResultTy, getLast_cons_cons] using hInv
      have hKeepSame : ∀ {c' r'}, TopResultTy allowCall ty ⟨c', f :: fs, r'⟩ :=
        fun {_ _} => hInv
      cases ctrl with
      | «initialize» ns e xs =>
          simp only [Spec.advance] at hAdv
          obtain ⟨_, hInit, hDone⟩ := bind_success hAdv; cases hDone
          unfold Spec.initNext at hInit
          cases ns with
          | nil => cases hInit; exact hKeepSame
          | cons hd tl =>
              dsimp only at hInit
              cases hIC : (mod.metaOf hd).initClass with
              | regular => simp [hIC, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hInit
              | ioInit =>
                  simp only [hIC] at hInit
                  obtain ⟨_, _, hInit⟩ := bind_success hInit
                  obtain ⟨_, _, hInit⟩ := bind_success hInit
                  obtain ⟨_, _, hInit⟩ := bind_success hInit
                  cases hInit; exact hKeepCons
              | simpleGround | closedLazy | initEffect | moduleInit =>
                  simp only [hIC] at hInit
                  obtain ⟨_, _, hInit⟩ := bind_success hInit
                  obtain ⟨_, _, hInit⟩ := bind_success hInit
                  obtain ⟨_, _, hInit⟩ := bind_success hInit
                  cases hInit; exact hKeepCons
      | call fn xs =>
          simp only [Spec.advance] at hAdv
          obtain ⟨_, hInvk, hDone⟩ := bind_success hAdv; cases hDone
          unfold Spec.invoke at hInvk
          obtain ⟨d, _, hInvk⟩ := bind_success hInvk
          obtain ⟨env, _, hInvk⟩ := bind_success hInvk
          obtain ⟨res, _, hInvk⟩ := bind_success hInvk
          have hFinish : ∀ {fr' : List (Spec.Frame .bits32)},
              (fr' = f :: fs ∨ ∃ top, fr' = top :: f :: fs) →
              (match d.value with
               | .code body =>
                   (pure (Spec.State.mk (.code (Spec.Scope.mk env [] (some res)) body) fr' rt) :
                     Spec.Exec (Spec.State .bits32))
               | .extern attr => do
                 let args ← d.params.mapM fun (p : Spec.Param) => Spec.need (env.lookup p.fvarId)
                 let req := Spec.Request.mk fn d.params res args (mod.metaOf fn).publicIO attr (mod.metaOf fn).resultMode
                 let (rt', v') ← Spec.external oracle req rt
                 pure ⟨.ret v' (mod.metaOf fn).resultMode, fr', rt'⟩) = .ok next →
              TopResultTy allowCall ty next := by
            intro fr' hShape hM
            have hForCtrl : ∀ {c' r'}, TopResultTy allowCall ty ⟨c', fr', r'⟩ := by
              rcases hShape with rfl | ⟨top, rfl⟩
              · exact fun {_ _} => hKeepSame
              · exact fun {_ _} => hKeepCons
            cases hDV : d.value with
            | code _ => simp only [hDV] at hM; cases hM; exact hForCtrl
            | extern _ =>
                simp only [hDV] at hM
                obtain ⟨_, _, hM⟩ := bind_success hM
                obtain ⟨⟨_, _⟩, _, hM⟩ := bind_success hM
                cases hM; exact hForCtrl
          dsimp only at hInvk
          cases hIC : (mod.metaOf fn).initClass with
          | simpleGround =>
              simp only [hIC] at hInvk
              obtain ⟨_, _, hInvk⟩ := bind_success hInvk
              cases hLk : rt.globals.lookup fn with
              | some _ => simp only [hLk] at hInvk; cases hInvk; exact hKeepSame
              | none =>
                  simp only [hLk] at hInvk
                  exact hFinish (.inr ⟨.cache fn, rfl⟩) hInvk
          | closedLazy =>
              simp only [hIC] at hInvk
              obtain ⟨_, _, hInvk⟩ := bind_success hInvk
              cases hLk : rt.globals.lookup fn with
              | some _ => simp only [hLk] at hInvk; cases hInvk; exact hKeepSame
              | none =>
                  simp only [hLk] at hInvk
                  obtain ⟨_, _, hInvk⟩ := bind_success hInvk
                  exact hFinish (.inr ⟨.cache fn, rfl⟩) hInvk
          | ioInit =>
              simp only [hIC] at hInvk
              obtain ⟨_, _, hInvk⟩ := bind_success hInvk
              cases hLk : rt.globals.lookup fn with
              | some _ => simp only [hLk] at hInvk; cases hInvk; exact hKeepSame
              | none => simp only [hLk] at hInvk; cases hInvk
          | regular | initEffect | moduleInit =>
              simp only [hIC] at hInvk
              obtain ⟨_, _, hInvk⟩ := bind_success hInvk
              exact hFinish (.inl rfl) hInvk
      | apply fn xs =>
          simp only [Spec.advance] at hAdv
          obtain ⟨_, hApp, hDone⟩ := bind_success hAdv; cases hDone
          unfold Spec.applyClosure at hApp
          obtain ⟨_, _, hApp⟩ := bind_success hApp
          obtain ⟨c, _, hApp⟩ := bind_success hApp
          cases hObj : c.object with
          | closure fn' arity fixed =>
              simp only [hObj] at hApp
              obtain ⟨_, _, hApp⟩ := bind_success hApp
              obtain ⟨_, _, hApp⟩ := bind_success hApp
              obtain ⟨_, _, hApp⟩ := bind_success hApp
              have hAfterH : ∀ (h' : Spec.Heap .bits32),
                  (if (fixed ++ xs).size < arity then
                      let pair := Spec.alloc h' (.closure fn' arity (fixed ++ xs))
                      (pure ({ control := .ret pair.2, frames := f :: fs, rt := { rt with heap := pair.1 } } : Spec.State .bits32) :
                        Spec.Exec (Spec.State .bits32))
                    else
                      let frames' := if arity < (fixed ++ xs).size then .apply ((fixed ++ xs).extract arity) :: f :: fs else f :: fs
                      pure { control := .call fn' ((fixed ++ xs).extract 0 arity), frames := frames', rt := { rt with heap := h' } }) = .ok next →
                  TopResultTy allowCall ty next := by
                intro h' hM
                split at hM
                · cases hM; exact hKeepSame
                · split at hM
                  · cases hM; exact hKeepCons
                  · cases hM; exact hKeepSame
              split at hApp
              · exact hAfterH _ hApp
              · obtain ⟨_, _, hApp⟩ := bind_success hApp
                obtain ⟨_, _, hApp⟩ := bind_success hApp
                exact hAfterH _ hApp
          | _ => simp [hObj, throw, throwThe, MonadExceptOf.throw] at hApp
      | code sc k =>
          simp only [Spec.advance] at hAdv
          obtain ⟨_, hRun, hDone⟩ := bind_success hAdv; cases hDone
          rcases runCode_frames_and_result hRun with ⟨hFr, _, _, _, _, _⟩ | ⟨x, t, tail, hFr⟩
          · rcases next with ⟨cN, fN, rN⟩; dsimp only at hFr; subst fN; exact hKeepSame
          · rcases next with ⟨cN, fN, rN⟩; dsimp only at hFr; subst fN; exact hKeepCons
      | ret v mode =>
          simp only [Spec.advance] at hAdv
          cases fs with
          | nil =>
              cases f with
              | bind sc x t k =>
                  obtain ⟨_, hCont, hDone⟩ := bind_success hAdv; cases hDone
                  obtain ⟨_, hEq⟩ := continueLet_shape hCont
                  rw [hEq]; exact hInv
              | apply _ | ground | cache _ | init _ _ _ _ _ => cases hInv
          | cons f2 fs2 =>
              have hTailInv : match (f2 :: fs2).getLast (List.cons_ne_nil _ _) with
                  | .bind sc _ _ _ => sc.result = some ty | _ => False := by
                simpa [getLast_cons_cons] using hInv
              cases f with
              | bind sc x t k =>
                  obtain ⟨_, hCont, hDone⟩ := bind_success hAdv; cases hDone
                  obtain ⟨_, hEq⟩ := continueLet_shape hCont
                  rw [hEq]; exact hTailInv
              | apply _ => cases hAdv; exact hTailInv
              | ground => obtain ⟨_, _, hDone⟩ := bind_success hAdv; cases hDone; exact hTailInv
              | cache _ => obtain ⟨_, _, hDone⟩ := bind_success hAdv; cases hDone; exact hTailInv
              | init _ _ _ _ _ => obtain ⟨_, _, hDone⟩ := bind_success hAdv; cases hDone; exact hTailInv

private theorem step_strip_bottom {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32}
    {fr0 : Spec.Frame .bits32}
    (hNotInit : match fr0 with | .init .. => False | _ => True)
    {c : Spec.Control .bits32} {fr : List (Spec.Frame .bits32)} {rt : Spec.Runtime .bits32}
    {next : Spec.State .bits32}
    (hNotRet : fr ≠ [] ∨ ∀ v m, c ≠ .ret v m)
    (hSt : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle ⟨c, fr ++ [fr0], rt⟩ = .inr next) :
    ∃ c' fr' rt', next = ⟨c', fr' ++ [fr0], rt'⟩ ∧
      Spec.step mod (Spec.stickyRcPolicy .bits32) oracle ⟨c, fr, rt⟩ = .inr ⟨c', fr', rt'⟩ := by
  have hAdv : Spec.advance mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨c, fr ++ [fr0], rt⟩ = .ok (.inr next) := by
    unfold Spec.step at hSt; split at hSt <;> cases hSt; assumption
  suffices hA : ∃ c' fr' rt', next = ⟨c', fr' ++ [fr0], rt'⟩ ∧
      Spec.advance mod (Spec.stickyRcPolicy .bits32) oracle
        ⟨c, fr, rt⟩ = .ok (.inr ⟨c', fr', rt'⟩) by
    obtain ⟨c', fr', rt', hEq, hAd⟩ := hA
    exact ⟨c', fr', rt', hEq, by simp [Spec.step, hAd]⟩
  cases c with
  | «initialize» ns e xs =>
      simp only [Spec.advance] at hAdv ⊢
      obtain ⟨_, hInit, hDone⟩ := bind_success hAdv; cases hDone
      unfold Spec.initNext at hInit ⊢
      cases ns with
      | nil =>
          cases hInit
          exact ⟨.call e xs, fr, rt, rfl, by simp [bind, Except.bind, pure, Except.pure]⟩
      | cons hd tl =>
          dsimp only at hInit ⊢
          cases hIC : (mod.metaOf hd).initClass with
          | regular => simp [hIC, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hInit
          | ioInit =>
              simp only [hIC] at hInit ⊢
              obtain ⟨fn, h1, hInit⟩ := bind_success hInit
              obtain ⟨d, h2, hInit⟩ := bind_success hInit
              obtain ⟨_, h3, hInit⟩ := bind_success hInit
              cases hInit
              exact ⟨_, .init hd .ioInit tl e xs :: fr, rt, rfl,
                by simp [h1, h2, h3, bind, Except.bind, pure, Except.pure]⟩
          | simpleGround | closedLazy | initEffect | moduleInit =>
              simp only [hIC, pure, Except.pure, bind, Except.bind] at hInit ⊢
              cases h2 : Spec.need (Program.findDecl? mod.program hd) with
              | error _ => simp [h2] at hInit
              | ok d =>
                  simp only [h2] at hInit ⊢
                  cases h3 : Spec.ensure Spec.Guard.fir (Spec.initSignature d) with
                  | error _ => simp [h3] at hInit
                  | ok _ =>
                      simp only [h3, Except.ok.injEq] at hInit ⊢
                      cases hInit
                      exact ⟨_, .init hd _ tl e xs :: fr, rt, rfl, rfl⟩
  | call f xs =>
      simp only [Spec.advance] at hAdv ⊢
      obtain ⟨_, hInvk, hDone⟩ := Spec.bind_ok hAdv; cases hDone
      suffices hI : ∃ c' fr' rt', next = ⟨c', fr' ++ [fr0], rt'⟩ ∧
          Spec.invoke mod oracle ⟨.call f xs, fr, rt⟩ f xs = .ok ⟨c', fr', rt'⟩ by
        obtain ⟨c', fr', rt', hEq, hOk⟩ := hI
        exact ⟨c', fr', rt', hEq, by simp [hOk, bind, Except.bind, pure, Except.pure]⟩
      unfold Spec.invoke at hInvk ⊢
      dsimp only at hInvk ⊢
      obtain ⟨d, h1, hInvk⟩ := Spec.bind_ok hInvk
      obtain ⟨env, h2, hInvk⟩ := Spec.bind_ok hInvk
      obtain ⟨res, h3, hInvk⟩ := Spec.bind_ok hInvk
      simp only [h1, h2, h3, bind, Except.bind]
      have hFinish : ∀ (frMid : List (Spec.Frame .bits32)),
          (match d.value with
           | .code b =>
               (pure ({ control := .code { env, result := some res } b, frames := frMid ++ [fr0], rt } :
                 Spec.State .bits32) : Spec.Exec (Spec.State .bits32))
           | .extern attr => do
             let args ← d.params.mapM fun (p : Spec.Param) => Spec.need (env.lookup p.fvarId)
             let req := Spec.Request.mk f d.params res args
               (mod.metaOf f).publicIO attr (mod.metaOf f).resultMode
             let (rt', v') ← Spec.external oracle req rt
             pure ⟨.ret v' (mod.metaOf f).resultMode, frMid ++ [fr0], rt'⟩) = .ok next →
          ∃ c' fr' rt', next = ⟨c', fr' ++ [fr0], rt'⟩ ∧
            (match d.value with
             | .code b =>
                 (pure ({ control := .code { env, result := some res } b, frames := frMid, rt } :
                   Spec.State .bits32) : Spec.Exec (Spec.State .bits32))
             | .extern attr => do
               let args ← d.params.mapM fun (p : Spec.Param) => Spec.need (env.lookup p.fvarId)
               let req := Spec.Request.mk f d.params res args
                 (mod.metaOf f).publicIO attr (mod.metaOf f).resultMode
               let (rt', v') ← Spec.external oracle req rt
               pure ⟨.ret v' (mod.metaOf f).resultMode, frMid, rt'⟩) =
              .ok ⟨c', fr', rt'⟩ := by
        intro frMid hM
        cases hDV : d.value with
        | code b =>
            simp only [hDV, pure, Except.pure, Except.ok.injEq] at hM ⊢
            cases hM; exact ⟨_, frMid, rt, rfl, rfl⟩
        | extern attr =>
            simp only [hDV] at hM ⊢
            obtain ⟨args', ha, hM⟩ := Spec.bind_ok hM
            obtain ⟨⟨rt', v'⟩, he, hM⟩ := Spec.bind_ok hM
            simp only [ha, he, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hM ⊢
            cases hM; exact ⟨_, frMid, rt', rfl, rfl⟩
      cases hIC : (mod.metaOf f).initClass with
      | simpleGround =>
          simp only [hIC] at hInvk ⊢
          obtain ⟨_, he, hInvk⟩ := Spec.bind_ok hInvk
          simp only [he]
          cases hLk : rt.globals.lookup f with
          | some v' =>
              simp only [hLk, pure, Except.pure, Except.ok.injEq] at hInvk ⊢
              cases hInvk; exact ⟨.ret v', fr, rt, rfl, rfl⟩
          | none =>
              simp only [hLk] at hInvk ⊢
              exact hFinish (.cache f :: fr) hInvk
      | closedLazy =>
          simp only [hIC] at hInvk ⊢
          obtain ⟨_, he, hInvk⟩ := Spec.bind_ok hInvk
          simp only [he]
          cases hLk : rt.globals.lookup f with
          | some v' =>
              simp only [hLk, pure, Except.pure, Except.ok.injEq] at hInvk ⊢
              cases hInvk; exact ⟨.ret v', fr, rt, rfl, rfl⟩
          | none =>
              simp only [hLk, show (DeclInitClass.closedLazy == DeclInitClass.ioInit) = false from rfl,
                Bool.false_eq_true, ↓reduceIte] at hInvk ⊢
              cases fr with
              | nil =>
                  cases fr0 with
                  | init _ _ _ _ _ => exact False.elim hNotInit
                  | _ =>
                      obtain ⟨_, he2, hInvk⟩ := Spec.bind_ok hInvk
                      simp only [List.nil_append] at he2
                      simp only [he2]
                      exact hFinish [.cache f] hInvk
              | cons hd tl =>
                  cases hd <;> (
                    obtain ⟨_, he2, hInvk⟩ := Spec.bind_ok hInvk
                    simp only [List.cons_append] at he2
                    simp only [he2]
                    exact hFinish (.cache f :: _ :: tl) hInvk)
      | ioInit =>
          simp only [hIC] at hInvk ⊢
          obtain ⟨_, he, hInvk⟩ := Spec.bind_ok hInvk
          simp only [he]
          cases hLk : rt.globals.lookup f with
          | some v' =>
              simp only [hLk, pure, Except.pure, Except.ok.injEq] at hInvk ⊢
              cases hInvk; exact ⟨.ret v', fr, rt, rfl, rfl⟩
          | none =>
              simp [hLk, show (DeclInitClass.ioInit == DeclInitClass.ioInit) = true from rfl,
                throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hInvk
      | regular =>
          simp only [hIC] at hInvk ⊢
          obtain ⟨_, he, hInvk⟩ := Spec.bind_ok hInvk
          simp only [he]
          exact hFinish fr hInvk
      | initEffect | moduleInit =>
          simp only [hIC] at hInvk ⊢
          cases fr with
          | nil =>
              cases fr0 with
              | init _ _ _ _ _ => exact False.elim hNotInit
              | _ =>
                  obtain ⟨_, he, hInvk⟩ := Spec.bind_ok hInvk
                  simp only [List.nil_append] at he
                  simp only [he]
                  exact hFinish [] hInvk
          | cons hd tl =>
              cases hd <;> (
                obtain ⟨_, he, hInvk⟩ := Spec.bind_ok hInvk
                simp only [List.cons_append] at he
                simp only [he]
                exact hFinish (_ :: tl) hInvk)
  | apply fn xs =>
      simp only [Spec.advance] at hAdv ⊢
      obtain ⟨_, hApp, hDone⟩ := Spec.bind_ok hAdv; cases hDone
      suffices hA' : ∃ c' fr' rt', next = ⟨c', fr' ++ [fr0], rt'⟩ ∧
          Spec.applyClosure mod ⟨.apply fn xs, fr, rt⟩ fn xs = .ok ⟨c', fr', rt'⟩ by
        obtain ⟨c', fr', rt', hEq, hOk⟩ := hA'
        exact ⟨c', fr', rt', hEq, by simp [hOk, bind, Except.bind, pure, Except.pure]⟩
      unfold Spec.applyClosure at hApp ⊢
      dsimp only at hApp ⊢
      obtain ⟨loc, h1, hApp⟩ := Spec.bind_ok hApp
      obtain ⟨cell, h2, hApp⟩ := Spec.bind_ok hApp
      simp only [h1, h2, bind, Except.bind]
      cases hObj : cell.object with
      | closure fn' arity fixed =>
          simp only [hObj] at hApp ⊢
          obtain ⟨d, h3, hApp⟩ := Spec.bind_ok hApp
          obtain ⟨_, h4, hApp⟩ := Spec.bind_ok hApp
          obtain ⟨_, h5, hApp⟩ := Spec.bind_ok hApp
          simp only [h3, h4, h5]
          have hPost : ∀ (h' : Spec.Heap .bits32),
              (if (fixed ++ xs).size < arity then
                  let pair := Spec.alloc h' (.closure fn' arity (fixed ++ xs))
                  (pure ({ control := .ret pair.2, frames := fr ++ [fr0], rt := { rt with heap := pair.1 } } :
                    Spec.State .bits32) : Spec.Exec (Spec.State .bits32))
                else
                  let frames := if arity < (fixed ++ xs).size then
                    .apply ((fixed ++ xs).extract arity) :: (fr ++ [fr0]) else fr ++ [fr0]
                  pure { control := .call fn' ((fixed ++ xs).extract 0 arity), frames, rt := { rt with heap := h' } }) =
                Except.ok next →
              ∃ c' fr' rt', next = ⟨c', fr' ++ [fr0], rt'⟩ ∧
                (if (fixed ++ xs).size < arity then
                    let pair := Spec.alloc h' (.closure fn' arity (fixed ++ xs))
                    (pure ({ control := .ret pair.2, frames := fr, rt := { rt with heap := pair.1 } } :
                      Spec.State .bits32) : Spec.Exec (Spec.State .bits32))
                  else
                    let frames := if arity < (fixed ++ xs).size then
                      .apply ((fixed ++ xs).extract arity) :: fr else fr
                    pure { control := .call fn' ((fixed ++ xs).extract 0 arity), frames, rt := { rt with heap := h' } }) =
                  Except.ok ⟨c', fr', rt'⟩ := by
            intro h' hM
            by_cases hLt : (fixed ++ xs).size < arity
            · simp only [hLt, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hM ⊢
              cases hM; exact ⟨_, fr, _, rfl, rfl⟩
            · simp only [hLt, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hM ⊢
              by_cases hGt : arity < (fixed ++ xs).size
              · simp only [hGt, ↓reduceIte] at hM ⊢; cases hM; exact ⟨_, .apply _ :: fr, _, rfl, rfl⟩
              · simp only [hGt, ↓reduceIte] at hM ⊢; cases hM; exact ⟨_, fr, _, rfl, rfl⟩
          by_cases hEx : cell.exclusive = true
          · simp only [hEx, ↓reduceIte, pure, Except.pure, bind, Except.bind] at hApp ⊢
            exact hPost _ hApp
          · simp only [hEx, Bool.false_eq_true, ↓reduceIte] at hApp ⊢
            obtain ⟨h7, hF, hApp⟩ := Spec.bind_ok hApp
            obtain ⟨h8, hR, hApp⟩ := Spec.bind_ok hApp
            simp only [hF, hR]
            exact hPost h8 hApp
      | _ => simp [hObj, throw, throwThe, MonadExceptOf.throw] at hApp
  | code sc k =>
      simp only [Spec.advance] at hAdv ⊢
      obtain ⟨_, hRun, hDone⟩ := Spec.bind_ok hAdv; cases hDone
      suffices hR : ∃ c' fr' rt', next = ⟨c', fr' ++ [fr0], rt'⟩ ∧
          Spec.runCode mod (Spec.stickyRcPolicy .bits32) ⟨.code sc k, fr, rt⟩ sc k =
            .ok ⟨c', fr', rt'⟩ by
        obtain ⟨c', fr', rt', hEq, hOk⟩ := hR
        exact ⟨c', fr', rt', hEq, by simp [hOk, bind, Except.bind, pure, Except.pure]⟩
      cases k with
      | «fun» _ _ h => nomatch h
      | unreach _ => simp [Spec.runCode, throw, throwThe, MonadExceptOf.throw] at hRun
      | «return» x =>
          unfold Spec.runCode at hRun ⊢
          obtain ⟨v0, h1, hRun⟩ := Spec.bind_ok hRun
          cases hRes : sc.result with
          | none =>
              simp only [hRes, h1, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hRun ⊢
              cases hRun; exact ⟨.ret v0, fr, rt, rfl, rfl⟩
          | some _ =>
              simp only [hRes] at hRun ⊢
              obtain ⟨v1, h2, hRun⟩ := Spec.bind_ok hRun
              simp only [h1, h2, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hRun ⊢
              cases hRun; exact ⟨.ret v1, fr, rt, rfl, rfl⟩
      | «let» d tail =>
          unfold Spec.runCode Spec.evalLet at hRun ⊢
          obtain ⟨t, h1, hRun⟩ := Spec.bind_ok hRun
          simp only [h1] at hRun ⊢
          have hCont : ∀ h0 v0,
              Spec.continueLet { control := .code sc (.let d tail), frames := fr ++ [fr0], rt := { rt with heap := h0 } }
                sc d.fvarId t tail v0 = .ok next →
              ∃ c' fr' rt', next = ⟨c', fr' ++ [fr0], rt'⟩ ∧
                Spec.continueLet { control := .code sc (.let d tail), frames := fr, rt := { rt with heap := h0 } }
                  sc d.fvarId t tail v0 = .ok ⟨c', fr', rt'⟩ := by
            intro h0 v0 hc
            unfold Spec.continueLet at hc ⊢
            obtain ⟨v', hChk, hc⟩ := Spec.bind_ok hc
            simp only [hChk, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hc ⊢
            cases hc; exact ⟨_, fr, _, rfl, rfl⟩
          cases hLv : d.value with
          | proj _ _ hP | const _ _ hP => nomatch hP
          | lit _ =>
              simp only [hLv] at hRun ⊢
              obtain ⟨pair, h2, hRun⟩ := Spec.bind_ok hRun
              simp only [h2, bind, Except.bind]
              exact hCont pair.1 pair.2 hRun
          | erased =>
              simp only [hLv, bind, Except.bind, pure, Except.pure] at hRun ⊢
              exact hCont _ _ hRun
          | oproj _ _ =>
              simp only [hLv] at hRun ⊢
              obtain ⟨v0, h2, hRun⟩ := Spec.bind_ok hRun
              obtain ⟨obj, h3, hRun⟩ := Spec.bind_ok hRun
              obtain ⟨w, h4, hRun⟩ := Spec.bind_ok hRun
              simp only [h2, h3, h4, bind, Except.bind, pure, Except.pure] at hRun ⊢
              exact hCont _ _ hRun
          | uproj _ _ =>
              simp only [hLv] at hRun ⊢
              obtain ⟨v0, h2, hRun⟩ := Spec.bind_ok hRun
              obtain ⟨obj, h3, hRun⟩ := Spec.bind_ok hRun
              obtain ⟨j, h4, hRun⟩ := Spec.bind_ok hRun
              obtain ⟨w0, h5, hRun⟩ := Spec.bind_ok hRun
              obtain ⟨w, h6, hRun⟩ := Spec.bind_ok hRun
              simp only [h2, h3, h4, h5, h6, bind, Except.bind, pure, Except.pure] at hRun ⊢
              exact hCont _ _ hRun
          | sproj _ _ _ =>
              simp only [hLv] at hRun ⊢
              cases t with
              | scalar _ =>
                  obtain ⟨v0, h2, hRun⟩ := Spec.bind_ok hRun
                  obtain ⟨obj, h3, hRun⟩ := Spec.bind_ok hRun
                  obtain ⟨w, h4, hRun⟩ := Spec.bind_ok hRun
                  simp only [h2, h3, h4, bind, Except.bind, pure, Except.pure] at hRun ⊢
                  exact hCont _ _ hRun
              | _ => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hRun
          | fap _ _ =>
              simp only [hLv] at hRun ⊢
              obtain ⟨vs, h2, hRun⟩ := Spec.bind_ok hRun
              simp only [h2, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hRun ⊢
              cases hRun; exact ⟨_, .bind sc d.fvarId t tail :: fr, rt, rfl, rfl⟩
          | pap _ _ =>
              simp only [hLv] at hRun ⊢
              obtain ⟨d', h2, hRun⟩ := Spec.bind_ok hRun
              obtain ⟨_, h3, hRun⟩ := Spec.bind_ok hRun
              obtain ⟨vs, h4, hRun⟩ := Spec.bind_ok hRun
              obtain ⟨_, h5, hRun⟩ := Spec.bind_ok hRun
              simp only [h2, h3, h4, h5, bind, Except.bind, pure, Except.pure] at hRun ⊢
              exact hCont _ _ hRun
          | fvar _ _ =>
              simp only [hLv] at hRun ⊢
              obtain ⟨fnv, h2, hRun⟩ := Spec.bind_ok hRun
              obtain ⟨vs, h3, hRun⟩ := Spec.bind_ok hRun
              simp only [h2, h3, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hRun ⊢
              cases hRun; exact ⟨_, .bind sc d.fvarId t tail :: fr, rt, rfl, rfl⟩
          | ctor info _ =>
              simp only [hLv] at hRun ⊢
              obtain ⟨_, h2, hRun⟩ := Spec.bind_ok hRun
              simp only [h2, bind, Except.bind]
              by_cases hRef : info.isRef = true
              · simp only [hRef, ↓reduceIte] at hRun ⊢
                obtain ⟨vs, h3, hRun⟩ := Spec.bind_ok hRun
                simp only [h3, bind, Except.bind, pure, Except.pure] at hRun ⊢
                exact hCont _ _ hRun
              · simp only [hRef, Bool.false_eq_true, ↓reduceIte] at hRun ⊢
                obtain ⟨v', h3, hRun⟩ := Spec.bind_ok hRun
                simp only [h3, bind, Except.bind, pure, Except.pure] at hRun ⊢
                exact hCont _ _ hRun
          | reset _ _ | reuse _ _ _ _ =>
              simp [hLv, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hRun
          | box _ _ =>
              simp only [hLv] at hRun ⊢
              obtain ⟨v0, h2, hRun⟩ := Spec.bind_ok hRun
              simp only [h2, bind, Except.bind]
              cases v0 with
              | scalar sv =>
                  obtain ⟨_, h3, hRun⟩ := Spec.bind_ok hRun
                  simp only [h3]
                  by_cases hTag : sv.type.boxIsTagged .bits32 = true
                  · simp only [hTag, ↓reduceIte] at hRun ⊢
                    obtain ⟨v', h4, hRun⟩ := Spec.bind_ok hRun
                    simp only [h4, bind, Except.bind, pure, Except.pure] at hRun ⊢
                    exact hCont _ _ hRun
                  · simp only [hTag, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind] at hRun ⊢
                    exact hCont _ _ hRun
              | _ => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hRun
          | unbox _ =>
              simp only [hLv] at hRun ⊢
              cases t with
              | scalar _ =>
                  obtain ⟨v0, h2, hRun⟩ := Spec.bind_ok hRun
                  obtain ⟨w, h3, hRun⟩ := Spec.bind_ok hRun
                  simp only [h2, h3, bind, Except.bind, pure, Except.pure] at hRun ⊢
                  exact hCont _ _ hRun
              | _ => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hRun
          | isShared _ =>
              simp only [hLv] at hRun ⊢
              obtain ⟨v0, h2, hRun⟩ := Spec.bind_ok hRun
              obtain ⟨loc, h3, hRun⟩ := Spec.bind_ok hRun
              obtain ⟨cell, h4, hRun⟩ := Spec.bind_ok hRun
              simp only [h2, h3, h4, bind, Except.bind, pure, Except.pure] at hRun ⊢
              exact hCont _ _ hRun
      | jp _ _ =>
          simp only [Spec.runCode, pure, Except.pure, Except.ok.injEq] at hRun ⊢
          cases hRun; exact ⟨_, fr, rt, rfl, rfl⟩
      | jmp _ _ =>
          unfold Spec.runCode at hRun ⊢
          obtain ⟨jc, h1, hRun⟩ := Spec.bind_ok hRun
          obtain ⟨vs, h2, hRun⟩ := Spec.bind_ok hRun
          obtain ⟨env', h3, hRun⟩ := Spec.bind_ok hRun
          simp only [h1, h2, h3, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hRun ⊢
          cases hRun; exact ⟨_, fr, rt, rfl, rfl⟩
      | cases _ =>
          unfold Spec.runCode at hRun ⊢; dsimp only at hRun ⊢
          obtain ⟨v0, h1, hRun⟩ := Spec.bind_ok hRun
          obtain ⟨tag, h2, hRun⟩ := Spec.bind_ok hRun
          obtain ⟨alt, h3, hRun⟩ := Spec.bind_ok hRun
          simp only [h1, h2, h3, bind, Except.bind]
          cases alt with
          | default _ =>
              simp only [pure, Except.pure, Except.ok.injEq] at hRun ⊢
              cases hRun; exact ⟨_, fr, rt, rfl, rfl⟩
          | alt _ _ _ hImp => nomatch hImp
          | ctorAlt info _ =>
              dsimp only at hRun ⊢
              obtain ⟨_, h4, hRun⟩ := Spec.bind_ok hRun
              simp only [h4, pure, Except.pure, Except.ok.injEq] at hRun ⊢
              cases hRun; exact ⟨_, fr, rt, rfl, rfl⟩
      | inc _ _ _ pers _ =>
          unfold Spec.runCode at hRun ⊢; dsimp only at hRun ⊢
          by_cases hP : pers = true
          · simp only [hP, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hRun ⊢
            cases hRun; exact ⟨_, fr, rt, rfl, rfl⟩
          · simp only [hP, Bool.false_eq_true, ↓reduceIte] at hRun ⊢
            obtain ⟨v0, h1, hRun⟩ := Spec.bind_ok hRun
            obtain ⟨h', h2, hRun⟩ := Spec.bind_ok hRun
            simp only [h1, h2, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hRun ⊢
            cases hRun; exact ⟨_, fr, _, rfl, rfl⟩
      | dec _ _ _ pers _ _ =>
          unfold Spec.runCode at hRun ⊢; dsimp only at hRun ⊢
          obtain ⟨_, h0, hRun⟩ := Spec.bind_ok hRun
          simp only [h0, bind, Except.bind]
          by_cases hP : pers = true
          · simp only [hP, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hRun ⊢
            cases hRun; exact ⟨_, fr, rt, rfl, rfl⟩
          · simp only [hP, Bool.false_eq_true, ↓reduceIte] at hRun ⊢
            obtain ⟨v0, h1, hRun⟩ := Spec.bind_ok hRun
            obtain ⟨h', h2, hRun⟩ := Spec.bind_ok hRun
            simp only [h1, h2, pure, Except.pure, Except.ok.injEq] at hRun ⊢
            cases hRun; exact ⟨_, fr, _, rfl, rfl⟩
      | del _ _ =>
          unfold Spec.runCode at hRun ⊢; dsimp only at hRun ⊢
          obtain ⟨v0, h1, hRun⟩ := Spec.bind_ok hRun
          simp only [h1, bind, Except.bind]
          cases v0 with
          | erased =>
              simp only [pure, Except.pure, Except.ok.injEq] at hRun ⊢
              cases hRun; exact ⟨_, fr, rt, rfl, rfl⟩
          | _ =>
              dsimp only at hRun ⊢
              obtain ⟨l, h2, hRun⟩ := Spec.bind_ok hRun
              obtain ⟨c, h3, hRun⟩ := Spec.bind_ok hRun
              simp only [h2, h3]
              cases hObj : c.object with
              | ctor _ =>
                  simp only [hObj] at hRun ⊢
                  obtain ⟨_, h4, hRun⟩ := Spec.bind_ok hRun
                  simp only [h4, pure, Except.pure, Except.ok.injEq] at hRun ⊢
                  cases hRun; exact ⟨_, fr, _, rfl, rfl⟩
              | _ => simp [hObj, throw, throwThe, MonadExceptOf.throw] at hRun
      | oset _ _ _ _ =>
          unfold Spec.runCode at hRun ⊢; dsimp only at hRun ⊢
          obtain ⟨v0, h1, hRun⟩ := Spec.bind_ok hRun
          simp only [h1, bind, Except.bind]
          cases v0 with
          | scalar _ => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hRun
          | _ =>
              dsimp only at hRun ⊢
              obtain ⟨obj, h2, hRun⟩ := Spec.bind_ok hRun
              obtain ⟨h', h3, hRun⟩ := Spec.bind_ok hRun
              simp only [bind, Except.bind, pure, Except.pure] at h3
              simp only [h2, h3, pure, Except.pure, Except.ok.injEq] at hRun ⊢
              cases hRun; exact ⟨_, fr, _, rfl, rfl⟩
      | uset _ _ _ _ =>
          unfold Spec.runCode at hRun ⊢; dsimp only at hRun ⊢
          obtain ⟨v0, h1, hRun⟩ := Spec.bind_ok hRun
          simp only [h1, bind, Except.bind]
          cases v0 with
          | scalar sv =>
              cases sv with
              | usize _ =>
                  dsimp only at hRun ⊢
                  obtain ⟨obj, h2, hRun⟩ := Spec.bind_ok hRun
                  obtain ⟨h', h3, hRun⟩ := Spec.bind_ok hRun
                  simp only [bind, Except.bind, pure, Except.pure] at h3
                  simp only [h2, h3, pure, Except.pure, Except.ok.injEq] at hRun ⊢
                  cases hRun; exact ⟨_, fr, _, rfl, rfl⟩
              | _ => simp [throw, throwThe, MonadExceptOf.throw] at hRun
          | _ => simp [throw, throwThe, MonadExceptOf.throw] at hRun
      | sset _ _ _ _ _ _ =>
          unfold Spec.runCode at hRun ⊢; dsimp only at hRun ⊢
          obtain ⟨v0, h1, hRun⟩ := Spec.bind_ok hRun
          simp only [h1, bind, Except.bind]
          cases v0 with
          | scalar _ =>
              dsimp only at hRun ⊢
              obtain ⟨_, h2, hRun⟩ := Spec.bind_ok hRun
              obtain ⟨obj, h3, hRun⟩ := Spec.bind_ok hRun
              obtain ⟨h', h4, hRun⟩ := Spec.bind_ok hRun
              simp only [h2, h3, h4, pure, Except.pure, Except.ok.injEq] at hRun ⊢
              cases hRun; exact ⟨_, fr, _, rfl, rfl⟩
          | _ => simp [throw, throwThe, MonadExceptOf.throw] at hRun
      | setTag _ _ _ =>
          unfold Spec.runCode at hRun ⊢; dsimp only at hRun ⊢
          obtain ⟨_, h1, hRun⟩ := bind_success hRun
          obtain ⟨obj, h2, hRun⟩ := bind_success hRun
          obtain ⟨h', h3, hRun⟩ := bind_success hRun; cases hRun
          exact ⟨_, fr, _, rfl, by simp [h1, h2, h3, bind, Except.bind, pure, Except.pure]⟩
  | ret v0 m0 =>
      cases fr with
      | nil =>
          rcases hNotRet with hNe | hNRet
          · exact False.elim (hNe rfl)
          · exact False.elim (hNRet v0 m0 rfl)
      | cons top rest =>
          simp only [List.cons_append, Spec.advance] at hAdv ⊢
          cases top with
          | bind s x t k =>
              obtain ⟨_, hCont, hDone⟩ := bind_success hAdv; cases hDone
              unfold Spec.continueLet at hCont ⊢
              obtain ⟨v', h1, hCont⟩ := bind_success hCont; cases hCont
              exact ⟨_, rest, rt, rfl, by simp [h1, bind, Except.bind, pure, Except.pure]⟩
          | apply xs => cases hAdv; exact ⟨_, rest, rt, rfl, rfl⟩
          | ground =>
              obtain ⟨h', h1, hDone⟩ := bind_success hAdv; cases hDone
              exact ⟨_, rest, { rt with heap := h' }, rfl, by simp [h1, bind, Except.bind, pure, Except.pure]⟩
          | cache f =>
              obtain ⟨rt', h1, hDone⟩ := bind_success hAdv; cases hDone
              exact ⟨_, rest, rt', rfl, by simp [h1, bind, Except.bind, pure, Except.pure]⟩
          | init n kind ns e xs =>
              obtain ⟨rt', h1, hDone⟩ := bind_success hAdv; cases hDone
              exact ⟨_, rest, rt', rfl, by simp [h1, bind, Except.bind, pure, Except.pure]⟩

end FirTalos.HostedSteps
