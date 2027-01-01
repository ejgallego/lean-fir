module

public import Fir.LeanIR.Spec
public import Fir.Wasm.Lower
import Fir.LeanIR.CoreBodies

@[expose] public section

namespace Fir.Compiler.CacheArity

open Lean Lean.Compiler Fir.LeanIR Fir.LeanIR.Spec Fir.Wasm

private theorem found_mem {p : ImpureProgram} {name : Name} {decl : LCNF.Decl .impure}
    (found : p.findDecl? name = some decl) : decl ∈ p.decls := by
  have found' : p.decls.find? (·.name == name) = some decl := by
    simpa [Program.findDecl?] using found
  exact Array.mem_of_find?_eq_some found'

private theorem args_fail {g : Check.Context} {ps : Array Param} {xs : Array Arg}
    (arity : (xs.size == ps.size) = false) : g.args ps xs = .error "arity" := by
  unfold Check.Context.args
  rw [arity]
  rfl

private theorem args_arity {g : Check.Context} {ps : Array Param} {xs : Array Arg}
    (ok : g.args ps xs = .ok ()) : xs.size = ps.size := by
  cases arity : (xs.size == ps.size) with
  | false =>
    have failed := args_fail (g := g) (ps := ps) (xs := xs) arity
    rw [failed] at ok
    contradiction
  | true => exact beq_iff_eq.mp arity

private theorem exceptBind_ok {α β : Type} {left : Except String α}
    {next : α → Except String β} {result : β}
    (ok : Except.bind left next = .ok result) :
    ∃ value, left = .ok value ∧ next value = .ok result := by
  cases left with
  | error e => simp [Except.bind] at ok
  | ok value => exact ⟨value, rfl, by simpa [Except.bind] using ok⟩

private theorem letDecl_fap_found {g : Check.Context} {t : ImpureType} {f : Name}
    {args : Array Arg}
    (ok : Check.letDecl g t (.fap f args) = .ok ()) :
    ∃ decl, g.program.findDecl? f = some decl := by
  cases lookup : g.program.findDecl? f with
  | none =>
    simp only [Check.letDecl, lookup] at ok
    cases ok
  | some decl => exact ⟨decl, rfl⟩

private theorem letDecl_fap_arity {g : Check.Context} {t : ImpureType} {f : Name}
    {args : Array Arg} {decl : LCNF.Decl .impure}
    (found : g.program.findDecl? f = some decl)
    (ok : Check.letDecl g t (.fap f args) = .ok ()) : args.size = decl.params.size := by
  simp only [Check.letDecl, found] at ok
  cases arity : g.args decl.params args with
  | error e =>
    rw [arity] at ok
    change Except.error e = .ok () at ok
    cases ok
  | ok _ => exact args_arity arity

/-- The structural checker rejects an empty application to every non-nullary
declaration, independently of the expression type annotation. -/
theorem checkedFap_nonempty {g : Check.Context} {t : ImpureType} {f : Name}
    {args : Array Arg} {decl : LCNF.Decl .impure}
    (found : g.program.findDecl? f = some decl)
    (checked : Check.letDecl g t (.fap f args) = .ok ())
    (nonempty : decl.params.isEmpty = false) : args.isEmpty = false := by
  have arity := letDecl_fap_arity found checked
  cases empty : args.isEmpty with
  | false => rfl
  | true =>
    have argsZero : args.size = 0 := by simpa [Array.isEmpty] using empty
    have paramsZero : decl.params.size = 0 := by omega
    have paramsEmpty : decl.params.isEmpty = true := by simpa [Array.isEmpty] using paramsZero
    rw [paramsEmpty] at nonempty
    cases nonempty

theorem regularDecl_nonempty (m : Fir.LeanIR.Spec.Module) (decl : LCNF.Decl .impure)
    (valid : m.validDecl decl = true)
    (regular : (m.metaOf decl.name).initClass = .regular) : decl.params.isEmpty = false := by
  have classNe : (DeclInitClass.regular == DeclInitClass.ioInit) = false := by decide
  simp [Module.validDecl, regular, classNe] at valid
  simp only [Id.run] at valid
  all_goals (try split at valid)
  all_goals (try split at valid)
  all_goals (try split at valid)
  all_goals (try split at valid)
  all_goals (try split at valid)
  all_goals simp_all
  all_goals
    change (!decl.params.isEmpty && !decide (decl.name ∈ m.initOrder)) = true at valid
    simp only [Bool.and_eq_true] at valid
    simpa using valid.1

private def afterLet (g : Check.Context) (d : LCNF.LetDecl .impure) (t : ImpureType) :
    Check.Context :=
  let tested := match d.value with
    | .isShared x => (d.fvarId, x) :: g.tested
    | _ => g.tested
  let vars := match d.value with
    | .oproj _ x | .uproj _ x | .sproj _ _ x => (x,.object) :: g.vars
    | _ => g.vars
  let persistent := if d.value.isPersistent then d.fvarId :: g.persistent else g.persistent
  { g with vars := (d.fvarId,Check.produced g.arch d.value t) :: vars, tested, persistent }

private theorem codeLet_parts {g : Check.Context} {d : LCNF.LetDecl .impure} {k : Code}
    (ok : Check.code g (.let d k) = .ok ()) :
    ∃ t, Check.classify d.type = .ok t ∧ Check.letDecl g t d.value = .ok () ∧
      Check.code (afterLet g d t) k = .ok () := by
  unfold Check.code at ok
  change Except.bind (Check.classify d.type) (fun t =>
    Except.bind (Check.letDecl g t d.value) (fun _ =>
      Check.code (afterLet g d t) k)) = .ok () at ok
  obtain ⟨t, typeOk, rest⟩ := exceptBind_ok ok
  obtain ⟨_, letOk, tailOk⟩ := exceptBind_ok rest
  exact ⟨t, typeOk, letOk, tailOk⟩

private theorem codeOset_tail {g : Check.Context} {x : FVarId} {slot : Nat}
    {y : Arg} {k : Code}
    (ok : Check.code g (.oset x slot y k) = .ok ()) : Check.code g k = .ok () := by
  unfold Check.code at ok
  simp only [bind, Except.bind] at ok
  repeat' (first | split at ok)
  all_goals first | assumption | cases ok

private theorem codeUset_tail {g : Check.Context} {x y : FVarId} {slot : Nat} {k : Code}
    (ok : Check.code g (.uset x slot y k) = .ok ()) : Check.code g k = .ok () := by
  unfold Check.code at ok
  simp only [bind, Except.bind] at ok
  repeat' (first | split at ok)
  all_goals first | assumption | cases ok

private theorem codeSset_tail {g : Check.Context} {x y : FVarId} {slot offset : Nat}
    {ty : Expr} {k : Code}
    (ok : Check.code g (.sset x slot offset y ty k) = .ok ()) : Check.code g k = .ok () := by
  unfold Check.code at ok
  simp only [bind, Except.bind] at ok
  repeat' (first | split at ok)
  all_goals first | assumption | cases ok

private theorem codeSetTag_tail {g : Check.Context} {x : FVarId} {tag : Nat} {k : Code}
    (ok : Check.code g (.setTag x tag k) = .ok ()) : Check.code g k = .ok () := by
  unfold Check.code at ok
  simp only [bind, Except.bind] at ok
  repeat' (first | split at ok)
  all_goals first | assumption | cases ok

private theorem codeInc_tail {g : Check.Context} {x : FVarId} {n : Nat}
    {check persistent : Bool} {k : Code}
    (ok : Check.code g (.inc x n check persistent k) = .ok ()) : Check.code g k = .ok () := by
  unfold Check.code at ok
  simp only [bind, Except.bind] at ok
  repeat' (first | split at ok)
  all_goals first | assumption | cases ok

private theorem codeDec_tail {g : Check.Context} {x : FVarId} {n : Nat}
    {check persistent : Bool} {count : Option Nat} {k : Code}
    (ok : Check.code g (.dec x n check persistent count k) = .ok ()) :
    Check.code g k = .ok () := by
  unfold Check.code at ok
  simp only [bind, Except.bind] at ok
  repeat' (first | split at ok)
  all_goals first | assumption | cases ok

private theorem codeDel_tail {g : Check.Context} {x : FVarId} {k : Code}
    (ok : Check.code g (.del x k) = .ok ()) : Check.code g k = .ok () := by
  unfold Check.code at ok
  simp only [bind, Except.bind] at ok
  repeat' (first | split at ok)
  all_goals first | assumption | cases ok

private def TargetNonempty (name : Name) (g : Check.Context) : Prop :=
  ∀ decl, g.program.findDecl? name = some decl → decl.params.isEmpty = false

private theorem addParams_program {g : Check.Context} {params : Array Param}
    {body : Check.Context} (ok : g.addParams params = .ok body) : body.program = g.program := by
  unfold Check.Context.addParams at ok
  cases vars : Array.foldlM
      (fun acc p => (fun t => (p.fvarId, t) :: acc) <$> Check.classify p.type) g.vars params with
  | error e => simp [vars] at ok; cases ok
  | ok vs =>
    simp [vars] at ok
    cases ok
    rfl

private theorem targetNonempty_of_program_eq {name : Name} {g₁ g₂ : Check.Context}
    (same : g₂.program = g₁.program) (ok : TargetNonempty name g₁) :
    TargetNonempty name g₂ := by
  intro decl found
  apply ok decl
  simpa [same] using found

private theorem codeJp_parts {g : Check.Context} {d : LCNF.FunDecl .impure} {k : Code}
    (ok : Check.code g (.jp d k) = .ok ()) :
    ∃ bodyCtx tailCtx, g.addParams d.params = .ok bodyCtx ∧
      (Check.code bodyCtx d.value = .ok () ∨
        ∃ refinedCtx, refinedCtx.program = g.program ∧
          Check.code refinedCtx d.value = .ok ()) ∧
      tailCtx.program = g.program ∧ Check.code tailCtx k = .ok () := by
  unfold Check.code at ok
  simp only [bind, Except.bind] at ok
  cases classified : Check.classify d.type with
  | error e => simp [classified] at ok
  | ok t =>
    cases resultOk : Check.requireThat (t == g.result) "join result" with
    | error e => simp [classified, resultOk] at ok
    | ok _ =>
      cases added : g.addParams d.params with
      | error e => simp [classified, resultOk, added] at ok
      | ok bodyCtx =>
        cases bodyOk : Check.code bodyCtx d.value with
        | ok _ =>
          let tailCtx := { g with joins := (d.fvarId, d.params, false) :: g.joins }
          simp [classified, resultOk, added, bodyOk] at ok
          exact ⟨bodyCtx, tailCtx, rfl, Or.inl bodyOk, by rfl, ok⟩
        | error first =>
          by_cases resetParams : Check.resetParams d.params = true
          · cases params : d.params.toList with
            | nil => simp [classified, resultOk, added, bodyOk, resetParams, params] at ok
            | cons x rest =>
              cases rest with
              | nil => simp [classified, resultOk, added, bodyOk, resetParams, params] at ok
              | cons b rest2 =>
                cases rest2 with
                | nil =>
                  let refinedCtx := { bodyCtx with tokens := (b.fvarId, x.fvarId) :: bodyCtx.tokens }
                  cases resetBodyOk : Check.code refinedCtx d.value with
                  | ok _ =>
                    let tailCtx := { g with joins := (d.fvarId, d.params, true) :: g.joins }
                    simp [classified, resultOk, added, bodyOk, resetParams, params,
                      refinedCtx, resetBodyOk] at ok
                    have bodySame := addParams_program added
                    exact ⟨bodyCtx, tailCtx, rfl,
                      Or.inr ⟨refinedCtx, bodySame, resetBodyOk⟩, by rfl, ok⟩
                  | error e => simp [classified, resultOk, added, bodyOk, resetParams,
                      params, refinedCtx, resetBodyOk] at ok
                | cons _ _ => simp [classified, resultOk, added, bodyOk, resetParams, params] at ok
          · simp [classified, resultOk, added, bodyOk, resetParams] at ok

private theorem codeCases_alts {g : Check.Context} {cs : LCNF.Cases .impure}
    (ok : Check.code g (.cases cs) = .ok ()) :
    Check.alternatives g cs.discr none cs.alts.toList = .ok () := by
  unfold Check.code at ok
  simp only [bind, Except.bind] at ok
  repeat' (first | split at ok)
  all_goals first | exact ok | cases ok

private theorem alternativesCtor_parts {g : Check.Context} {x : FVarId}
    {fallback : Option Nat} {info : LCNF.CtorInfo} {body : Code}
    {rest : List (LCNF.Alt .impure)}
    (ok : Check.alternatives g x fallback (.ctorAlt info body :: rest) = .ok ()) :
    Check.code (g.branch x info.cidx info.isRef) body = .ok () ∧
      Check.alternatives g x
        (if ((g.tested.lookup x).isSome || (g.tokens.lookup x).isSome) && info.cidx ≤ 1
          then some (1 - info.cidx) else fallback) rest = .ok () := by
  unfold Check.alternatives at ok
  change Except.bind (Check.code (g.branch x info.cidx info.isRef) body)
    (fun _ => Check.alternatives g x
      (if ((g.tested.lookup x).isSome || (g.tokens.lookup x).isSome) && info.cidx ≤ 1
        then some (1 - info.cidx) else fallback) rest) = .ok () at ok
  obtain ⟨u, codeOk, restOk⟩ := exceptBind_ok ok
  cases u
  exact ⟨by simpa using codeOk, by simpa using restOk⟩

private theorem alternativesDefault_parts {g : Check.Context} {x : FVarId}
    {fallback : Option Nat} {body : Code} {rest : List (LCNF.Alt .impure)}
    (ok : Check.alternatives g x fallback (.default body :: rest) = .ok ()) :
    Check.code (match fallback with | some n => g.branch x n false | none => g) body = .ok () ∧
      Check.alternatives g x fallback rest = .ok () := by
  cases fallback with
  | none =>
    unfold Check.alternatives at ok
    change Except.bind (Check.code g body)
      (fun _ => Check.alternatives g x none rest) = .ok () at ok
    obtain ⟨u, codeOk, restOk⟩ := exceptBind_ok ok
    cases u
    exact ⟨codeOk, by simpa using restOk⟩
  | some n =>
    unfold Check.alternatives at ok
    change Except.bind (Check.code (g.branch x n false) body)
      (fun _ => Check.alternatives g x (some n) rest) = .ok () at ok
    obtain ⟨u, codeOk, restOk⟩ := exceptBind_ok ok
    cases u
    exact ⟨codeOk, by simpa using restOk⟩

mutual
private inductive NoNullaryCall (name : Name) : Code → Prop where
  | letCode {d : LCNF.LetDecl .impure} {k : Code}
      (head : (match d.value with
        | .fap f args => f ≠ name ∨ args.size ≠ 0
        | _ => True)) (tail : NoNullaryCall name k) :
      NoNullaryCall name (.let d k)
  | jpCode {d : LCNF.FunDecl .impure} {k : Code}
      (body : NoNullaryCall name d.value) (tail : NoNullaryCall name k) :
      NoNullaryCall name (.jp d k)
  | casesCode {cs : LCNF.Cases .impure}
      (alts : ∀ alt ∈ cs.alts, NoNullaryCallAlt name alt) :
      NoNullaryCall name (.cases cs)
  | incCode {x : FVarId} {n : Nat} {check persistent : Bool} {k : Code}
      (tail : NoNullaryCall name k) : NoNullaryCall name (.inc x n check persistent k)
  | decCode {x : FVarId} {n : Nat} {check persistent : Bool} {count : Option Nat} {k : Code}
      (tail : NoNullaryCall name k) :
      NoNullaryCall name (.dec x n check persistent count k)
  | osetCode {x : FVarId} {slot : Nat} {y : Arg} {k : Code}
      (tail : NoNullaryCall name k) : NoNullaryCall name (.oset x slot y k)
  | usetCode {x : FVarId} {slot : Nat} {y : FVarId} {k : Code}
      (tail : NoNullaryCall name k) : NoNullaryCall name (.uset x slot y k)
  | ssetCode {x : FVarId} {slot offset : Nat} {y : FVarId} {ty : Expr} {k : Code}
      (tail : NoNullaryCall name k) : NoNullaryCall name (.sset x slot offset y ty k)
  | setTagCode {x : FVarId} {tag : Nat} {k : Code}
      (tail : NoNullaryCall name k) : NoNullaryCall name (.setTag x tag k)
  | delCode {x : FVarId} {k : Code}
      (tail : NoNullaryCall name k) : NoNullaryCall name (.del x k)
  | jmpCode {j : FVarId} {args : Array Arg} : NoNullaryCall name (.jmp j args)
  | returnCode {x : FVarId} : NoNullaryCall name (.return x)
  | unreachCode {ty : Expr} : NoNullaryCall name (.unreach ty)

private inductive NoNullaryCallAlt (name : Name) : LCNF.Alt .impure → Prop where
  | ctorAltCode {info : LCNF.CtorInfo} {k : Code}
      (body : NoNullaryCall name k) : NoNullaryCallAlt name (.ctorAlt info k)
  | defaultCode {k : Code}
      (body : NoNullaryCall name k) : NoNullaryCallAlt name (.default k)
end

private theorem checkedCode_noNullary (name : Name) (g : Check.Context)
    (target : TargetNonempty name g) (code : Code)
    (checked : Check.code g code = .ok ()) : NoNullaryCall name code := by
  let motiveAlt : LCNF.Alt .impure → Prop := fun alt =>
    ∀ ctx, TargetNonempty name ctx → Check.code ctx alt.getCode = .ok () →
      NoNullaryCallAlt name alt
  let motiveFun : (decl : LCNF.FunDecl .impure) → Prop := fun decl =>
    ∀ ctx, TargetNonempty name ctx → Check.code ctx decl.value = .ok () →
      NoNullaryCall name decl.value
  let motiveCases : (cs : LCNF.Cases .impure) → Prop := fun cs =>
    ∀ ctx, TargetNonempty name ctx →
      Check.alternatives ctx cs.discr none cs.alts.toList = .ok () →
        NoNullaryCall name (.cases cs)
  let motiveCode : (c : Code) → Prop := fun c =>
    ∀ ctx, TargetNonempty name ctx → Check.code ctx c = .ok () → NoNullaryCall name c
  let motiveArray : Array (LCNF.Alt .impure) → Prop := fun alts =>
    ∀ ctx x fallback, TargetNonempty name ctx →
      Check.alternatives ctx x fallback alts.toList = .ok () →
        ∀ alt ∈ alts, NoNullaryCallAlt name alt
  let motiveList : List (LCNF.Alt .impure) → Prop := fun alts =>
    ∀ ctx x fallback, TargetNonempty name ctx →
      Check.alternatives ctx x fallback alts = .ok () →
        ∀ alt ∈ alts, NoNullaryCallAlt name alt
  have recProof := Lean.Compiler.LCNF.Code.rec
      (motive_1 := motiveAlt) (motive_2 := motiveFun) (motive_3 := motiveCases)
      (motive_4 := motiveCode) (motive_5 := motiveArray) (motive_6 := motiveList)
      (by intro ctorName params body h bodyIH ctx nonempty bodyOk; nomatch h)
      (by intro info body h bodyIH ctx nonempty bodyOk
          rw [Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt] at bodyOk
          exact NoNullaryCallAlt.ctorAltCode (bodyIH ctx nonempty bodyOk))
      (by intro body bodyIH ctx nonempty bodyOk
          rw [Fir.LeanIR.CoreBodies.alt_getCode_default] at bodyOk
          exact NoNullaryCallAlt.defaultCode (bodyIH ctx nonempty bodyOk))
      (by intro fvar binder params ty body bodyIH ctx nonempty bodyOk
          rw [Fir.LeanIR.CoreBodies.funDecl_value_mk] at bodyOk ⊢
          exact bodyIH ctx nonempty bodyOk)
      (by intro typeName resultType discr alts altsIH ctx nonempty altsOk
          rw [Fir.LeanIR.CoreBodies.cases_discr_mk, Fir.LeanIR.CoreBodies.cases_alts_mk] at altsOk
          exact NoNullaryCall.casesCode (by
            rw [Fir.LeanIR.CoreBodies.cases_alts_mk]
            exact altsIH ctx discr none nonempty altsOk))
      (by intro d k tailIH ctx nonempty codeOk
          obtain ⟨t, _, letOk, tailOk⟩ := codeLet_parts codeOk
          have nextNonempty : TargetNonempty name (afterLet ctx d t) :=
            targetNonempty_of_program_eq rfl nonempty
          have tailSafe := tailIH (afterLet ctx d t) nextNonempty tailOk
          cases rhs : d.value with
          | fap f args =>
            have fapOk : Check.letDecl ctx t (.fap f args) = .ok () := by simpa [rhs] using letOk
            have head : f ≠ name ∨ args.size ≠ 0 := by
              by_cases same : f = name
              · subst f
                obtain ⟨called, found⟩ := letDecl_fap_found fapOk
                have calledNonempty := nonempty called found
                have argsNonempty := checkedFap_nonempty found fapOk calledNonempty
                exact Or.inr (by
                  intro zero
                  have empty : args.isEmpty = true := by simpa [Array.isEmpty] using zero
                  rw [empty] at argsNonempty
                  cases argsNonempty)
              · exact Or.inl same
            have headFull : (match d.value with
              | .fap f args => f ≠ name ∨ args.size ≠ 0
              | _ => True) := by simpa [rhs] using head
            exact NoNullaryCall.letCode headFull tailSafe
          | _ => exact NoNullaryCall.letCode (by simp [rhs]) tailSafe)
      (by intro d k h declIH tailIH ctx nonempty codeOk; nomatch h)
      (by intro d k declIH tailIH ctx nonempty codeOk
          obtain ⟨bodyCtx, tailCtx, addOk, bodyOk, tailSame, tailOk⟩ := codeJp_parts codeOk
          have bodyNonempty := targetNonempty_of_program_eq (addParams_program addOk) nonempty
          have bodySafe : NoNullaryCall name d.value := by
            rcases bodyOk with normal | ⟨refined, refinedSame, reset⟩
            · exact declIH bodyCtx bodyNonempty normal
            · exact declIH refined (targetNonempty_of_program_eq refinedSame nonempty) reset
          have tailSafe := tailIH tailCtx (targetNonempty_of_program_eq tailSame nonempty) tailOk
          exact NoNullaryCall.jpCode bodySafe tailSafe)
      (by intro fvar args ctx nonempty checked; exact NoNullaryCall.jmpCode (name := name))
      (by intro cs casesIH ctx nonempty checked
          exact casesIH ctx nonempty (codeCases_alts checked))
      (by intro fvar ctx nonempty checked; exact NoNullaryCall.returnCode (name := name))
      (by intro ty ctx nonempty checked; exact NoNullaryCall.unreachCode (name := name))
      (by intro x slot y k h tailIH ctx nonempty checked
          exact NoNullaryCall.osetCode (tailIH ctx nonempty (codeOset_tail checked)))
      (by intro x slot y k h tailIH ctx nonempty checked
          exact NoNullaryCall.usetCode (tailIH ctx nonempty (codeUset_tail checked)))
      (by intro x slot offset y ty k h tailIH ctx nonempty checked
          exact NoNullaryCall.ssetCode (tailIH ctx nonempty (codeSset_tail checked)))
      (by intro x tag k h tailIH ctx nonempty checked
          exact NoNullaryCall.setTagCode (tailIH ctx nonempty (codeSetTag_tail checked)))
      (by intro x n check persistent k h tailIH ctx nonempty checked
          exact NoNullaryCall.incCode (tailIH ctx nonempty (codeInc_tail checked)))
      (by intro x n check persistent count k h tailIH ctx nonempty checked
          exact NoNullaryCall.decCode (tailIH ctx nonempty (codeDec_tail checked)))
      (by intro x k h tailIH ctx nonempty checked
          exact NoNullaryCall.delCode (tailIH ctx nonempty (codeDel_tail checked)))
      (by intro alts listIH ctx x fallback nonempty altsOk alt mem
          exact listIH ctx x fallback nonempty altsOk alt (by simpa using mem))
      (by intro ctx x fallback nonempty altsOk alt mem; cases mem)
      (by intro head tail headIH tailIH ctx x fallback nonempty altsOk alt mem
          cases head with
          | ctorAlt info body =>
            obtain ⟨bodyOk, restOk⟩ := alternativesCtor_parts altsOk
            have headSafe := headIH (ctx.branch x info.cidx info.isRef) nonempty
              (by rwa [Fir.LeanIR.CoreBodies.alt_getCode_ctorAlt])
            let next := if ((ctx.tested.lookup x).isSome || (ctx.tokens.lookup x).isSome) && info.cidx ≤ 1
              then some (1 - info.cidx) else fallback
            have restSafe := tailIH ctx x next nonempty restOk
            rcases (List.mem_cons.mp mem) with eq | tailMem
            · subst alt; exact headSafe
            · exact restSafe alt tailMem
          | default body =>
            obtain ⟨bodyOk, restOk⟩ := alternativesDefault_parts altsOk
            cases fallback with
            | none =>
              have headSafe := headIH ctx nonempty (by simpa [Fir.LeanIR.CoreBodies.alt_getCode_default] using bodyOk)
              have restSafe := tailIH ctx x none nonempty (by simpa using restOk)
              rcases (List.mem_cons.mp mem) with eq | tailMem
              · subst alt; exact headSafe
              · exact restSafe alt tailMem
            | some n =>
              let branchCtx := ctx.branch x n false
              have branchSame : branchCtx.program = ctx.program := by rfl
              have headSafe := headIH branchCtx
                (targetNonempty_of_program_eq branchSame nonempty)
                (by simpa [branchCtx, Fir.LeanIR.CoreBodies.alt_getCode_default] using bodyOk)
              have restSafe := tailIH ctx x (some n) nonempty (by simpa using restOk)
              rcases (List.mem_cons.mp mem) with eq | tailMem
              · subst alt; exact headSafe
              · exact restSafe alt tailMem
          | alt ctor ps body h => nomatch h)
      code
  exact recProof g target checked


private theorem notMem_addUniqueName {name added : Name} {names : Array Name}
    (notMem : name ∉ names) (different : added ≠ name) :
    name ∉ Fir.Wasm.addUniqueName names added := by
  unfold Fir.Wasm.addUniqueName
  split
  · exact notMem
  · simp only [Array.mem_push, not_or]
    exact ⟨notMem, fun eq => different eq.symm⟩

private theorem collectCode_notMem (name : Name) (names : Array Name) (code : Code)
    (safe : NoNullaryCall name code) (notMem : name ∉ names) :
    name ∉ Fir.Wasm.collectCachedCallsCode names code := by
  let motiveCode : (c : Code) → NoNullaryCall name c → Prop := fun c _ =>
    ∀ ns, name ∉ ns → name ∉ Fir.Wasm.collectCachedCallsCode ns c
  let motiveAlt : (a : LCNF.Alt .impure) → NoNullaryCallAlt name a → Prop := fun a _ =>
    ∀ ns, name ∉ ns → name ∉ Fir.Wasm.collectCachedCallsAlt ns a
  have all := NoNullaryCall.rec
      (motive_1 := motiveCode) (motive_2 := motiveAlt)
      (letCode := by
        intro d k head tail ih ns absent
        cases rhs : d.value with
        | fap f args =>
          have head' : f ≠ name ∨ args.size ≠ 0 := by simpa [rhs] using head
          by_cases empty : args.isEmpty
          · have argsZero : args.size = 0 := by simpa [Array.isEmpty] using empty
            have different : f ≠ name := by
              rcases head' with same | positive
              · exact same
              · omega
            have after := ih (Fir.Wasm.addUniqueName ns f) (notMem_addUniqueName absent different)
            simpa [Fir.Wasm.collectCachedCallsCode, rhs, empty] using after
          · have after := ih ns absent
            simpa [Fir.Wasm.collectCachedCallsCode, rhs, empty] using after
        | _ =>
          have after := ih ns absent
          simpa [Fir.Wasm.collectCachedCallsCode, rhs] using after)
      (jpCode := by
        intro d k body tail ihBody ihTail ns absent
        have afterBody := ihBody ns absent
        have afterTail := ihTail (Fir.Wasm.collectCachedCallsCode ns d.value) afterBody
        simpa [Fir.Wasm.collectCachedCallsCode] using afterTail)
      (casesCode := by
        intro cs alts ih ns absent
        have foldNotMem : name ∉ cs.alts.attach.foldl
            (fun acc alt => Fir.Wasm.collectCachedCallsAlt acc alt.val) ns := by
          apply Array.foldl_induction (motive := fun _ acc => name ∉ acc)
          · exact absent
          · intro i acc previous
            exact ih (cs.alts.attach[i].val) cs.alts.attach[i].property acc previous
        simpa [Fir.Wasm.collectCachedCallsCode] using foldNotMem)
      (incCode := by
        intro x n check persistent k tail ih ns absent
        simpa [Fir.Wasm.collectCachedCallsCode] using ih ns absent)
      (decCode := by
        intro x n check persistent count k tail ih ns absent
        simpa [Fir.Wasm.collectCachedCallsCode] using ih ns absent)
      (osetCode := by
        intro x slot y k tail ih ns absent
        simpa [Fir.Wasm.collectCachedCallsCode] using ih ns absent)
      (usetCode := by
        intro x slot y k tail ih ns absent
        simpa [Fir.Wasm.collectCachedCallsCode] using ih ns absent)
      (ssetCode := by
        intro x slot offset y ty k tail ih ns absent
        simpa [Fir.Wasm.collectCachedCallsCode] using ih ns absent)
      (setTagCode := by
        intro x tag k tail ih ns absent
        simpa [Fir.Wasm.collectCachedCallsCode] using ih ns absent)
      (delCode := by
        intro x k tail ih ns absent
        simpa [Fir.Wasm.collectCachedCallsCode] using ih ns absent)
      (jmpCode := by intro j args ns absent; simpa [Fir.Wasm.collectCachedCallsCode] using absent)
      (returnCode := by intro x ns absent; simpa [Fir.Wasm.collectCachedCallsCode] using absent)
      (unreachCode := by intro ty ns absent; simpa [Fir.Wasm.collectCachedCallsCode] using absent)
      (ctorAltCode := by
        intro info k body ih ns absent
        simpa [Fir.Wasm.collectCachedCallsAlt] using ih ns absent)
      (defaultCode := by
        intro k body ih ns absent
        simpa [Fir.Wasm.collectCachedCallsAlt] using ih ns absent)
      safe
  exact all names notMem

/-- A regular declaration cannot be selected as a cached initializer: the
checker requires every call to have the declaration's exact nonzero arity. -/
theorem regular_not_cached (m : Fir.LeanIR.Spec.Module) (entry : Name)
    {decl : LCNF.Decl .impure}
    (checked : Fir.LeanIR.Spec.checkModule .bits32 m = true)
    (found : m.program.findDecl? entry = some decl)
    (regular : (m.metaOf entry).initClass = .regular) :
    entry ∉ Fir.Wasm.cachedDeclarationNames m.program := by
  have wf := Fir.LeanIR.Spec.checkModule_sound checked
  have targetMember := found_mem found
  have valid := wf.metadata decl targetMember
  have lookupShape : m.program.decls.find? (·.name == entry) = some decl := by
    simpa [Program.findDecl?] using found
  have nameBeq : (decl.name == entry) = true :=
    Array.find?_some (p := fun d : LCNF.Decl .impure => d.name == entry) lookupShape
  have nameEq : decl.name = entry := beq_iff_eq.mp nameBeq
  have regularDecl : (m.metaOf decl.name).initClass = .regular := by simpa [nameEq] using regular
  have declNonempty := regularDecl_nonempty m decl valid regularDecl
  unfold Fir.Wasm.cachedDeclarationNames
  dsimp only
  have calledAbsent : entry ∉ m.program.decls.foldl (init := #[]) (fun names decl =>
      match decl.value with
      | .code code => Fir.Wasm.collectCachedCallsCode names code
      | .extern _ => names) := by
    apply Array.foldl_induction (motive := fun _ names => entry ∉ names)
    · simp
    · intro i names absent
      let current : LCNF.Decl .impure := m.program.decls[i]
      have member : current ∈ m.program.decls := by
        simp [current]
      obtain ⟨t, g, _, paramsOk, bodyOk⟩ := wf.typed.declarations current member
      cases value : current.value with
      | extern attr =>
        simpa [value, current] using absent
      | code body =>
        have checkedBody : Check.code g body = .ok () := by simpa [value] using bodyOk
        have gSame : g.program = m.program := by
          simpa [Check.Context.addParams] using addParams_program paramsOk
        have target : TargetNonempty entry g := by
          intro targetDecl lookup
          have lookup' : m.program.findDecl? entry = some targetDecl := by
            simpa [gSame] using lookup
          have same : targetDecl = decl := Option.some.inj (lookup'.symm.trans found)
          simpa [same] using declNonempty
        have safe := checkedCode_noNullary entry g target body checkedBody
        have nextAbsent := collectCode_notMem entry names body safe absent
        simpa [value, current] using nextAbsent
  apply Array.foldl_induction (motive := fun _ names => entry ∉ names)
  · exact calledAbsent
  · intro i names absent
    let current : LCNF.Decl .impure := m.program.decls[i]
    have member : current ∈ m.program.decls := by simp [current]
    change entry ∉ (if Fir.Wasm.isCachedConstantDecl current then
      if names.contains current.name then names else names.push current.name
    else names)
    split
    · rename_i hConst
      split
      · exact absent
      · intro hMem
        rcases Array.mem_push.mp hMem with hOld | hEq
        · exact absent hOld
        · have curValid := wf.metadata current member
          have curRegular : (m.metaOf current.name).initClass = .regular := by
            simpa [hEq] using regular
          have curNonempty := regularDecl_nonempty m current curValid curRegular
          unfold Fir.Wasm.isCachedConstantDecl at hConst
          cases hVal : current.value with
          | extern _ => simp [hVal] at hConst
          | code _ => simp [hVal, curNonempty] at hConst
    · exact absent

end Fir.Compiler.CacheArity
