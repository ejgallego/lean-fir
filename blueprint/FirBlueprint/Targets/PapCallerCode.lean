import FirBlueprint.Targets.PapCompileInversion
import FirBlueprint.Targets.PapNamedPrefix
import FirBlueprint.Targets.ExceptBind

/-!
# The actual caller instructions

Split an adapted caller at the PAP, optional increment and named call.
The numeric hop specifies the argument compilers and resolved calls.
Uniqueness of those results identifies the prefix and leaves the real
adapted continuation, even when the surrounding function has labels.
-/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

variable {s : MachineState} {fn : Name} {d : LCNF.Decl .impure} {ks : Array AbiKind}
  {caps : Array Value} {a : Capture s fn d ks caps} {h : NamedHop a}
  {n : UInt64} {p : NumericHop h n} {target : Wasm.Program}

variable {ctx : Fir.Wasm.Context} {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
  {labels : LabelContext}

/-- Read the partial argument row, call index and destination from the adapter. -/
theorem Capture.adaptedPap (a : Capture s fn d ks caps)
    (program : ctx.program = s.program)
    (code : CodeAdapted ctx sm sf labels (.let a.decl a.cont) target) :
    ∃ raw fields captures pap slot kind rest,
      letValueKind a.decl = .ok kind ∧
      compilePartialArguments ctx d a.args = .ok (raw, fields) ∧
      instructions sm sf labels raw = .ok captures ∧
      callIndex? sm (.runtime (.partialApply fn d.params.size caps.size fields kind)) = some pap ∧
      findFVar? (functionBindings sf) a.decl.fvarId = some slot ∧
      CodeAdapted ctx sm sf labels a.cont rest ∧
      target = captures ++ .call pap :: .localSet slot :: rest := by
  obtain ⟨_, _, _, rest, slot, compiled, more, numeric, restEq, pos, rfl⟩ :=
    CodeAdapted.let_eq code
  obtain ⟨_, kind, raw, fields, found, checked, _, partials, rfl⟩ :=
    papCompile_invert a.pap compiled
  rw [program] at found
  cases Option.some.inj (a.found.symm.trans found)
  obtain ⟨pre, i, args, name, rfl⟩ := instructions_append_call_eq numeric
  rw [← evalArgs_size_of_ok a.read] at name
  refine ⟨raw, fields, pre, i, slot, kind, rest, ?_, partials, args, name, pos,
    ⟨_, more, restEq⟩, by simp⟩
  simpa only [letValueKind, a.pap] using checked

/-- A direct pass needs no instructions. A retaining pass pays exactly
the increment indicated by the source. -/
theorem Pass.adapted {before : MachineState} (pass : Pass a before)
    {decl : LCNF.LetDecl .impure} {k : LCNF.Code .impure} {slot : Nat} {ck : AbiKind}
    (control : before.control = .code (.let decl k))
    (aligned : LocalLayoutAligned ctx sf)
    (binder : findFVar? (functionBindings sf) a.decl.fvarId = some slot)
    (closure : Fir.Wasm.getLocal ctx a.decl.fvarId = .ok (.localGet a.decl.fvarId, ck))
    (code : CodeAdapted ctx sm sf labels a.cont target) :
    ∃ retain rest, PassCode a sm slot retain ∧
      CodeAdapted ctx sm sf labels (.let decl k) rest ∧ target = retain ++ rest := by
  cases pass with
  | direct =>
    have direct := control
    change Control.code a.cont = .code (.let decl k) at direct
    rw [Control.code.inj direct] at code
    exact ⟨[], target, by simp [PassCode, control], code, rfl⟩
  | @retain amount check cont rt pc inc =>
    have input := pc
    change Control.code a.cont = .code _ at input
    change Control.code cont = .code _ at control
    rw [Control.code.inj input, Control.code.inj control] at code
    obtain ⟨_, idx, rest, hit, _, name, next, rfl⟩ := CodeAdapted.inc_eq aligned closure code
    cases Option.some.inj (binder.symm.trans hit)
    refine ⟨[.localGet slot, .call idx], rest, ?_, next, rfl⟩
    simp only [PassCode, pc]
    exact ⟨idx, name, rfl⟩

/-- Split the in-module call from its result store and continuation. -/
theorem NamedHop.adaptedCall (h : NamedHop a)
    (program : ctx.program = s.program)
    (adapted : CodeAdapted ctx sm sf labels (.let h.decl h.cont) target) :
    ∃ raw kinds named call j rest,
      compileDeclarationArguments ctx h.receiver h.args = .ok (raw, kinds) ∧
      instructions sm sf labels raw = .ok named ∧
      callIndex? sm (.declaration h.name) = some call ∧
      findFVar? (functionBindings sf) h.decl.fvarId = some j ∧
      CodeAdapted ctx sm sf labels h.cont rest ∧
      target = named ++ .call call :: .localSet j :: rest := by
  obtain ⟨_, _, _, rest, j, compiled, more, numeric, restEq, pos, rfl⟩ :=
    CodeAdapted.let_eq adapted
  have present : h.receiver.params.isEmpty = false :=
    decide_eq_false (Nat.ne_of_gt (Nat.zero_lt_of_lt h.valid))
  have found : ctx.program.findDecl? h.name = some h.receiver := program.symm ▸ h.found
  unfold compileLetValue at compiled
  obtain ⟨_, _, ok⟩ := exceptBindOk compiled
  simp [h.call, found, present] at ok
  obtain ⟨raw, ⟨kinds, init⟩, rfl⟩ := ok
  obtain ⟨_, _, row, name, rfl⟩ := instructions_append_declaration_call_eq numeric
  exact ⟨raw, kinds, _, _, j, rest, init, row, name, pos, ⟨_, more, restEq⟩, by simp⟩

private theorem PassCode.unique {slot : Nat} {xs ys : Wasm.Program}
    (left : PassCode a sm slot xs) (right : PassCode a sm slot ys) : xs = ys := by
  unfold PassCode at left right
  split at left <;> rename_i pc
  · rw [pc] at right
    obtain ⟨_, hit, rfl⟩ := left
    obtain ⟨_, got, rfl⟩ := right
    cases Option.some.inj (hit.symm.trans got)
    rfl
  · split at right
    · rename_i eq; exact False.elim (pc _ _ _ _ eq)
    · exact left.trans right.symm

/-- The forwarded argument rules out the nullary cached-call branch. -/
theorem NumericHop.namedCode (p : NumericHop h n)
    (adapted : CodeAdapted p.ctx p.sm p.caller p.labels (.let h.decl h.cont) target) :
    ∃ j rest,
      findFVar? (functionBindings p.caller) h.decl.fvarId = some j ∧
      CodeAdapted p.ctx p.sm p.caller p.labels h.cont rest ∧
      target = p.named ++ .call p.call :: .localSet j :: rest := by
  obtain ⟨_, _, _, _, j, rest, symbolic, row, name, slot, cont, rfl⟩ :=
    h.adaptedCall p.program adapted
  obtain ⟨_, _, args, actual⟩ := p.namedArgs
  cases Except.ok.inj (args.symm.trans symbolic)
  cases Except.ok.inj (actual.symm.trans row)
  cases Option.some.inj (p.namedIndex.symm.trans name)
  exact ⟨j, rest, slot, cont, rfl⟩

/-- Match the actual PAP import, argument instructions and destination. -/
theorem NumericHop.captureCode (p : NumericHop h n)
    (kind : letValueKind a.decl = .ok p.kind)
    (adapted : CodeAdapted p.ctx p.sm p.caller p.labels (.let a.decl a.cont) target) :
    ∃ rest, CodeAdapted p.ctx p.sm p.caller p.labels a.cont rest ∧
      target = p.captures ++ .call p.pap :: .localSet p.slot :: rest := by
  obtain ⟨_, _, _, _, _, _, rest, checked, partials, row, index, slot, next, rfl⟩ :=
    a.adaptedPap p.program adapted
  cases Except.ok.inj (kind.symm.trans checked)
  cases Except.ok.inj (p.partialArgs.symm.trans partials)
  cases Except.ok.inj (p.operands.symm.trans row)
  cases Option.some.inj (p.papIndex.symm.trans index)
  cases Option.some.inj (p.binder.symm.trans slot)
  exact ⟨rest, next, rfl⟩

/-- Recover the named result slot and continuation from the adapted
caller. This includes the exact increment resolved by a retaining pass. -/
theorem NumericHop.callerCode (p : NumericHop h n) {ck : AbiKind}
    (kind : letValueKind a.decl = .ok p.kind)
    (closure : Fir.Wasm.getLocal p.ctx a.decl.fvarId = .ok (.localGet a.decl.fvarId, ck))
    (adapted : CodeAdapted p.ctx p.sm p.caller p.labels (.let a.decl a.cont) target) :
    ∃ j rest,
      findFVar? (functionBindings p.caller) h.decl.fvarId = some j ∧
      CodeAdapted p.ctx p.sm p.caller p.labels h.cont rest ∧
      target = p.code ++ .localSet j :: rest := by
  obtain ⟨_, more, rfl⟩ := p.captureCode kind adapted
  obtain ⟨_, _, pass, call, rfl⟩ := h.pass.adapted h.control p.aligned p.binder closure more
  cases p.retained.unique pass
  obtain ⟨j, rest, slot, cont, rfl⟩ := p.namedCode call
  exact ⟨j, rest, slot, cont, by simp [code]⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
