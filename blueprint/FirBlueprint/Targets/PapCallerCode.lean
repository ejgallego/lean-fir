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

/-- The forwarded argument rules out the nullary cached-call branch. -/
theorem NumericHop.namedCode (p : NumericHop h n)
    (adapted : CodeAdapted p.ctx p.sm p.caller p.labels (.let h.decl h.cont) target) :
    ∃ j rest,
      findFVar? (functionBindings p.caller) h.decl.fvarId = some j ∧
      CodeAdapted p.ctx p.sm p.caller p.labels h.cont rest ∧
      target = p.named ++ .call p.call :: .localSet j :: rest := by
  obtain ⟨value, _, code, rest, j, compiled, more, numeric, restEq, slot, rfl⟩ := CodeAdapted.let_eq adapted
  obtain ⟨args, kinds, symbolic, actual⟩ := p.namedArgs
  have present : h.receiver.params.isEmpty = false := by
    exact decide_eq_false (Nat.ne_of_gt (Nat.zero_lt_of_lt h.valid))
  have found : p.ctx.program.findDecl? h.name = some h.receiver := p.program.symm ▸ h.found
  unfold compileLetValue at compiled
  obtain ⟨kind, _, ok⟩ := exceptBindOk compiled
  simp [h.call, found, present, symbolic] at ok
  cases ok
  obtain ⟨_, _, row, name, rfl⟩ := instructions_append_declaration_call_eq numeric
  cases Except.ok.inj (actual.symm.trans row)
  cases Option.some.inj (p.namedIndex.symm.trans name)
  exact ⟨j, rest, slot, ⟨_, more, restEq⟩, by simp⟩

/-- Match the actual PAP import, argument instructions and destination. -/
theorem NumericHop.captureCode (p : NumericHop h n)
    (kind : letValueKind a.decl = .ok p.kind)
    (adapted : CodeAdapted p.ctx p.sm p.caller p.labels (.let a.decl a.cont) target) :
    ∃ rest, CodeAdapted p.ctx p.sm p.caller p.labels a.cont rest ∧
      target = p.captures ++ .call p.pap :: .localSet p.slot :: rest := by
  obtain ⟨value, _, code, rest, j, compiled, more, numeric, restEq, slot, rfl⟩ := CodeAdapted.let_eq adapted
  have found : p.ctx.program.findDecl? fn = some d := p.program.symm ▸ a.found
  have raw : compileLetValue p.ctx a.decl =
      .ok (p.raw ++ [.call (.runtime (.partialApply fn d.params.size caps.size p.fields p.kind))]) := by
    simp [compileLetValue, kind, a.pap, found, Nat.not_le.mpr a.short, p.partialArgs]
    rw [← evalArgs_size_of_ok a.read]
    rfl
  cases Except.ok.inj (raw.symm.trans compiled)
  obtain ⟨_, _, row, name, rfl⟩ := instructions_append_call_eq numeric
  cases Except.ok.inj (p.operands.symm.trans row)
  cases Option.some.inj (p.papIndex.symm.trans name)
  cases Option.some.inj (p.binder.symm.trans slot)
  exact ⟨rest, ⟨_, more, restEq⟩, by simp⟩

private theorem passCode_eq {before : MachineState} {decl : LCNF.LetDecl .impure}
    {k : LCNF.Code .impure} {ctx : Fir.Wasm.Context} {sm : Fir.Wasm.Module}
    {sf : Fir.Wasm.Function} {labels : LabelContext} {slot : Nat} {retain : Wasm.Program}
    {ck : AbiKind} (pass : Pass a before) (control : before.control = .code (.let decl k))
    (aligned : LocalLayoutAligned ctx sf)
    (binder : findFVar? (functionBindings sf) a.decl.fvarId = some slot)
    (closure : Fir.Wasm.getLocal ctx a.decl.fvarId = .ok (.localGet a.decl.fvarId, ck))
    (code : PassCode a sm slot retain)
    (adapted : CodeAdapted ctx sm sf labels a.cont target) :
    ∃ rest, CodeAdapted ctx sm sf labels (.let decl k) rest ∧
      target = retain ++ rest := by
  cases pass with
  | direct =>
    simp only [PassCode, control] at code
    change Control.code a.cont = .code (.let decl k) at control
    rw [Control.code.inj control] at adapted
    exact ⟨target, adapted, by simp [code]⟩
  | @retain amount check cont rt pc inc =>
    simp only [PassCode, pc] at code
    obtain ⟨idx, found, rfl⟩ := code
    change Control.code a.cont = .code _ at pc
    change Control.code cont = .code _ at control
    rw [Control.code.inj pc, Control.code.inj control] at adapted
    obtain ⟨_, _, rest, hit, _, name, next, rfl⟩ := CodeAdapted.inc_eq aligned closure adapted
    cases Option.some.inj (binder.symm.trans hit)
    cases Option.some.inj (found.symm.trans name)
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
  obtain ⟨_, call, rfl⟩ := passCode_eq h.pass h.control p.aligned p.binder closure p.retained more
  obtain ⟨j, rest, slot, cont, rfl⟩ := p.namedCode call
  exact ⟨j, rest, slot, cont, by simp [code]⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
