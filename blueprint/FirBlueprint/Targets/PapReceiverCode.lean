import FirBlueprint.Targets.CountInversion
import FirBlueprint.Targets.CallSiteUnique
import FirBlueprint.Targets.PapNamedPrefix
import FirBlueprint.Targets.PapParameterFrame
import FirBlueprint.Targets.PapResumeRead

/-!
# Recovering the named receiver

Read the receiver at the index used by the call. Split its instructions
at a box and a saturated closure let. The suffix after each binding can
be arbitrary. The last rule identifies the local selected by a final return.
-/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
open private parameter_bindings from FirBlueprint.Targets.PapResumeIndex

/-- Successful compilation ends in an explicit return, so the adapter adds
no physical marker. This property depends only on the source continuation. -/
def ExplicitReturn (code : LCNF.Code .impure) : Prop :=
  ∀ {ctx : Fir.Wasm.Context} {tape}, compileCode ctx code = .ok tape →
    tape.getLast? = some .ret

theorem ExplicitReturn.ret {id : FVarId} : ExplicitReturn (.return id) := by
  intro ctx tape compiled
  obtain ⟨_, _, rfl⟩ := projection_local_read compiled
  rfl

theorem ExplicitReturn.bind {d : LCNF.LetDecl .impure} {k : LCNF.Code .impure}
    (tail : ExplicitReturn k) : ExplicitReturn (.let d k) := by
  intro ctx tape compiled
  have core := finishCompileResult_eq_ok_iff.mp compiled
  rw [compileCodeCore.eq_def] at core
  simp only at core
  cases val : compileLetValue ctx d with
  | error e => rw [val] at core; cases core
  | ok xs =>
    rw [val] at core
    cases rest : compileCodeCore ctx k with
    | none => rw [rest] at core; cases core
    | some r =>
      rw [rest] at core
      cases r with
      | error => cases core
      | ok ys =>
        have last := tail (ctx := ctx) (finishCompileResult_eq_ok_iff.mpr rest)
        have eq := Except.ok.inj (compiled.symm.trans
          (compileCode_let val (finishCompileResult_eq_ok_iff.mpr rest)))
        rw [eq, List.getLast?_append, last]
        rfl

/-- An ownership increment before a returning tail leaves the terminal
instruction unchanged, including when the compiler omits the increment. -/
theorem ExplicitReturn.inc {id : FVarId} {amount : Nat} {check persistent : Bool}
    {k : LCNF.Code .impure} (tail : ExplicitReturn k) :
    ExplicitReturn (.inc id amount check persistent k) := by
  intro ctx tape compiled
  obtain ⟨rest, ok, shape⟩ := compileCode_inc_invert compiled
  split at shape
  · exact shape.symm ▸ tail ok
  · obtain ⟨_, _, _, rfl⟩ := shape
    rw [List.getLast?_append, tail ok]
    rfl

theorem ExplicitReturn.last {program : Fir.LeanIR.ImpureProgram}
    {filter : Option (Array Name)} {sm : Fir.Wasm.Module} {name : Name}
    {sf : Fir.Wasm.Function} {d : LCNF.Decl .impure} {code : LCNF.Code .impure}
    (last : ExplicitReturn code)
    (unique : program.NamesUnique) (source : program.findDecl? name = some d)
    (body : d.value = .code code)
    (lowered : lowerWithClosureTargetFilter program filter = .ok sm)
    (mem : sf ∈ sm.functions) (same : sf.name = d.name) :
    sf.body.getLast? = some .ret :=
  last ((lowered_member unique source lowered mem same).2.1 _ body).1

variable {s : MachineState} {fn : Name} {d : LCNF.Decl .impure} {ks : Array AbiKind}
  {caps : Array Value} {a : Capture s fn d ks caps} {h : NamedHop a}
  {n : UInt64} {filter : Option (Array Name)}

/-- Name uniqueness ties the call index to the receiver declaration.
Recover its formal names and the adaptation of the entire source body. -/
theorem NumericHop.receiverOrigin (p : NumericHop h n)
    (unique : s.program.NamesUnique)
    (lowered : lowerWithClosureTargetFilter s.program filter = .ok p.sm) :
    ∃ sf, p.sm.functions[p.call - p.m.wasmModule.imports.length]? = some sf ∧
      sf.name = h.receiver.name ∧
      sf.params.toList.map Prod.fst = h.receiver.params.toList.map (·.fvarId) ∧
      ∃ code, CodeAdapted (loweredContext s.program filter sf) p.sm sf [] h.body code ∧
        p.receiver.body = code ++ functionTerminal p.sm sf := by
  have index := internal_call_index unique lowered h.found h.internal p.namedIndex
  obtain ⟨_, sf, hit, same⟩ := symbolicIndex index
  rw [← adapt_preserves_import_count p.adapted] at hit
  obtain ⟨_, body, eq⟩ := adapted_body unique h.found h.internal lowered p.adapted hit same p.found
  refine ⟨sf, hit, same, ?_, _, body, eq⟩
  obtain ⟨_, add, params⟩ := (lowered_member unique h.found lowered (Array.mem_of_getElem? hit) same).1
  apply parameterNames (params.trans
    (parameter_bindings (distinct_parameter_names h.distinct) h.params add))
  simp [declarationParameterKinds?_size_of_some h.params]

/-- The box emitted by the let writes the slot assigned by the adapter.
The rest of the adapted body need not have any particular shape. -/
theorem boxCode {ctx : Fir.Wasm.Context} {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {labels : LabelContext} {decl : LCNF.LetDecl .impure} {k : LCNF.Code .impure}
    {id : FVarId} {kind result : AbiKind} {i j b : Nat} {target : Wasm.Program}
    (value : compileLetValue ctx decl =
      .ok [.localGet id, .call (.runtime (.box kind result))])
    (src : findFVar? (functionBindings sf) id = some i)
    (call : callIndex? sm (.runtime (.box kind result)) = some b)
    (dst : findFVar? (functionBindings sf) decl.fvarId = some j)
    (adapted : CodeAdapted ctx sm sf labels (.let decl k) target) :
    ∃ rest, CodeAdapted ctx sm sf labels k rest ∧
      target = .localGet i :: .call b :: .localSet j :: rest := by
  obtain ⟨_, _, _, rest, _, compiled, next, row, tail, pos, rfl⟩ := CodeAdapted.let_eq adapted
  cases Except.ok.inj (value.symm.trans compiled)
  cases Option.some.inj (dst.symm.trans pos)
  change findFVar? (sf.params.toList ++ sf.locals.toList) id = some i at src
  simp [FirTalos.instructions, FirTalos.instruction, src, call] at row
  cases row
  exact ⟨rest, ⟨_, next, tail⟩, rfl⟩

/-- The call site identifies the emitted dispatch. The adapter picks
the destination index and supplies the actual continuation. -/
theorem dispatchCode {ctx : Fir.Wasm.Context} {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {labels : LabelContext} {decl : LCNF.LetDecl .impure} {k : LCNF.Code .impure}
    {env : Env} {target : Wasm.Program}
    (site : SaturatedClosureCallSite ctx decl env)
    (adapted : CodeAdapted ctx sm sf labels (.let decl k) target) :
    ∃ code ri rest, instructions sm sf labels (compileClosureDispatch ctx decl.fvarId
        site.closureId site.resultKind site.argumentCode site.argumentKinds) = .ok code ∧
      findFVar? (functionBindings sf) decl.fvarId = some ri ∧
      CodeAdapted ctx sm sf labels k rest ∧
      target = code ++ .localSet ri :: rest := by
  obtain ⟨_, _, code, rest, ri, compiled, next, row, tail, pos, rfl⟩ := CodeAdapted.let_eq adapted
  rw [closure_site_compiledCode site compiled] at row
  exact ⟨code, ri, rest, row, pos, ⟨_, next, tail⟩, rfl⟩

/-- A returning receiver stores the callback result and loads the selected local. -/
theorem dispatchReturning {ctx : Fir.Wasm.Context} {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {labels : LabelContext} {decl : LCNF.LetDecl .impure}
    {id : FVarId} {env : Env} {target : Wasm.Program}
    (site : SaturatedClosureCallSite ctx decl env)
    (adapted : CodeAdapted ctx sm sf labels (.let decl (.return id)) target) :
    ∃ code ri j, instructions sm sf labels (compileClosureDispatch ctx decl.fvarId
        site.closureId site.resultKind site.argumentCode site.argumentKinds) = .ok code ∧
      findFVar? (functionBindings sf) decl.fvarId = some ri ∧
      findFVar? (functionBindings sf) id = some j ∧
      target = code ++ [.localSet ri, .localGet j, .ret] := by
  obtain ⟨code, ri, _, row, idx, ⟨_, compiled, tail⟩, rfl⟩ := dispatchCode site adapted
  obtain ⟨j, slot, rfl⟩ := projection_instructions compiled tail
  exact ⟨code, ri, j, row, idx, slot, rfl⟩
end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
