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

/-- Recover the receiver's two function rows at the very same index,
including its formal names and the adaptation of its body. -/
theorem NamedHop.receiverOrigin (h : NamedHop a)
    {sm : Fir.Wasm.Module} {m : AdaptedModule} {call : Nat}
    (unique : s.program.NamesUnique)
    (lowered : lowerWithClosureTargetFilter s.program filter = .ok sm)
    (adapted : FirTalos.adapt sm = .ok m)
    (namedIndex : callIndex? sm (.declaration h.name) = some call) :
    ∃ sf receiver code,
      sm.functions[call - m.wasmModule.imports.length]? = some sf ∧
      sf.name = h.receiver.name ∧
      m.wasmModule.funcs[call - m.wasmModule.imports.length]? = some receiver ∧
      sf.params.toList.map Prod.fst = h.receiver.params.toList.map (·.fvarId) ∧
      CodeAdapted (loweredContext s.program filter sf) sm sf [] h.body code ∧
      receiver.body = code ++ functionTerminal sm sf ∧
      (∀ k, effectiveDeclarationResultKind? h.receiver = some k →
        receiver.results.length = 1) := by
  have index := internal_call_index unique lowered h.found h.internal namedIndex
  obtain ⟨_, sf, hit, same, bindings, receiver, _, found, _, results⟩ :=
    lowered_internal_function unique h.found (distinct_parameter_names h.distinct)
      h.params lowered adapted index
  obtain ⟨code, body, eq⟩ := adapted_body unique h.found h.internal lowered adapted hit same found
  refine ⟨sf, receiver, code, hit, same, found, ?_, body, eq, fun k out => (results k out).2⟩
  exact parameterNames bindings (by simp [declarationParameterKinds?_size_of_some h.params])

/-- Recover both slots and the import index from the adapter row for
a unary runtime call. The continuation can have any shape. -/
private theorem unaryRuntimeLet {ctx : Fir.Wasm.Context} {sm : Fir.Wasm.Module}
    {sf : Fir.Wasm.Function} {labels : LabelContext} {decl : LCNF.LetDecl .impure}
    {k : LCNF.Code .impure} {x : FVarId} {op : RuntimeOp} {target : Wasm.Program}
    (value : compileLetValue ctx decl = .ok [.localGet x, .call (.runtime op)])
    (adapted : CodeAdapted ctx sm sf labels (.let decl k) target) :
    ∃ src idx dst rest, findFVar? (functionBindings sf) x = some src ∧
      callIndex? sm (.runtime op) = some idx ∧
      findFVar? (functionBindings sf) decl.fvarId = some dst ∧
      CodeAdapted ctx sm sf labels k rest ∧
      target = .localGet src :: .call idx :: .localSet dst :: rest := by
  obtain ⟨_, _, _, rest, dst, compiled, next, row, tail, pos, rfl⟩ :=
    CodeAdapted.let_eq adapted
  cases Except.ok.inj (value.symm.trans compiled)
  obtain ⟨_, idx, found, called, rfl⟩ :=
    instructions_localGets_call_eq (fvarIds := [x]) (operation := op) row
  cases found with
  | cons src restSlots =>
    cases restSlots
    exact ⟨_, idx, dst, rest, src, called, pos, ⟨_, next, tail⟩, rfl⟩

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
  obtain ⟨_, _, _, rest, i', b', j', more, eq⟩ := unaryRuntimeLet value adapted
  cases Option.some.inj (src.symm.trans i')
  cases Option.some.inj (call.symm.trans b')
  cases Option.some.inj (dst.symm.trans j')
  exact ⟨rest, more, eq⟩

/-- Invert `CodeAdapted` on a scalar-box `let`, recovering the box result kind,
source local slot, runtime import index, destination slot, and continuation. -/
theorem CodeAdapted.box_eq
    {ctx : Fir.Wasm.Context} {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {labels : LabelContext} {decl : LCNF.LetDecl .impure} {k : LCNF.Code .impure}
    {ty : Expr} {x : FVarId} {kind : AbiKind} {target : Wasm.Program}
    (boxVal : decl.value = .box ty x)
    (scalar : checkedAbiKind ty = .ok kind)
    (adapted : CodeAdapted ctx sm sf labels (.let decl k) target) :
    ∃ result src boxId dst rest,
      letValueKind decl = .ok result ∧
      Fir.Wasm.getLocal ctx x = .ok (.localGet x, kind) ∧
      findFVar? (functionBindings sf) x = some src ∧
      callIndex? sm (.runtime (.box kind result)) = some boxId ∧
      findFVar? (functionBindings sf) decl.fvarId = some dst ∧
      CodeAdapted ctx sm sf labels k rest ∧
      target = .localGet src :: .call boxId :: .localSet dst :: rest := by
  obtain ⟨_, _, _, _, _, compiled, _⟩ := CodeAdapted.let_eq adapted
  unfold compileLetValue at compiled
  obtain ⟨result, kindEq, ok⟩ := exceptBindOk compiled
  rw [boxVal] at ok
  obtain ⟨⟨scalarInstr, scalarKind⟩, locEq, ok⟩ := exceptBindOk ok
  have locShape : scalarInstr = .localGet x := by
    unfold Fir.Wasm.getLocal at locEq
    cases hlk : findLocalKind? ctx.localKinds x with
    | none => simp [hlk] at locEq
    | some _ =>
      simp only [hlk, Except.ok.injEq, Prod.mk.injEq] at locEq
      exact locEq.1.symm
  subst scalarInstr
  obtain ⟨annKind, annEq, ok⟩ := exceptBindOk ok
  cases Except.ok.inj (scalar.symm.trans annEq)
  have sameKind : scalarKind = kind := by
    by_contra ne
    simp [bne, Ne.symm ne, throw, throwThe, MonadExceptOf.throw] at ok
  subst scalarKind
  have value := compileLetValue_box boxVal kindEq locEq scalar
  obtain ⟨src, idx, dst, rest, pos, called, dest, more, eq⟩ := unaryRuntimeLet value adapted
  exact ⟨result, src, idx, dst, rest, kindEq, locEq, pos, called, dest, more, eq⟩

/-- The scalar input comes from the actual named argument row. Keep both
the binding and the adapter suffix for the callback that follows the box. -/
theorem NamedHop.receiverBox (h : NamedHop a)
    {sm : Fir.Wasm.Module} {m : AdaptedModule} {boxDecl : LCNF.LetDecl .impure} {x : FVarId}
    {afterBox : LCNF.Code .impure} {call : Nat}
    (unique : s.program.NamesUnique)
    (lowered : lowerWithClosureTargetFilter s.program filter = .ok sm)
    (adapted : FirTalos.adapt sm = .ok m)
    (namedIndex : callIndex? sm (.declaration h.name) = some call)
    (bodyEq : h.body = .let boxDecl afterBox)
    (boxVal : boxDecl.value = .box LCNF.ImpureType.uint64 x)
    (argVal : lookup h.env x = some (.scalar (.uint64 n))) :
    ∃ sfR receiver boxKind input boxId dst rest,
      sm.functions[call - m.wasmModule.imports.length]? = some sfR ∧
      sfR.name = h.receiver.name ∧
      m.wasmModule.funcs[call - m.wasmModule.imports.length]? = some receiver ∧
      sfR.params.toList.map Prod.fst = h.receiver.params.toList.map (·.fvarId) ∧
      letValueKind boxDecl = .ok boxKind ∧
      findFVar? (functionBindings sfR) x = some input ∧
      I64Argument h.values[input]? n ∧
      callIndex? sm (.runtime (.box .uint64 boxKind)) = some boxId ∧
      findFVar? (functionBindings sfR) boxDecl.fvarId = some dst ∧
      CodeAdapted (loweredContext s.program filter sfR) sm sfR [] afterBox rest ∧
      receiver.body =
        [.localGet input, .call boxId, .localSet dst] ++ (rest ++ functionTerminal sm sfR) ∧
      (∀ rk, effectiveDeclarationResultKind? h.receiver = some rk →
        receiver.results.length = 1) := by
  obtain ⟨sfR, receiver, _, hitR, sameR, foundR, paramsR, bodyR, recvBodyEq, resultsR⟩ :=
    h.receiverOrigin unique lowered adapted namedIndex
  rw [bodyEq] at bodyR
  obtain ⟨boxKind, src, boxId, dst, rest, kind, _, srcSlot, boxIndex, dstSlot, afterAdapted, rfl⟩ :=
    CodeAdapted.box_eq boxVal rfl bodyR
  obtain ⟨input, p, pAt, pEq, valAt⟩ := (lookup_bindParams_value_iff h.distinct h.bound).mp argVal
  obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp pAt
  have idxSlot : findFVar? (functionBindings sfR) x = some input :=
    pEq ▸ parameterIndex h.distinct paramsR hi
  cases Option.some.inj (srcSlot.symm.trans idxSlot)
  exact ⟨sfR, receiver, boxKind, _, boxId, dst, rest, hitR, sameR, foundR, paramsR,
    kind, idxSlot, Or.inl valAt, boxIndex, dstSlot, afterAdapted, by simpa [List.cons_append] using recvBodyEq,
    resultsR⟩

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
