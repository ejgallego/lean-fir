module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.HostedClosureUnder
public import FirTalos.HostedGeneralClosureCall
import all FirTalos.HostedContinuation
import all FirTalos.HostedEntry
import all FirTalos.HostedClosureTransfer
import all FirTalos.HostedClosureUnder
import all FirTalos.HostedClosureCreate
import all FirTalos.HostedBalancedRC
import all FirTalos.HostedDirectCallContract
import all FirTalos.HostedGeneralSimulation
import all FirTalos.HostedGeneralClosureCall

/-!
# Calling a closure with too few arguments in the general simulation

One step of `SimStateRel` at `let d := x raw`, where the closure `x` needs more
arguments than `raw` and the site has a row for it. The source needs three
steps: the let suspends, the closure is taken and a new closure is allocated,
the let binds it. The target runs the tests up to the row, loads the captures
and the arguments, calls the allocator, and leaves the tests. The allocator can
find no room. Then the source needs more than the budget.

The new closure has the kinds of the parameters. At an erased parameter the row
passes the word 0. The value there is not a reference, because the source has
checked it against the type of the parameter.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.HostedSteps
open Fir.Compiler.Primitives (MemRel)
open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation Fir.Compiler.Primitives
open scoped Fir.LeanIR.Spec.RC
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace
open FirTalos.HostedReuse (pap_call_ends)
open FirTalos.ClosureShapes (KindsFit projects)
open private split_program from FirTalos.HostedContinuation
open private bind_success from FirTalos.HostedEntry
open private transfer_charge from FirTalos.HostedClosureTransfer
open private unwind_under_labels reload_result_local from FirTalos.HostedClosureUnder
open private decode_word32_fields from FirTalos.HostedClosureCreate
open private persistentPreserved_trans noFail_continueLet from FirTalos.HostedBalancedRC
open FirTalos.HostedSteps (PersistentPreserved)
open private check_let_tail_dc' letValueKind_of_matchesType from FirTalos.HostedDirectCallContract
open private binderNamesUnique_let_step from FirTalos.HostedGeneralSimulation
open private mapM_at bind_values kinds_at param_kind next_or_fault transferred_keeps same_decl
  from FirTalos.HostedGeneralClosureCall

/-! ## The new closure -/

private theorem field_kind {program : ImpureProgram} {decl : Spec.Decl} {p : Spec.Param} {t : ImpureType}
    {k : AbiKind} (field : t.isObjectField = true) (type : ImpureType.ofExpr? p.type = some t)
    (kind : declarationParamKind? program decl p = some k) : k.isObjectField = true := by
  unfold declarationParamKind? at kind
  rw [abiKind?_eq_impureType_ofExpr? _ _ type] at kind
  cases t <;> first
    | (cases field; done)
    | (simp only [impureTypeToAbiKind?] at kind; split at kind <;> cases kind <;> rfl)

/-- **The words on the stack are captures of the new closure.** The captures of the old one come first. -/
private theorem packed_captures {program : ImpureProgram} {decl : Spec.Decl} {fixed args : Array (Spec.Value .bits32)}
    {am : AddrMap} {params : Array AbiKind} {env : Spec.Env .bits32} {words fields : List Word32}
    (plain : ∀ p ∈ decl.params, erasedOnlyParameter program decl p = false)
    (boxed : Spec.boxedABI decl = true) (paramKinds : declarationParameterKinds? program decl = some params)
    (lt : (fixed ++ args).size < params.size)
    (bound : Spec.bindParams [] (decl.params.extract 0 (fixed ++ args).size) (fixed ++ args) = .ok env)
    (captures : List.Forall₂ (fun i w => ∀ v, fixed[i]? = some v → LoadedCapture am params i w v)
      (List.range fixed.size) words)
    (values : TraceRel (SpecValueRel am) (fields.map ConcreteValue.word32).toArray args) :
    Captures am (params.extract 0 (fixed ++ args).size) (fixed ++ args) ((words ++ fields).map LaneValue.word32).toArray ∧
      ∀ k ∈ params.extract 0 (fixed ++ args).size, k.isObjectField = true := by
  obtain ⟨bs, len, _, each⟩ := bind_values bound
  have objects := (Spec.RC.boxed_prefix_fields boxed bound).2
  have prefixSize := (Spec.RC.boxed_prefix_fields boxed bound).1
  have wordSize : words.length = fixed.size := by simpa using captures.length_eq.symm
  have fieldSize : fields.length = args.size := by simpa using values.1
  have kindSize : (params.extract 0 (fixed ++ args).size).size = (fixed ++ args).size := by
    simp only [Array.size_extract]; omega
  -- one position
  have slot : ∀ (i : Nat) k v, (params.extract 0 (fixed ++ args).size)[i]? = some k → (fixed ++ args)[i]? = some v →
      k.isObjectField = true ∧ ∃ w, ((words ++ fields).map LaneValue.word32)[i]? = some (.word32 w) ∧
        CaptureRel am k w v := by
    intro i k v atKind atValue
    have inside := (Array.getElem?_eq_some_iff.mp atValue).1
    obtain ⟨p, v', t, atParam, atValue', type, value⟩ :=
      each i _ (List.getElem?_eq_getElem (by rw [len, prefixSize]; exact inside))
    cases Option.some.inj (atValue.symm.trans atValue')
    have atParam : decl.params[i]? = some p := by
      rw [Array.getElem?_extract] at atParam
      split at atParam
      · simpa using atParam
      · cases atParam
    have atKind : params[i]? = some k := by
      rw [Array.getElem?_extract] at atKind
      split at atKind
      · simpa using atKind
      · cases atKind
    obtain ⟨k', atKind', kind⟩ := kinds_at paramKinds atParam
    cases Option.some.inj (atKind.symm.trans atKind')
    have mem := Array.mem_of_getElem? atParam
    have same := param_kind (plain p mem) type kind
    have object := objects v (Array.mem_of_getElem? atValue)
    have field : t.isObjectField = true := by
      unfold Spec.boxedABI at boxed
      simp only [Bool.and_eq_true] at boxed
      have := Array.all_eq_true'.mp boxed.1.2 p mem
      simp only [type, Option.any_some, Bool.and_eq_true] at this
      exact this.2
    refine ⟨field_kind field type kind, ?_⟩
    have related : ∀ w, SpecValueRel am (.word32 w) v → SpecObjectRel am w v := by
      intro w rel
      cases rel with
      | tagged q b => exact .tagged q b
      | erased => exact .erased
      | heap _ _ map heap => exact .heap _ _ map heap
      | _ => contradiction
    by_cases old : i < fixed.size
    · rw [Array.getElem?_append_left old] at atValue
      have loaded := (List.forall₂_iff_get.mp captures).2 i (by simpa using old) (by omega) v (by simpa using atValue)
      simp only [List.get_eq_getElem] at loaded
      refine ⟨words[i]'(by omega), ?_, ?_⟩
      · rw [List.getElem?_map, List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
        rfl
      · unfold LoadedCapture projects at loaded
        simp only [List.getElem_range, atKind] at loaded
        by_cases gone : k = .erased
        · subst k
          simp only [Bool.false_eq_true, ↓reduceIte] at loaded
          refine .inr ⟨rfl, loaded, ?_⟩
          have yes : (t == .erased || t == .void) = true := by rcases same.mp rfl with rfl | rfl <;> rfl
          unfold Spec.checkedValue at value
          simp only [yes, ↓reduceIte] at value
          obtain ⟨_, test, _⟩ := bind_success value
          have := Spec.ensure_ok test
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at this
          exact this.1
        · refine .inl (related _ ?_)
          cases k <;> first | exact loaded | exact (gone rfl).elim
    · have ge : fixed.size ≤ i := by omega
      rw [Array.getElem?_append_right ge] at atValue
      obtain ⟨inArgs, here⟩ := Array.getElem?_eq_some_iff.mp atValue
      have rel := values.2 (i - fixed.size) (by simpa using (show i - fixed.size < fields.length by omega)) inArgs
      rw [here] at rel
      simp only [List.getElem_toArray, List.getElem_map] at rel
      refine ⟨fields[i - fixed.size]'(by omega), ?_, .inl (related _ rel)⟩
      rw [List.getElem?_map, List.getElem?_append_right (by omega), wordSize, List.getElem?_eq_getElem (by omega)]
      rfl
  refine ⟨⟨kindSize, by simp [wordSize, fieldSize], fun i k v atKind atValue => ?_⟩, fun k mem => ?_⟩
  · simpa using slot i k v atKind atValue
  · obtain ⟨i, inside, rfl⟩ := Array.mem_iff_getElem.mp mem
    exact (slot i _ _ (Array.getElem?_eq_getElem inside) (Array.getElem?_eq_getElem (by omega))).1

/-! ## The source -/

section
variable {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32} {start : Spec.State .bits32} {n : Nat}
  {sc : Spec.Scope .bits32} {d : LCNF.LetDecl .impure} {tail : Spec.Code} {fr : List (Spec.Frame .bits32)}
  {rt : Spec.Runtime .bits32} {x : FVarId} {raw : Array Spec.Arg} {loc : Spec.Location} {c : Spec.HeapCell .bits32}
  {f : Name} {arity : Nat} {fixed : Array (Spec.Value .bits32)}

/-- **The source at an application with too few arguments.** It faults, or after three steps the let has bound
a closure with the captures and the arguments. -/
theorem apply_under
    (at_ : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle start n = .inr ⟨.code sc (.let d tail), fr, rt⟩)
    (rhs : d.value = .fvar x raw) (read : sc.get x = .ok (.object (.heap loc)))
    (live : Spec.live rt.heap loc = .ok c) (shape : c.object = .closure f arity fixed)
    (size : fixed.size + raw.size < arity)
    (kept : ∀ t, ImpureType.ofExpr? d.type = some t → t ≠ .erased ∧ t ≠ .void) :
    (∃ N, n < N ∧ Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle start N = .inl (.goesWrong rt.trace) ∧
      FaultOrigin mod oracle start n N) ∨
    ∃ ty args decl env heap, ImpureType.ofExpr? d.type = some ty ∧ raw.mapM sc.arg = .ok args ∧
      mod.program.findDecl? f = some decl ∧ Spec.boxedABI decl = true ∧ (mod.metaOf f).boxedABI = true ∧
      decl.params.size = arity ∧ (fixed ++ args).size < arity ∧
      Spec.bindParams [] (decl.params.extract 0 (fixed ++ args).size) (fixed ++ args) = .ok env ∧
      Transferred rt.heap loc c fixed heap ∧
      (Spec.alloc heap (.closure f arity (fixed ++ args))).2.matchesType ty = true ∧
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle start (n + 1) =
        .inr ⟨.apply (.object (.heap loc)) args, .bind sc d.fvarId ty tail :: fr, rt⟩ ∧
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle start (n + 3) =
        .inr ⟨.code (Spec.boundScope sc d.fvarId (Spec.alloc heap (.closure f arity (fixed ++ args))).2) tail, fr,
          { rt with heap := (Spec.alloc heap (.closure f arity (fixed ++ args))).1 }⟩ := by
  rcases apply_take at_ rhs read live shape with fault |
    ⟨ty, args, decl, env, heap, type, mapped, found, boxed, flag, count, _, bound, effect, at1, at2⟩
  · exact .inl fault
  have less : (fixed ++ args).size < arity := by rw [Array.size_append, (mapM_at mapped).1]; exact size
  have whole : (fixed ++ args).extract 0 arity = fixed ++ args := by
    rw [Array.extract_eq_self_of_le (Nat.le_of_lt less)]
  rw [ite_eq_left less] at at2
  rw [whole] at bound
  rcases next_or_fault at2 rfl (noFail_continueLet _ _ _ _ _ _) with ⟨s3, run, at3⟩ | fault
  case inr => exact .inl ⟨_, by omega, fault, .other at2 trivial⟩
  have no : (ty == .erased || ty == .void) = false := by
    obtain ⟨a, b⟩ := kept ty type
    cases ty with
    | erased => exact (a rfl).elim
    | void => exact (b rfl).elim
    | scalar s => cases s <;> rfl
    | _ => rfl
  unfold Spec.continueLet Spec.checkedValue at run
  simp only [no, Bool.false_eq_true, ↓reduceIte] at run
  obtain ⟨w, checked, run⟩ := bind_success run
  obtain ⟨_, test, checked⟩ := bind_success checked
  cases checked
  cases run
  exact .inr ⟨ty, args, decl, env, heap, type, mapped, found, boxed, flag, count, less, bound, effect,
    Spec.ensure_ok test, at1, at3⟩
end

/-! ## The step -/

variable {mod : Spec.Module} {entry : Name} {art : HostedArtifact} {tables : ClosureTables}
  {hosts : FirTalos.Concrete.ResolvedHosts} {services : HostServices} {oracle : Spec.ExternalOracle .bits32}
  {tgt : TargetOracle} {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
  {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop}
  {budgetGuard : Prop} {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
  {initial : StructuredWasmState Host} {reuse : FirTalos.Concrete.Hosting}

/-- **Calling a closure with too few arguments.** The step binds a new closure, or the source faults, or
the address space has no room and the source needs more than the budget. -/
theorem general_step_under (checked : Spec.checkModule .bits32 mod = true) (noInit : mod.initOrder = [])
    (unrefined : Unrefined.unrefined mod entry = true)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse art.symbolic = .ok hosts)
    (tablesEq : tables = .ofModule art.symbolic) (known : ClosuresResolve art.symbolic)
    (fits : ∀ {f ks d}, mod.program.findDecl? f = some d → (f, ks) ∈ tables.shapes →
      ∃ params, declarationParameterKinds? mod.program d = some params ∧ KindsFit ks params)
    (accepts : reuse.Fits tables)
    (targets : ∀ ds, closureCands = some ds → ∀ t ∈ ds, t ∈ mod.program.decls)
    (customFrameMono : ∀ {sf wf a a' rk}, CustomFrame sf wf a rk → a.Extends a' → CustomFrame sf wf a' rk)
    {base : List Spec.Location} {g : Nat → Spec.Cut .bits32} {lax : Bool}
    (preserved : Spec.Preserved mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) base g true lax)
    (st : SimStateRel mod entry art tables hosts services oracle tgt caches closureCands CustomFrame budgetGuard input
      init am0 initial reuse)
    {d : LCNF.LetDecl .impure} {tail : Spec.Code} {x : FVarId} {raw : Array Spec.Arg}
    (hBody : st.body = .let d tail) (hVal : d.value = .fvar x raw)
    {loc : Spec.Location} {c : Spec.HeapCell .bits32} {f : Name} {arity : Nat} {fixed : Array (Spec.Value .bits32)}
    (read : st.sc.get x = .ok (.object (.heap loc))) (live : Spec.live st.rt.heap loc = .ok c)
    (shape : c.object = .closure f arity fixed) (size : fixed.size + raw.size < arity)
    (row : ∃ r ∈ siteRows st.ctx d x raw, r.1 = rowTest x f arity fixed.size) : Nonempty (GeneralStepOutcome st) := by
  subst tablesEq
  have hSrcAt := st.sourceAt; rw [hBody] at hSrcAt
  have hComp : compileCode st.ctx (.let d tail) = .ok st.code := by have h := st.compiled; rwa [hBody] at h
  have hHyg := st.hygiene; rw [hBody] at hHyg; simp only [ImpureHygiene.codeBinders] at hHyg
  obtain ⟨hFreshD, hTailHyg⟩ := binderNamesUnique_let_step hHyg
  have hEnvExtD : ∀ v, EnvExtends st.sc.env (Spec.boundScope st.sc d.fvarId v).env :=
    fun v => EnvExtends.cons_fresh fun p hp => hFreshD p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
  obtain ⟨g0, hChk0⟩ := st.checkCode; rw [hBody] at hChk0
  obtain ⟨tDecl, g', hTyDecl, _, hChkRest⟩ := check_let_tail_dc' hChk0
  have hProducer : Spec.RC.KeptProducer mod st.sc d true lax := preserved.represented st.n _ hSrcAt
  simp only [Spec.RC.KeptProducer, hVal] at hProducer
  obtain ⟨⟨nonempty, _⟩, hLetKept⟩ := hProducer
  -- the source
  rcases apply_under hSrcAt hVal read live shape size hLetKept with ⟨N, later, fault, origin⟩ |
    ⟨ty, args, decl, env, heap, type, mapped, found, boxed, flag, count, less, bound, transfer, hMatch, at1, at3⟩
  · exact ⟨.sourceFault N st.rt.trace fault rfl origin⟩
  cases Option.some.inj (hTyDecl.symm.trans type)
  have lt : fixed.size < arity := by omega
  have declMem : decl ∈ mod.program.decls := Array.mem_of_find?_eq_some found
  have declName : decl.name = f := by simpa using Array.find?_some found
  subst f
  obtain ⟨roots, wf⟩ : ∃ roots, Spec.HeapWF mod st.rt roots := ⟨_, _, (preserved.owned _ _ at1).heap⟩
  have plain := Unrefined.unrefined_param unrefined (Unrefined.applied_entered noInit at1 found boxed flag) found
  -- the code of the site
  obtain ⟨rk, ac, aks, last, rest, chain, dest, restProg, ky, flowRest, hKind, hArgs, rowsEq, hRest, emitChain, progEq,
    slot, emitRest, hFindY, hValRest, hBr, rowOk, _⟩ := site_split hVal nonempty
      (.inl (by obtain ⟨r, mem, _⟩ := row; exact List.ne_nil_of_mem mem)) hComp st.emitted st.validated st.nodup
  have reached := st.targetAt
  rw [progEq, List.append_assoc] at reached
  -- the closure in the target
  obtain ⟨w, inLocals, related⟩ := st.image.reads trivial read
  obtain ⟨index, lookup, physical⟩ := st.image.physical inLocals
  obtain ⟨a, rfl⟩ : ∃ a, w = .word32 a := by cases related; exact ⟨_, rfl⟩
  have tests := match_call st.dispatch st.descriptors st.ready st.idle st.heapRel wf related live shape lt transfer
    accepts
  rcases run_rows tests lookup art.adaptedFromSource resolved physical st.emptyStack _ (fun r mem => (rowOk r mem).1) _ _ _ _ _ emitChain
    reached with ⟨depth, r, labels', rowCode, mem₁, ks, lanes, left, mem, same, emitRow, pending, caps, packed, atRow⟩ |
      ⟨no, _⟩
  case inr => obtain ⟨r, mem, same⟩ := row; exact absurd same (no r mem)
  have memSite := mem
  rw [rowsEq] at mem
  have kindCount := (Fir.Wasm.Concrete.SpecHeap.compileArgs_shape hArgs).2
  obtain ⟨target, knownTarget, params, name, paramKinds, paramCount, rowEq⟩ :=
    row_under mem same (by rw [kindCount]; exact size)
  have inProgram : target ∈ mod.program.decls := by
    unfold Context.closureTargets at knownTarget
    cases cands : closureCands with
    | none => simpa [SimStateRel.ctx, cands] using knownTarget
    | some ds => exact targets ds cands target (by simpa [SimStateRel.ctx, cands] using knownTarget)
  cases same_decl (Spec.checkModule_sound checked).typed.names inProgram declMem name
  change declarationParameterKinds? mod.program decl = some params at paramKinds
  have fit : KindsFit ks params := by
    obtain ⟨params', kinds', fit⟩ := fits found packed
    cases Option.some.inj (kinds'.symm.trans paramKinds)
    exact fit
  have argCount : args.size = raw.size := (mapM_at mapped).1
  have allCount : fixed.size + aks.size = (fixed ++ args).size := by rw [Array.size_append, kindCount, argCount]
  rw [allCount] at rowEq
  -- the row: captures, arguments, call
  rw [rowEq, List.append_assoc] at emitRow
  obtain ⟨loadCode, more, emitLoad, emitMore, rfl⟩ := split_program emitRow
  obtain ⟨argCode, callCode, emitArgs, emitCall, rfl⟩ := split_program emitMore
  rw [← projects_count fit, caps.count] at pending
  obtain ⟨mem₂, n₂, time₂, words, done, le, loadedWords, atArgs⟩ :=
    load_captures caps fit lookup art.adaptedFromSource resolved (List.range fixed.size)
      (fun i mem => List.mem_range.mp mem) st.ls mem₁ left _ _ _ physical pending emitLoad atRow
  have objects := fun v mem => (Spec.RC.boxed_prefix_fields boxed bound).2 v (Array.mem_append.mpr (.inr mem))
  obtain ⟨fields, _, _, fieldCount, loads, values⟩ :=
    closureApplyArgumentWords hArgs (st.image.arguments (fun _ _ => trivial)) mapped objects
  have atCall := (HostedOperands.load_segment hostedAtomic (fun s => s.host.runtime.trace)
    (readReturn (readInstance art init)) (classifyHeapTrap (viewEvents fun e => e) (services.trap tgt))
    (program := argCode) loads (by simpa using emitArgs) (fun _ => rfl) (fun _ => rfl)
    art.adapted.wasmModule hosts.env _
    { st.ls with values := (words.map objectArg).reverse ++ st.ls.values } (fun v => st.image.physical v) _ _).2 _ _ atArgs
  obtain ⟨newCaps, newFields⟩ := packed_captures plain boxed paramKinds (by rw [paramCount]; exact less) bound
    loadedWords values
  have wordCount : (words ++ fields).length = (fixed ++ args).size := by
    have := newCaps.size
    simpa using this
  have stackEq : (fields.map fun word => Wasm.Value.i32 (UInt32.ofNat word.value)).reverse ++
      ((words.map objectArg).reverse ++ st.ls.values) =
      (fieldValues (words ++ fields)).reverse ++ st.ls.values := by
    rw [← List.append_assoc, ← List.reverse_append]
    simp only [fieldValues, List.map_append]
  dsimp only at atCall
  rw [stackEq] at atCall
  have noneLeft := done.idle
  subst n₂
  obtain ⟨cursor, heapRel, _⟩ := id done
  have compatY : rk.leanCompatible ky = true := by
    obtain ⟨_, simpleRow, rowFlow, validRow⟩ := rowOk r memSite
    rw [rowEq] at validRow simpleRow
    have before := fun i mem => simpleRow i (List.mem_append_left _ mem)
    obtain ⟨ky', slotKind, ok⟩ := row_result before (row_runtime before validRow) rfl validRow
    rw [fnCheckContextWithLabels_localKind?_eq st.nodup] at slotKind
    cases Option.some.inj (slotKind.symm.trans hFindY)
    exact ok
  -- the call
  have calledId : ∃ i, callIndex? art.symbolic (.runtime (.partialApply decl.name arity (fixed ++ args).size
      (params.extract 0 (fixed ++ args).size) rk)) = some i := by
    obtain ⟨i, _, called, _⟩ := adapted_call_set emitCall
    exact ⟨i, called⟩
  obtain ⟨id_, called⟩ := calledId
  have small : arity < UInt32.size := by
    rw [← count]
    exact Nat.lt_trans (of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp boxed).1).1).2) (by decide : 65536 < UInt32.size)
  have decoded := decode_word32_fields 0 (params.extract 0 (fixed ++ args).size).toList (words ++ fields)
    (by rw [Array.length_toList, newCaps.count, wordCount]) (fun k mem => newFields k (Array.mem_toList_iff.mp mem))
  have ends := pap_call_ends (rt := { st.rt with heap := heap }) (sc := st.sc) (tail := tail) (sFrames := st.sFrames)
    (next := ⟨.code (Spec.boundScope st.sc d.fvarId (Spec.alloc heap (.closure decl.name arity (fixed ++ args))).2) tail,
      st.sFrames, { st.rt with heap := (Spec.alloc heap (.closure decl.name arity (fixed ++ args))).1 }⟩)
    (store := inApplication st.store mem₂ ⟨a, decl.name, arity, ks, lanes⟩ 0) (outer := [])
    art.adaptedFromSource resolved known st.dispatch st.descriptors rfl heapRel called emitCall newCaps less small
    newCaps.count ((List.length_map _).trans wordCount) (by simpa [fieldValues] using decoded) st.image rfl rfl
    (fun t ty => by cases Option.some.inj (hTyDecl.symm.trans ty); exact hMatch)
    (by rw [List.append_nil]; exact atCall)
  have charged : ∀ reserve : Nat, st.store.host.runtime.heap.heapCursor ≤ heapBase + heapBytes st.rt.heap + reserve →
      mem₂.heapCursor ≤ heapBase + heapBytes heap + reserve := by
    intro reserve before
    rw [cursor, transfer_charge live transfer]
    exact before
  rcases ends with
    ⟨v, out, mem₃, am', nextEq, ⟨obj, hvObj⟩, hMatches, persStep, ext, postHeap, keepCharge, ⟨img'⟩, outEq, later⟩ |
    ⟨failAt, witness, cut, noRoom, idxEq, classified, liveAt, stopped⟩
  · have hLVK : Fir.Wasm.checkedAbiKind d.type = .ok rk := by simpa [Fir.Wasm.letValueKind, hVal] using hKind
    obtain ⟨hEr, hNotVoid⟩ := hLetKept tDecl hTyDecl
    have hValKy : ∀ k', findLocalKind? (st.fn.params.toList ++ st.fn.locals.toList) d.fvarId = some k' →
        ValueMatchesKind k' v := by
      intro k' hk'; rw [hFindY] at hk'; cases hk'
      exact (valueMatchesKind_of_leanCompatible_iff compatY).mp
        (letValueKind_of_matchesType hLVK hTyDecl hNotVoid hEr (hMatches tDecl hTyDecl))
    have persistent : PersistentPreserved st.rt.heap (Spec.alloc heap (.closure decl.name arity (fixed ++ args))).1 :=
      persistentPreserved_trans (transferred_keeps live transfer) persStep
    have cachesTaken := st.cachesRel.frame (after := inApplication st.store mem₂ ⟨a, decl.name, arity, ks, lanes⟩ 0)
      (.refl _) ⟨rfl, rfl, rfl⟩
    have hAtNext := at3.trans (congrArg Sum.inr nextEq)
    have empty : out.values = [] := outEq.trans st.emptyStack
    have unwound := unwind_under_labels hostedAtomic (fun s => s.host.runtime.trace)
      (readReturn (readInstance art init)) (classifyHeapTrap (viewEvents fun e => e) (services.trap tgt))
      art.adapted.wasmModule hosts.env (depth := depth) (rest := .localGet dest :: .localSet dest :: (restProg ++ st.outer))
      (frames := st.curLabels ++ st.restWasm)
      empty (by rw [List.append_assoc]; exact later)
    have bound' : (Spec.boundScope st.sc d.fvarId v).get d.fvarId = .ok v := by
      simp [Spec.boundScope, Spec.Scope.get, Spec.need]
    obtain ⟨w', inOut, _⟩ := img'.reads trivial bound'
    obtain ⟨dest', slot', loaded⟩ := img'.physical inOut
    cases Option.some.inj (slot'.symm.trans slot)
    have landed := reload_result_local hostedAtomic (fun s => s.host.runtime.trace)
      (readReturn (readInstance art init)) (classifyHeapTrap (viewEvents fun e => e) (services.trap tgt))
      art.adapted.wasmModule hosts.env rfl rfl loaded empty unwound
    refine ⟨.next
      { st with
        n := st.n + 3, time := time₂ + ac.toArray.size + 2 + depth + 1 + 2
        sc := Spec.boundScope st.sc d.fvarId v, body := tail
        rt := { st.rt with heap := (Spec.alloc heap (.closure decl.name arity (fixed ++ args))).1 }
        am := am', store := replaceHeap (inApplication st.store mem₂ ⟨a, decl.name, arity, ks, lanes⟩ 0) mem₃, ls := out
        code := rest, prog := restProg, curFlow := flowRest
        bodySub := .letTail (hBody ▸ st.bodySub)
        checkCode := ⟨g', hChkRest⟩, compiled := hRest, emitted := emitRest
        validated := hValRest, image := img', emptyStack := empty
        kindSound := KindSound.bind st.kindSound hValKy
        hygiene := by simpa [Spec.boundScope] using hTailHyg
        labelStack := (st.labelStack.weakenFlow hBr).extendEnv (hEnvExtD v)
        stackRel := st.stackRel.mono customFrameMono ext
        sourceAt := hAtNext
        cachesRel := cachesTaken.replaceHeap ext _
        genuineLift := fun hGen hP => st.genuineLift hGen
          (persistentPreserved_trans persistent hP)
        amExt := st.amExt.trans ext, heapRel := postHeap, ready := rfl
        descriptors := st.descriptors, idle := rfl, dispatch := st.dispatch
        chargeKeep := fun hG {extra} b =>
          keepCharge (traceBytes st.rt.trace + extra) (charged _ (st.chargeKeep hG b))
        targetAt := landed }
      (by dsimp only; omega) (by dsimp only; omega) (.inl (by dsimp only; omega))⟩
  · refine ⟨.exhaustion failAt witness cut ?_ idxEq classified liveAt stopped⟩
    intro hG extra hWithin room hSmall
    have hSmallBound := hSmall (st.n + 3) _ at3
    dsimp only at hSmallBound noRoom
    exact noRoom (traceBytes st.rt.trace + extra) (charged _ (st.chargeKeep hG hWithin)) (by omega)

end FirTalos.HostedSteps
