import FirBlueprint.Targets.UnifiedScalarFlowCursor

/-! Prefixes ending at return or the first exhausted allocation. Keep the
physical cursor and the related source runtime at the failing call. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Targets.ScalarFragment (scalarBoxAllocationBytes)

open FirTalos
open private LocalFrame.rcOperand from FirBlueprint.Targets.UnifiedFragmentExecution
open private runValue declarationAbi from FirBlueprint.Targets.UnifiedFragmentPreservation

namespace FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family

open UnboxFrame.Entry (bytes)

inductive Price (env : Env) : LCNF.LetDecl .impure → Nat → Prop where
  | box {x : BoxedScalar} (allowed : Allowed x.kind)
      (arg : lookup env (scalarId (n+1)) = some x.semanticValue) :
      Price env (pack x.kind n) (bytes x)
  | read (allowed : Allowed k) (arg : lookup env (boxId n) = some obj) :
      Price env (unpack k n) 0

inductive RoundPath (p : ImpureProgram) :
    RuntimeState → Env → LCNF.Code .impure → Nat → RuntimeState → Option Value → Prop where
  | ret {id : FVarId} (arg : lookup env id = some v) :
      RoundPath p rt env (.return id) 0 rt (some v)
  | stop {x : BoxedScalar} (allowed : Allowed x.kind)
      (arg : lookup env (scalarId (n+1)) = some x.semanticValue)
      (large : bytes x = 40) :
      RoundPath p rt env (.let (pack x.kind n) tail) 0 rt none
  | letBind (head : UnifiedLetExecution p rt env decl mid v used) (price : Price env decl used)
      (rest : RoundPath p mid (bind env decl.fvarId v) tail cost prior result?) :
      RoundPath p rt env (.let decl tail) (used + cost) prior result?
  | inc {id : FVarId} (arg : lookup env id = some v)
      (raised : incValue rt v n true = .ok next)
      (room : ∀ l c, v = .object (.heap l) → findCell? rt.heap l = some c →
        c.rc + n < UInt32.size)
      (rest : RoundPath p next env tail cost prior result?) :
      RoundPath p rt env (.inc id n true false tail) cost prior result?

def spacePost (prior : RuntimeState) (cursor : Nat) (last : Wasm.Store Host)
    (msg : String) : Prop :=
  AddressSpace.exhaustedPost cursor last msg ∧
    msg = s!"FIR concrete host failure: {repr (AddressSpace.outOfSpace cursor)}" ∧
    ∃ w, ConcreteRuntimeRel last.host.runtime w prior

theorem Price.cursor {ctx fn sym labels target hosts ls w rt env d used raw code out next} {st : Wasm.Store Host}
    (price : Price env d used)
    (layout : LocalLayoutAligned ctx fn)
    (calls : ConcreteRuntimeCallsAligned sym target hosts)
    (valid : hosts.env.Satisfies target.wasmModule hosts.spec)
    (compiled : compileLetValue ctx d = .ok raw)
    (adapted : instructions sym fn labels raw = .ok code)
    (related : ConcreteRuntimeRel st.host.runtime w rt) (frame : LocalFrame fn w env ls)
    (ran : ∀ rest Q, Wasm.wp target.wasmModule rest Q next {ls with values := [out]} hosts.env →
      Wasm.wp target.wasmModule (code ++ rest) Q st ls hosts.env) :
    next.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor + used := by
  cases price with
  | box allowed arg =>
    obtain ⟨_, call⟩ := pack_import allowed calls layout frame arg compiled adapted
    exact call.cursor valid (box_cursor related.heap.frontier) ran
  | read allowed arg =>
    obtain ⟨_, call⟩ := unpack_import allowed calls layout frame arg compiled adapted
    exact call.cursor valid unbox_cursor ran

private theorem inc_cursor {rt v amount next w word after} {st : Wasm.Store Host}
    (related : ConcreteRuntimeRel st.host.runtime w rt)
    (repr : ValueRel w .tobject (.word32 word) v)
    (raised : incValue rt v amount true = .ok next)
    (room : ∀ l c, v = .object (.heap l) → findCell? rt.heap l = some c →
      c.rc + amount < UInt32.size)
    (invoked : (incrementFn amount true).invoke st [physicalOfLane (.word32 word)] =
      .Return [] after) :
    after.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor := by
  obtain ⟨heap, called, _, move, _⟩ :=
    incrementStep_of_refines_with_capacity related repr raised room
  have eq := invoked.symm.trans called
  cases eq
  exact move

def resultPost (prior : RuntimeState) (cursor : Nat) (result? : Option Value) :
    Wasm.Assertion Host :=
  match result? with
  | none => ConcreteFunctionFaultPost (spacePost prior cursor)
  | some v => fun
    | .Return last [word] => last.host.runtime.heap.heapCursor = cursor ∧
        ∃ w k, ExecutionState unifiedProvider prior last w 0 ∧ PhysicalValueRel w k word v
    | _ => False

theorem RoundPath.wp {p entry rootCtx rootCode sym rootFn target hosts exportName
    rt env body bytes prior cursor result?}
    (src : UnifiedProgram p entry)
    (root : ConcreteSupportedExport p rootCtx rootCode sym rootFn target hosts exportName)
    (short : result? = none → wordModulus < cursor + 40)
    (fault : RoundPath p rt env body bytes prior result?) :
    ∀ {ctx scope result fn labels code st ls w}, ctx.program = p →
      PreparedBody p ctx scope [] result body → LocalLayoutAligned ctx fn →
      CodeAdapted ctx sym fn labels body code →
      ExecutionState unifiedProvider rt st w bytes → LocalFrame fn w env ls →
      st.host.runtime.heap.heapCursor + bytes = cursor →
      ∀ suffix, Wasm.wp target.wasmModule (code ++ suffix)
        (resultPost prior cursor result?) st ls hosts.env := by
  have valid := resolveHosts_satisfy_of_adapt root.adapted root.hostsResolved
  induction fault with
  | ret arg =>
    intro ctx scope result fn labels code st ls w prog ready layout ad state frame boundary suffix
    obtain ⟨_, _, _, index, atSlot, rfl⟩ := CodeAdapted.return_eq layout ad
    obtain ⟨word, read, repr⟩ := frame.read arg index atSlot
    simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, read, Wasm.wp_ret_cons, frame.empty]
    exact ⟨boundary, w, _, state, repr⟩
  | @stop n env rt tail x allowed arg large =>
    intro ctx scope result fn labels code st ls w prog ready layout ad state frame boundary suffix
    specialize short rfl
    obtain ⟨_, _, _, _, _, rc, _, ra, _, _, rfl⟩ := CodeAdapted.let_eq ad
    obtain ⟨k, call⟩ := pack_import allowed root.runtimeCallsAligned layout frame arg rc ra
    have failed := AddressSpace.Writer.exhausted (x := x)
      state.related.heap.frontier state.budget (by
        intro budget
        have h := budget.2
        rw [large] at h
        omega)
    have operation : boxStep x.kind k st [physicalOfLane x.lane] =
        FirTalos.Concrete.trap (clearFailure st)
          (AddressSpace.outOfSpace st.host.runtime.heap.heapCursor) := by
      simp [boxStep, show (clearFailure st).host.runtime.heap = st.host.runtime.heap by rfl, failed]
      rfl
    rw [List.append_assoc]
    subst cursor
    exact call.traps valid operation ⟨⟨rfl, short, rfl⟩, rfl, w, state.related⟩ _
  | inc arg raised room rest ih =>
    intro ctx scope result fn labels code st ls w prog ready layout ad state frame boundary suffix
    obtain ⟨_, read, obj, prepared⟩ := ready.incParts
    obtain ⟨i, index, rest, slot, kindAt, called, compiled, rfl⟩ :=
      CodeAdapted.inc_eq layout (ready.aligned read) ad
    obtain ⟨word, loaded, repr⟩ := LocalFrame.rcOperand frame arg slot kindAt obj
    obtain ⟨after, invoked, post⟩ := state.increment repr raised room
    have same := inc_cursor state.related repr raised room invoked
    obtain ⟨imp, imported, hi, contract, params, count⟩ := root.runtimeCallsAligned called
    exact wp_effect_localGets (indices := [i]) (physicalArgs := [physicalOfLane (.word32 word)])
      (tail := ls.values) (.cons loaded .nil) imported valid hi contract params count invoked
      (ih short prog prepared layout compiled post frame (by rw [same, boundary]) suffix)
  | letBind step price rest ih =>
    intro ctx scope result fn labels code st ls w prog ready layout ad state frame boundary suffix
    obtain ⟨_, _, ann, admitted, selected, slot, prepared⟩ := ready.letParts
    obtain ⟨_, _, _, _, _, rc, tc, ra, ta, index, rfl⟩ := CodeAdapted.let_eq ad
    obtain ⟨_, index', typed⟩ := layout slot
    obtain rfl := Option.some.inj (index'.symm.trans index)
    obtain ⟨_, _, _, grows, post, repr, ran⟩ :=
      runValue src prog layout ready.aligned root.runtimeCallsAligned root.externalCallsAligned
        valid step ann admitted selected rc ra state frame
    obtain ⟨ls', stored, frame'⟩ := frame.write grows index typed repr
    have move := price.cursor layout root.runtimeCallsAligned valid rc ra state.related frame ran
    have more := ih short prog prepared layout ⟨_, tc, ta⟩ post frame' (by
      rw [move, Nat.add_assoc, boundary]) suffix
    rw [List.append_assoc, List.cons_append]
    apply ran
    apply FirTalos.Concrete.wp_localSet_of_set stored
    rwa [← frame'.empty]

/-- The selected export fails at the first unaffordable allocation. -/
theorem RoundPath.traps {p entry sym target hosts decl body env rt bytes prior cursor
    w st inputs physical kinds}
    (src : UnifiedProgram p entry)
    (lowered : lowerSupported p = .ok sym) (adapted : FirTalos.adapt sym = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts sym = .ok hosts)
    (found : p.findDecl? entry = some decl) (source : decl.value = .code body)
    (params : declarationParameterKinds? p decl = some kinds)
    (bound : bindParams decl.params inputs = .ok env)
    (args : ConstructorArgumentsRelated w kinds.toList physical inputs.toList)
    (state : ExecutionState unifiedProvider rt st w bytes)
    (boundary : st.host.runtime.heap.heapCursor + bytes = cursor)
    (short : wordModulus < cursor + 40)
    (fault : RoundPath p rt env body bytes prior none) :
    ConcreteExportTrapsWith hosts.env target.wasmModule entry.toString st physical.reverse
      (spacePost prior cursor) := by
  have name : decl.name = entry := beq_iff_eq.mp (Array.find?_some
    (p := fun d : LCNF.Decl .impure => d.name == entry) found)
  subst entry
  obtain ⟨_, abi⟩ := declarationAbi src (Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some found))
  obtain ⟨_, _, root, _, _⟩ := ConcreteSupportedExport.exists_ofSupportedPipeline
    ((wasmSupported_iff_closureFlowSafe_of_lowerSupported lowered).mp src.supported)
      lowered adapted resolved found source abi
  let caller : Context := {program := p, localKinds := [], cachedDeclarations := cachedDeclarationNames p}
  obtain ⟨_, fn, _, ⟨row⟩⟩ := ConcreteGeneratedInternalDeclaration.exists_ofSupportedPipeline
    (caller := caller) rfl rfl src.namesUnique lowered adapted found source abi
  obtain ⟨scope, ready⟩ := PreparedBody.entry src (row.toSupportedFunction root)
  obtain ⟨frame, size⟩ := generatedEntryFrame row params bound args
  have trapped := fault.wp src root (fun _ => short) row.contextProgram ready row.localsAligned row.bodyAdapted
    state frame boundary (functionTerminal sym fn)
  rw [← row.targetBodyEq] at trapped
  refine ⟨_, row.canonicalExport src.namesUnique lowered adapted, ?_⟩
  apply concreteTrapsWith_of_wp_body_at row.notImport row.targetFunctionFound
  have arity : row.targetFunction.numParams = physical.reverse.length := by simpa using size
  rw [arity, List.take_length, List.reverse_reverse]
  exact trapped

end FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family
