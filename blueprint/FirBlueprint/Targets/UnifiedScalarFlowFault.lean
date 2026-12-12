import FirBlueprint.Targets.UnifiedIncrementOverflowTrace
import FirBlueprint.Targets.UnifiedScalarFlowLimits

/-! A charged prefix ending in the first overflowing increment of a
live ordinary object. The fault is lifted through the real compiled
declaration, including its resolved import and local slot. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Targets.ScalarFragment (scalarBoxAllocationBytes)
open private LocalFrame.rcOperand from FirBlueprint.Targets.UnifiedFragmentExecution
open private runValue declarationAbi from FirBlueprint.Targets.UnifiedFragmentPreservation

namespace FirBlueprint.Targets.UnifiedFragment.ScalarFlow

open IncrementOverflowTrace

inductive Overflow (p : ImpureProgram) :
    RuntimeState → Env → LCNF.Code .impure → Nat → RuntimeState → Nat → Prop where
  | stop {id : FVarId} (arg : lookup env id = some (.object (.heap l)))
      (cellAt : findCell? rt.heap l = some c) (live : c.live = true)
      (ordinary : c.persistent = false) (crossing : UInt32.size ≤ c.rc + amount) :
      Overflow p rt env (.inc id amount true false tail) 0 rt (c.rc + amount)
  | letBind (head : UnifiedLetExecution p rt env decl mid v used)
      (rest : Overflow p mid (bind env decl.fvarId v) tail cost prior attempted) :
      Overflow p rt env (.let decl tail) (used + cost) prior attempted
  | inc {id : FVarId} (arg : lookup env id = some v)
      (raised : incValue rt v n true = .ok next)
      (room : ∀ l c, v = .object (.heap l) → findCell? rt.heap l = some c →
        c.rc + n < UInt32.size)
      (rest : Overflow p next env tail cost prior attempted) :
      Overflow p rt env (.inc id n true false tail) cost prior attempted

def faultPost (prior : RuntimeState) (attempted : Nat) (last : Wasm.Store Host)
    (msg : String) : Prop :=
  last.host.failure? = some (overflowTrap attempted) ∧ msg = failureMessage attempted ∧
    ∃ w, ConcreteRuntimeRel last.host.runtime w prior

private theorem host_overflow {rt : RuntimeState} {w : RefinementWitness} {st : Wasm.Store Host}
    {l : Nat} {word : Word32} {c : HeapCell} {amount : Nat}
    (rel : ConcreteRuntimeRel st.host.runtime w rt)
    (repr : ValueRel w .tobject (.word32 word) (.object (.heap l)))
    (found : findCell? rt.heap l = some c) (live : c.live = true)
    (ordinary : c.persistent = false) (crossing : UInt32.size ≤ c.rc + amount) :
    incrementStep amount true st [physicalOfLane (.word32 word)] =
      .Trap (failureStore st (c.rc + amount)) (failureMessage (c.rc + amount)) := by
  cases repr with | tobject ob =>
    cases ob with | heap ref =>
      cases ref with | mapped mapped =>
        obtain ⟨_, old, related⟩ := rel.heap.concreteToSemantic _ _ mapped
        cases Option.some.inj (found.symm.trans old)
        obtain ⟨header, read, _, normal, pers, rc⟩ := (related.live_of_eq_true live).ownershipHeader
        have addr := (MemoryState.PrefixExtension.readLiveHeader_facts _ _ _ read).1
        exact incrementStep_overflow st (UInt32.ofNat word.value) header c.rc amount
          (by simpa) (by simpa) normal (pers.trans ordinary) rc (Nat.not_lt.mpr crossing)

private theorem Overflow.wp {p entry rootCtx rootCode sym rootFn target hosts exportName
    rt env body bytes prior attempted}
    (src : UnifiedProgram p entry)
    (root : ConcreteSupportedExport p rootCtx rootCode sym rootFn target hosts exportName)
    (fault : Overflow p rt env body bytes prior attempted) :
    ∀ {ctx scope result fn labels code st ls w}, ctx.program = p →
      PreparedBody p ctx scope [] result body → LocalLayoutAligned ctx fn →
      CodeAdapted ctx sym fn labels body code →
      ExecutionState unifiedProvider rt st w bytes → LocalFrame fn w env ls →
      ∀ suffix, Wasm.wp target.wasmModule (code ++ suffix)
        (ConcreteFunctionFaultPost (faultPost prior attempted)) st ls hosts.env := by
  have valid := resolveHosts_satisfy_of_adapt root.adapted root.hostsResolved
  induction fault with
  | stop arg found live ordinary crossing =>
    intro ctx scope result fn labels code st ls w prog ready layout ad state frame suffix
    obtain ⟨_, read, obj, _⟩ := ready.incParts
    obtain ⟨i, index, rest, slot, kindAt, called, compiled, rfl⟩ :=
      CodeAdapted.inc_eq layout (ready.aligned read) ad
    obtain ⟨word, loaded, repr⟩ := LocalFrame.rcOperand frame arg slot kindAt obj
    have trap := host_overflow state.related repr found live ordinary crossing
    obtain ⟨imp, imported, hi, contract, params, count⟩ := root.runtimeCallsAligned called
    exact wp_effect_localGets_of_trap (indices := [i])
      (physicalArgs := [physicalOfLane (.word32 word)]) (tail := ls.values)
      (.cons loaded .nil) imported valid hi contract params trap
      ⟨rfl, rfl, w, state.related⟩
  | inc arg raised room rest ih =>
    intro ctx scope result fn labels code st ls w prog ready layout ad state frame suffix
    obtain ⟨_, read, obj, prepared⟩ := ready.incParts
    obtain ⟨i, index, rest, slot, kindAt, called, compiled, rfl⟩ :=
      CodeAdapted.inc_eq layout (ready.aligned read) ad
    obtain ⟨word, loaded, repr⟩ := LocalFrame.rcOperand frame arg slot kindAt obj
    obtain ⟨after, invoked, post⟩ := state.increment repr raised room
    obtain ⟨imp, imported, hi, contract, params, count⟩ := root.runtimeCallsAligned called
    exact wp_effect_localGets (indices := [i]) (physicalArgs := [physicalOfLane (.word32 word)])
      (tail := ls.values) (.cons loaded .nil) imported valid hi contract params count invoked
      (ih prog prepared layout compiled post frame suffix)
  | letBind step rest ih =>
    intro ctx scope result fn labels code st ls w prog ready layout ad state frame suffix
    obtain ⟨_, _, ann, admitted, selected, slot, prepared⟩ := ready.letParts
    obtain ⟨_, _, _, _, _, rc, tc, ra, ta, index, rfl⟩ := CodeAdapted.let_eq ad
    obtain ⟨_, index', typed⟩ := layout slot
    obtain rfl := Option.some.inj (index'.symm.trans index)
    obtain ⟨_, _, _, grows, state, repr, ran⟩ :=
      runValue src prog layout ready.aligned root.runtimeCallsAligned root.externalCallsAligned
        valid step ann admitted selected rc ra state frame
    obtain ⟨ls', stored, frame'⟩ := frame.write grows index typed repr
    have more := ih prog prepared layout ⟨_, tc, ta⟩ state frame' suffix
    rw [List.append_assoc, List.cons_append]
    apply ran
    apply FirTalos.Concrete.wp_localSet_of_set stored
    rwa [← frame'.empty]

/-- The selected compiler export traps before running the suffix. Its
physical state still represents the exact source runtime at the crossing.
No layout, import index or instruction trace is assumed. -/
theorem Overflow.compiled {p entry sym target hosts decl body env rt bytes prior attempted
    w st inputs physical kinds}
    (src : UnifiedProgram p entry)
    (lowered : lowerSupported p = .ok sym) (adapted : FirTalos.adapt sym = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts sym = .ok hosts)
    (found : p.findDecl? entry = some decl) (source : decl.value = .code body)
    (params : declarationParameterKinds? p decl = some kinds)
    (bound : bindParams decl.params inputs = .ok env)
    (args : ConstructorArgumentsRelated w kinds.toList physical inputs.toList)
    (state : ExecutionState unifiedProvider rt st w bytes)
    (fault : Overflow p rt env body bytes prior attempted) :
    ConcreteExportTrapsWith hosts.env target.wasmModule entry.toString st physical.reverse
      (faultPost prior attempted) := by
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
  have trapped := fault.wp src root row.contextProgram ready row.localsAligned row.bodyAdapted
    state frame (functionTerminal sym fn)
  rw [← row.targetBodyEq] at trapped
  refine ⟨_, row.canonicalExport src.namesUnique lowered adapted, ?_⟩
  apply concreteTrapsWith_of_wp_body_at row.notImport row.targetFunctionFound
  have arity : row.targetFunction.numParams = physical.reverse.length := by simpa using size
  rw [arity, List.take_length, List.reverse_reverse]
  exact trapped


end FirBlueprint.Targets.UnifiedFragment.ScalarFlow
