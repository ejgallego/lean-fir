module

public import FirTalos.HostedForward
public import FirTalos.HostedReadFaults
public import Fir.Compiler.HeapConstructors
import all Fir.Compiler.PrimitiveHost
import all FirTalos.HostedContinuation
import all FirTalos.HostedReturn
import Fir.LeanIR.CoreBodies

/-!
# Immediate results and constructor tags

The empty constructor import encodes a tag directly. This path is
independent of the current heap cursor, even at the address-space limit.
-/

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open scoped Fir.LeanIR.Spec.RC
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace

open ReadSafety
open private split_program from FirTalos.HostedContinuation
open private return_source return_adapted execute_return from FirTalos.HostedReturn
open private return_compiled from FirTalos.HostedReturn

variable {mod : Spec.Module} {entry : Name} {input : SourceInput}
  {oracle : Spec.ExternalOracle .bits32} {n time : Nat} {sc : Spec.Scope .bits32}
  {ctx : Fir.Wasm.Context} {fn : Fir.Wasm.Function} {src : Fir.Wasm.Module}
  {code : List Fir.Wasm.Instruction} {program outer : Wasm.Program}
  {ls : Wasm.Locals} {cache : CacheProjection} {fallback : Nat → Wasm.Store Host → HostedOutcome}
  {wm : Wasm.Module} {env : Wasm.HostEnv Host} {initial : StructuredWasmState Host}
  {store : Wasm.Store Host} {am : AddrMap} {ty : ImpureType} {x : FVarId}

/-- Return lanes which can never introduce an owned pointer into the result roots. -/
inductive ImmediateReturn : ImpureType → Prop where
  | scalar (t : ScalarType) : ImmediateReturn (.scalar t)
  | tagged : ImmediateReturn .tagged

theorem ImmediateReturn.run (immediate : ImmediateReturn ty)
    (safe : NoLocalFault mod entry oracle input)
    (sourceAt : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc (.return x),[],input.rt⟩)
    (result : sc.result = some ty)
    (compiled : compileCode ctx (.return x) = .ok code)
    (emitted : instructions src fn [] code = .ok program)
    (image : LocalImage am sc (fun _ => True) fn ls) (empty : ls.values = [])
    (targetAt : atTime (returnMachine cache fallback wm env) initial time =
      .inr ⟨store,.running ls (program ++ outer),[]⟩) :
    ∃ v c, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (n+1) = .inr ⟨.ret v, [], input.rt⟩ ∧
      v.loc? = none ∧ SpecValueRel am c v ∧
      atTime (returnMachine cache fallback wm env) initial (time+4) =
        .inl (.terminates store.host.runtime.trace store.host.runtime.world
          ⟨⟨store.host.runtime.heap,cache store⟩,c⟩) := by
  specialize safe (n+1)
  have unmasked : (ty == .erased || ty == .void) = false := by cases immediate <;> rfl
  have ret : ∃ v, sc.get x = .ok v ∧ v.loc? = none ∧
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (n+1) = .inr ⟨.ret v, [], input.rt⟩ := by
    rw [Spec.atTime, sourceAt] at safe ⊢
    simp only [Spec.step, Spec.advance, Spec.runCode, Spec.Scope.get, Spec.need,
      result, Spec.checkedValue, unmasked, Bool.false_eq_true, ↓reduceIte,
      Spec.ensure, bind, Except.bind, pure, Except.pure] at safe ⊢
    cases read : sc.env.lookup x with
    | none => simp [read] at safe
    | some v =>
      cases check : v.matchesType ty with
      | false => simp [read,check] at safe
      | true =>
        refine ⟨v,rfl,?_,by simp [check]⟩
        cases v with
        | scalar | erased => rfl
        | object obj =>
          cases obj with
          | tagged => rfl
          | heap => cases immediate <;> contradiction
  obtain ⟨v,read,loc,source⟩ := ret
  obtain ⟨c,get,val⟩ := image.reads trivial read
  obtain ⟨i,pos,load⟩ := image.physical get
  rw [return_compiled compiled] at emitted
  rw [return_adapted emitted pos] at targetAt
  exact ⟨v,c,source,loc,val,execute_return (c := c) targetAt load empty⟩

variable {info : LCNF.CtorInfo} {d : LCNF.LetDecl .impure} {tail : Spec.Code}
  {kind : AbiKind} {target : AdaptedModule} {spell : Name → String}
  {hosts : FirTalos.Concrete.ResolvedHosts}

private theorem no_fields (tag : info.isRef = false) :
    info.size = 0 ∧ info.usize = 0 ∧ info.ssize = 0 := by
  simp [Fir.LeanIR.CoreBodies.ctorInfo_isRef] at tag
  omega

theorem enum_compiled (ctor : d.value = .ctor info #[])
    (compiled : compileLetValue ctx d = .ok code) :
    ∃ k, code = [.call (.runtime (.allocCtor info #[] k))] := by
  obtain ⟨kinds,k,eq,count⟩ := compiled_constructor ctor compiled
  have nil : kinds = #[] := Array.eq_empty_of_size_eq_zero count
  exact ⟨k, by simpa [nil] using eq⟩

theorem enum_call (tag : info.isRef = false)
    (bound : info.cidx ≤ WordSize.bits32.maxTaggedPayload)
    (store : Wasm.Store Host) (kind : AbiKind) :
    (allocCtorFn info #[] kind).invoke store [] =
      .Return [physicalOfLane (ConcreteValue.word32
        (Word32.encodeImmediate info.cidx bound)).toLaneValue] (clearFailure store) := by
  obtain ⟨size,usize,ssize⟩ := no_fields tag
  change info.cidx ≤ maxImmediatePayload at bound
  have fits : Spec.layoutFits .bits32 .leanC info := by
    simp [Spec.layoutFits, tag, bound]
  have u32 : info.cidx < UInt32.size :=
    Nat.lt_of_le_of_lt bound (by decide)
  have u64 : info.cidx < UInt64.size :=
    Nat.lt_of_le_of_lt bound (by decide)
  have allocated : allocateConstructor store.host.runtime.heap info #[] =
      .ok (store.host.runtime.heap, Word32.encodeImmediate info.cidx bound) := by
    simp [allocateConstructor, size, usize, ssize, fits, uint32Field, u32,
      UInt32.toNat_ofNat_of_lt' u32, UInt64.toNat_ofNat_of_lt' u64, encodeTagged,
      bound, bind, Except.bind]
  simp only [allocCtorFn, allocCtorStep, List.length_nil, Array.size_empty, ↓reduceIte,
    decodeConstructorWords]
  change (match allocateConstructor store.host.runtime.heap info #[] with
    | .ok (heap, word) => Wasm.HostResult.Return [.i32 (UInt32.ofNat word.value)] (replaceHeap (clearFailure store) heap)
    | .error failure => trap (clearFailure store) (.runtime failure.toTrap)) = _
  rw [allocated]
  rfl

theorem enum_safe (tag : info.isRef = false)
    (bound : info.cidx ≤ WordSize.bits32.maxTaggedPayload) (kind : AbiKind) :
    PlainInvoke (allocCtorFn info #[] kind) := by
  intro store args
  cases args with
  | nil =>
    rw [enum_call tag bound]
    intro _ eq
    cases eq
  | cons v vs =>
    simp only [allocCtorFn, allocCtorStep, List.length_cons, Array.size_empty,
      Nat.succ_ne_zero, ↓reduceIte]
    intro _ eq
    cases eq

private theorem enum_source (ctor : d.value = .ctor info #[])
    (tag : info.isRef = false) (bound : info.cidx ≤ WordSize.bits32.maxTaggedPayload)
    (kept : ∀ t, ImpureType.ofExpr? d.type = some t → t ≠ .erased ∧ t ≠ .void)
    (safe : NoLocalFault mod entry oracle input)
    (sourceAt : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc (.let d tail),[],input.rt⟩) :
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (n+1) =
      .inr ⟨.code (Spec.boundScope sc d.fvarId (.object (.tagged info.cidx bound))) tail,
        [],input.rt⟩ := by
  specialize safe (n+1)
  rw [Spec.atTime,sourceAt] at safe ⊢
  have fits : Spec.layoutFits .bits32 .leanC info := by
    simp only [Spec.layoutFits, tag, Bool.false_eq_true, ↓reduceIte, decide_eq_true bound]
  have size := (no_fields tag).1
  simp only [Spec.step, Spec.advance, Spec.runCode, Spec.evalLet, ctor, tag, fits, size,
    Spec.ensure, Spec.tag, bound, Array.size_empty, beq_self_eq_true, Bool.and_true,
    Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, bind, Except.bind, pure, Except.pure] at safe ⊢
  cases type : ImpureType.ofExpr? d.type with
  | none => simp [type,Spec.need] at safe
  | some t =>
    obtain ⟨e,z⟩ := kept t type
    have rep : (t == .erased || t == .void) = false := by
      cases t <;> first | rfl | contradiction
    simp only [type, Spec.need, Spec.continueLet, Spec.checkedValue, rep, Bool.false_eq_true,
      ↓reduceIte, Spec.ensure, bind, Except.bind, pure, Except.pure] at safe ⊢
    split_ifs at safe ⊢ <;> first | contradiction | rfl

theorem enum_step (ctor : d.value = .ctor info #[])
    (tag : info.isRef = false) (bound : info.cidx ≤ WordSize.bits32.maxTaggedPayload)
    (kept : ∀ t, ImpureType.ofExpr? d.type = some t → t ≠ .erased ∧ t ≠ .void)
    (safe : NoLocalFault mod entry oracle input)
    (sourceAt : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc (.let d tail),[],input.rt⟩)
    (compiled : compileCode ctx (.let d tail) = .ok code)
    (emitted : instructions src fn [] code = .ok program)
    (image : LocalImage am sc (fun _ => True) fn ls)
    (adapted : adapt src spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts src = .ok hosts)
    (ready : clearFailure store = store)
    (targetAt : atTime (returnMachine cache fallback target.wasmModule hosts.env) initial time =
      .inr ⟨store,.running ls (program ++ outer),[]⟩) :
    ∃ v out rest last, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (n+1) =
        .inr ⟨.code (Spec.boundScope sc d.fvarId v) tail,[],input.rt⟩ ∧
      compileCode ctx tail = .ok rest ∧ instructions src fn [] rest = .ok last ∧
      Nonempty (LocalImage am (Spec.boundScope sc d.fvarId v) (fun _ => True) fn out) ∧
      out.values = ls.values ∧
      atTime (returnMachine cache fallback target.wasmModule hosts.env) initial (time+2) =
        .inr ⟨store,.running out (last ++ outer),[]⟩ := by
  have reached := enum_source ctor tag bound kept safe sourceAt
  obtain ⟨value,rest,head,compiledRest,rfl⟩ := compileCode_let_inv compiled
  obtain ⟨first,last,part,emittedRest,rfl⟩ := split_program emitted
  obtain ⟨k,rfl⟩ := enum_compiled ctor head
  have invoke := enum_call tag bound store k
  rw [ready] at invoke
  obtain ⟨idx,out,found,write,pars,locals,stack,_,run⟩ := call_set (args := [])
    hostedAtomic (fun s => s.host.runtime.trace) (readReturn cache)
    (classifyHeapTrap (viewEvents id) fallback) adapted resolved part
    (hf := allocCtorFn info #[] k) rfl rfl rfl invoke ls image.shape (fun _ => rfl)
    (last ++ outer) []
  let image' := image.assign found (.refl _) (.tagged info.cidx bound) write pars locals
  refine ⟨_,out,rest,last,reached,compiledRest,emittedRest,⟨{image' with
    reads := fun _ a => image'.reads (.inr trivial) a}⟩,stack,?_⟩
  rw [List.append_assoc] at targetAt
  exact run initial time targetAt


end FirTalos.HostedSteps
