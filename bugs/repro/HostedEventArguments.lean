import FirTalos.HostedOracleBridge
import Fir.Compiler.PrimitiveHeap
import Fir.Wasm.Concrete.SpecHeapRead

/-!
An event of the hosted model stores the addresses of the arguments and not
the objects there. The observer sees only the event. So it cannot tell which
message a panic reported, or which string a public call received.
-/

set_option autoImplicit false
open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap FirTalos.HostedSteps

/-- Every string can be the first object of a memory, at the same address. -/
theorem stringAt (tables : ClosureTables) (x : String) (short : cellBytes (.string x) ≤ wordModulus - 1024) :
    ∃ (t : MemoryState) (a : Word32) (m : AddrMap), a.value = MemoryState.initial.heapCursor ∧
      HeapRel tables #[{ object := .string x }] t m ∧ readStringPayload t a = .ok (stringUtf8Bytes x) := by
  have rel : HeapRel tables #[] MemoryState.initial AddrMap.empty := .initial
  obtain ⟨t, a, ok⟩ := allocateLeaf_enough rel (o := .string x) rfl short
  obtain ⟨_, _, _, alloc, _⟩ := allocateString_decompose _ t x a ok
  have placed := allocateLeaf_placed rel (o := .string x) rfl ok
  obtain ⟨_, next, val⟩ := placed.related ⟨rel, fun _ _ h => by simp [AddrMap.empty] at h⟩
  exact ⟨t, a, _, rel.frontier.allocateObject_address alloc, next.1, next.1.read_string val rfl rfl⟩

structure PanicCoreReporterLaw (services : HostServices) (mod : Spec.Module)
    (tables : ClosureTables) (tgt : TargetOracle) : Prop where
  reportCall : ∀ (decl : Spec.Decl) (attr : ExternAttrData) (req : ConcreteExternalRequest)
      (runtime : ConcreteRuntimeState) (am : AddrMap)
      (sourceHeap retainedHeap nextHeap : Spec.Heap .bits32)
      (v msg : Spec.Value .bits32) (defaultArg : ConcreteValue) (ptr : Word32) (message : String),
      mod.program.findDecl? req.name = some decl →
      decl.value = .extern attr →
      Spec.isPanicCore req.name attr = true →
      req.args = #[.word32 Word32.zero, defaultArg.toLaneValue, .word32 ptr] →
      readStringPayload runtime.heap ptr = .ok (stringUtf8Bytes message) →
      HeapRel tables sourceHeap runtime.heap am →
      SpecValueRel am defaultArg v →
      Spec.retains sourceHeap v = .ok retainedHeap →
      Spec.release retainedHeap msg = .ok nextHeap →
      (∃ mem am',
        (services.externals tgt).call req runtime =
          .ok { value := defaultArg.toLaneValue, heap := mem, world := runtime.world } ∧
        am.Extends am' ∧
        HeapRel tables nextHeap mem am' ∧
        (mem.heapCursor ≤ runtime.heap.heapCursor ∨ WithinCharge mem nextHeap)) ∧
      services.observe tgt (req.event defaultArg.toLaneValue runtime.world) =
        some (.report message)

theorem no_panic_service (services : HostServices) (mod : Spec.Module) (tables : ClosureTables) (tgt : TargetOracle)
    {f : Name} {decl : Spec.Decl} {attr : ExternAttrData} (found : mod.program.findDecl? f = some decl)
    (ext : decl.value = .extern attr) (panics : Spec.isPanicCore f attr = true) :
    ¬ PanicCoreReporterLaw services mod tables tgt := by
  intro law
  let zero : ConcreteValue := .word32 (Word32.encodeImmediate 0 (by decide))
  let req (a : Word32) : ConcreteExternalRequest :=
    ⟨f, #[], .const `Nat [], #[], .tobject, #[.word32 Word32.zero, zero.toLaneValue, .word32 a]⟩
  have seen : ∀ x : String, cellBytes (.string x) ≤ wordModulus - 1024 → ∀ a : Word32,
      a.value = MemoryState.initial.heapCursor →
      services.observe tgt ((req a).event zero.toLaneValue 0) = some (.report x) := by
    intro x short a at_
    obtain ⟨t, b, m, at', rel, read⟩ := stringAt tables x short
    obtain rfl : a = b := by
      obtain ⟨a, _⟩ := a; obtain ⟨b, _⟩ := b
      cases at_.trans at'.symm; rfl
    exact (law.reportCall decl attr (req a) { heap := t } m
      #[{ object := .string x }] _ _ (.object (.tagged 0 (by decide))) (.object (.heap 0)) zero a x
      found ext panics rfl read rel (.tagged 0 (by decide)) rfl rfl).2
  have one := seen "a" (by decide) ⟨1024, by decide⟩ rfl
  have two := seen "b" (by decide) ⟨1024, by decide⟩ rfl
  exact absurd (Observed.report.inj (Option.some.inj (one.symm.trans two))) (by decide)

/-- The same for the replies of a public host. The contract asks such a host to report the string itself. -/
theorem no_public_service (services : HostServices) (tgt : TargetOracle) {req : ConcreteExternalRequest}
    {before before' : ConcreteRuntimeState} {v : ConcreteValue} {t t' : MemoryState} {w : Nat} {o o' : Observed} (ne : o ≠ o')
    (one : tgt req.name (req.args.map ConcreteValue.ofLaneValue) before.heap before.world = .ok v t w (some o))
    (two : tgt req.name (req.args.map ConcreteValue.ofLaneValue) before'.heap before'.world = .ok v t' w (some o')) :
    ¬ ExternalOracleObservationLaw services tgt := by
  intro law
  have a := law req before v t w _ one
  have b := law req before' v t' w _ two
  exact ne (Option.some.inj (a.symm.trans b))

#print axioms no_panic_service
#print axioms no_public_service
