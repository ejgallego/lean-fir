import Batteries.Tactic.OpenPrivate
import FirTalos.Binary.HostedClosureMatches

open Lean Fir.LeanIR Fir.Wasm Fir.Wasm.Concrete Fir.Compiler
open FirTalos.Concrete FirTalos.Binary
open Fir.Wasm.Emit.ResidentRuntime

namespace ClosureErasedDescriptor

abbrev Tables := Fir.Wasm.Concrete.SpecHeap.ClosureTables
def erasedTables : Tables := { dispatch := #[`f], descriptors := #[#[.erased]] }

def erasedConcreteRun : Except ConcreteError (Nat × Nat × Nat × Nat × Nat × Nat × Nat) := do
  let (s1, child) ← allocateString MemoryState.initial "child"
  let (s2, parent) ← allocateClosure s1 erasedTables.dispatch erasedTables.descriptors
    `f 2 #[.erased] #[.word32 child]
  let s3 ← incrementReference s2 parent 1 true
  let matched ← closureMatches s3 erasedTables.dispatch erasedTables.descriptors parent `f 2 1
  let pBefore ← liftMemory <| s3.readLiveHeader parent
  let cBefore ← liftMemory <| s3.readLiveHeader child
  let (s4, _) ← takeClosureApplication s3 erasedTables.dispatch erasedTables.descriptors parent
  let pAfter ← liftMemory <| s4.readLiveHeader parent
  let cAfter ← liftMemory <| s4.readLiveHeader child
  return (matched.toNat, parent.value, child.value, pBefore.refCount.toNat, cBefore.refCount.toNat,
    pAfter.refCount.toNat, cAfter.refCount.toNat)

def erasedConcreteObserved : Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
  match erasedConcreteRun with
  | .ok result => some result
  | .error _ => none
#guard match erasedConcreteObserved with
  | some (matched, parent, child, parentBefore, childBefore, parentAfter, childAfter) =>
      matched == 1 && parent == 1064 && child == 1024 &&
      parentBefore == 2 && childBefore == 1 && parentAfter == 1 && childAfter == 2
  | none => false

def erasedResidentModule : Except LinkError Fir.Wasm.Module :=
  internalizeClosureMatches
    { imports := #[], functions := #[], exports := #[], initializers := #[]
      runtimeOperations := #[.closureMatches `f 2 1]
      closureDispatch := erasedTables.dispatch
      closureDescriptors := erasedTables.descriptors
      globals := #[{ kind := .tobject, init := .i32 0 },
                    { kind := .uint32, init := .i32 0 }] }
    false

def emittedTakeFunction? : Option Function :=
  match erasedResidentModule with
  | .error _ => none
  | .ok module => module.functions.find? (fun fn => fn.name == `fir_take_closure_application)

#guard emittedTakeFunction?.isSome = true

def emittedTakeHasIncrement : Bool :=
  match emittedTakeFunction? with
  | none => false
  | some take => (Fir.Wasm.collectRuntimeOps #[take]).contains (.inc 1 true)

-- Pre-fix behavior at d57b62b20. The host retained the child but the helper omitted this call.
#guard emittedTakeHasIncrement = false

open Lean.Compiler Fir.LeanIR.Spec Fir.Wasm.Concrete.SpecHeap
open private bind_eq bindList from Fir.LeanIR.Spec.OwnershipParams
def sourceX : FVarId := ⟨`x⟩
def sourceY : FVarId := ⟨`y⟩
def sourceDecl : Decl := {
  name := `f
  params := #[⟨sourceX, `x, Lean.Compiler.LCNF.ImpureType.object, false⟩,
              ⟨sourceY, `y, Lean.Compiler.LCNF.ImpureType.object, false⟩]
  levelParams := []
  type := Lean.Compiler.LCNF.ImpureType.object
  inlineAttr? := none
  value := .code (.return sourceX)
}
def sourceProgram : ImpureProgram := ⟨#[sourceDecl]⟩
def sourceMod : Spec.Module := Spec.Module.ofProgram sourceProgram
def sourceChild : Spec.HeapCell .bits32 := { object := .string "child" }
def sourceParent : Spec.HeapCell .bits32 := { object := .closure `f 2 #[.object (.heap 0)], rc := 2 }
def sourceHeap : Spec.Heap .bits32 := #[sourceChild, sourceParent]
def sourceRoots : Roots := { owned := [1, 1] }
def sourceRuntime : Spec.Runtime .bits32 := { heap := sourceHeap }

theorem sourceBoxedABI : Spec.boxedABI sourceDecl = true := by
  simp [Spec.boxedABI, sourceDecl, ImpureType.ofExpr?_object, ImpureType.isObjectField]

theorem sourceMetaBoxed : (sourceMod.metaOf `f).boxedABI = true := by
  change (sourceProgram.findDecl? `f).any Spec.boxedABI = true
  rw [show sourceProgram.findDecl? `f = some sourceDecl by
    simp [sourceProgram, Program.findDecl?, sourceDecl]]
  simpa using sourceBoxedABI

theorem sourceChildSlots : slotCount sourceHeap noSlots 0 = 1 := by decide
theorem sourceParentSlots : slotCount sourceHeap noSlots 1 = 0 := by decide

theorem sourceOwnership : Ownership sourceMod sourceRuntime sourceRoots noSlots := by
  constructor
  · intro l member
    simp [sourceRoots] at member
    subst l
    exact ⟨sourceParent, by simp [sourceHeap, sourceParent, sourceRuntime], rfl⟩
  · intro l member
    simp [sourceRoots] at member
  · intro p member l points
    simp [sourceRuntime] at member
  · intro l c cell live
    have cell' : sourceHeap[l]? = some c := by simpa [sourceRuntime] using cell
    have hSize : sourceHeap.size = 2 := by simp [sourceHeap]
    have bound : l < 2 := by
      simpa [hSize] using (Array.getElem?_eq_some_iff.mp cell').1
    interval_cases l
    · have eq : c = sourceChild := by
        exact (show sourceChild = c by simpa [sourceHeap] using cell').symm
      subst c
      constructor
      · trivial
      · dsimp [Spec.slotCount, Spec.outgoing, noSlots, sourceRuntime, sourceHeap,
          sourceChild, sourceParent, sourceRoots]
        decide
    · have eq : c = sourceParent := by
        exact (show sourceParent = c by simpa [sourceHeap] using cell').symm
      subst c
      constructor
      · change ∃ d, sourceMod.program.findDecl? `f = some d ∧
          Spec.boxedABI d = true ∧ (sourceMod.metaOf `f).boxedABI = true ∧
          2 = d.params.size ∧ 1 < 2 ∧
          ∃ env, bindParams [] (d.params.extract 0 1) #[.object (.heap 0)] = .ok env
        refine ⟨sourceDecl, ?_, ?_, ?_, ?_, by decide, ?_⟩
        · change sourceProgram.findDecl? `f = some sourceDecl
          simp [sourceProgram, Program.findDecl?, sourceDecl]
        · exact sourceBoxedABI
        · exact sourceMetaBoxed
        · simp [sourceDecl]
        · refine ⟨[(sourceX, .object (.heap 0))], ?_⟩
          rw [bind_eq [] (by simp [sourceDecl])]
          dsimp [bindList, checkedValue, need, ensure, sourceDecl, sourceX, sourceY,
            ImpureType.ofExpr?_object, ImpureType.isObjectField, Spec.Value.matchesType,
            Bind.bind, Except.bind, pure, Except.pure]
          rfl
      · simp [sourceRuntime, sourceParent, sourceRoots, sourceParentSlots]
  · intro l j opened
    simp [noSlots] at opened
  · refine ⟨fun l => if l = 1 then 1 else 0, ?_⟩
    intro l c j v child cell live field closed points
    have cell' : sourceHeap[l]? = some c := by simpa [sourceRuntime] using cell
    have hSize : sourceHeap.size = 2 := by simp [sourceHeap]
    have bound : l < 2 := by
      simpa [hSize] using (Array.getElem?_eq_some_iff.mp cell').1
    interval_cases l
    · have eq : c = sourceChild := by
        exact (show sourceChild = c by simpa [sourceHeap] using cell').symm
      subst c
      change (#[] : Array (Spec.Value .bits32))[j]? = some v at field
      simp at field
    · have eq : c = sourceParent := by
        exact (show sourceParent = c by simpa [sourceHeap] using cell').symm
      subst c
      change (#[.object (.heap 0)] : Array (Spec.Value .bits32))[j]? = some v at field
      cases j with
      | zero =>
        simp at field
        subst v
        have childEq : child = 0 := by
          change some 0 = some child at points
          exact (Option.some.inj points).symm
        subst child
        refine ⟨sourceChild, ?_, rfl, ?_, ?_⟩
        · simp [sourceRuntime, sourceHeap, sourceChild]
        · norm_num
        · simp [sourceParent, sourceChild]
      | succ j => simp at field

def sourceAfter : Spec.Heap .bits32 := #[{ sourceChild with rc := 2 }, { sourceParent with rc := 1 }]

theorem sourceTransferred : Transferred sourceHeap 1 sourceParent
    #[.object (.heap 0)] sourceAfter := by
  unfold Transferred
  simp [sourceParent, sourceChild, sourceHeap, sourceAfter, Spec.HeapCell.exclusive,
    Spec.retains, Spec.release, Spec.releaseAt, Spec.live, Spec.HeapCell.retain,
    need, ensure, Bind.bind, Except.bind, pure, Except.pure]

theorem erasedLayoutAvailable : ∀ (l : Spec.Location) (c : Spec.HeapCell .bits32),
    sourceHeap[l]? = some c → c.live = true →
    LayoutAvailable erasedTables c.object := by
  intro l c cell live
  have hSize : sourceHeap.size = 2 := by simp [sourceHeap]
  have bound : l < 2 := by simpa [hSize] using (Array.getElem?_eq_some_iff.mp cell).1
  interval_cases l
  · have eq : c = sourceChild := by exact (show sourceChild = c by simpa [sourceHeap] using cell).symm
    subst c
    trivial
  · have eq : c = sourceParent := by exact (show sourceParent = c by simpa [sourceHeap] using cell).symm
    subst c
    change 2 < UInt32.size ∧ ∃ i j kinds,
      erasedTables.dispatch.lookup? i = some `f ∧
      erasedTables.descriptors.lookup? j = some kinds ∧ kinds.size = 1 ∧
      ∀ (n : Nat) (k : AbiKind) (v : Spec.Value .bits32),
        kinds[n]? = some k → #[.object (.heap 0)][n]? = some v →
        k.isObjectField = true ∧ ∀ s, v ≠ Spec.Value.scalar s
    refine ⟨by decide, 0, 0, #[.erased], ?_, ?_, by rfl, ?_⟩
    · simp [erasedTables, ClosureDispatchTable.lookup?]
    · simp [erasedTables, ClosureDescriptorTable.lookup?]
    · intro n k v hk hv
      cases n with
      | zero =>
        simp at hk hv
        subst k
        subst v
        exact ⟨rfl, by intro s different; cases different⟩
      | succ n => simp at hk

theorem erasedPackedMemRel : ∃ (memory : MemoryState) (am : AddrMap),
    Fir.Compiler.Primitives.MemRel true erasedTables sourceHeap memory am := by
  have small : Contract.heapBytes sourceHeap ≤ Contract.floorBytes := by decide
  obtain ⟨memory, am, rel, _, canonical, numbers⟩ :=
    HeapRel.pack (tables := erasedTables) sourceOwnership small erasedLayoutAvailable
  let start : MemoryState := { memory with released := [] }
  have relStart : HeapRel erasedTables sourceHeap start am := by
    simpa [start, sourceRuntime] using rel.withReleased []
  have canonicalStart : CanonicalFrom 0 sourceHeap start am := by
    simpa [start, sourceRuntime] using canonical.weaken.withReleased []
  have numbersStart : Numbers sourceHeap start am := by
    simpa [start, sourceRuntime] using numbers.withReleased []
  exact ⟨start, am, relStart, ⟨Blocks.none, canonicalStart, numbersStart⟩⟩

def storeFor (memory : MemoryState) : Wasm.Store Host := {
  globals := { globals := [] }
  mem := { pages := 0, bytes := fun _ => 0 }
  host :=
    { runtime := { heap := memory }
      closureDispatch := erasedTables.dispatch
      closureDescriptors := erasedTables.descriptors }
}

theorem erasedStrictJustified : ∃ (memory : MemoryState) (am : AddrMap)
    (parent child : Word32),
    Fir.Compiler.Primitives.MemRel true erasedTables sourceHeap memory am ∧
    am 1 = some parent ∧ am 0 = some child ∧
    Justified (.closureMatches `f 2 1) (storeFor memory) [objectArg parent] ∧
    sourceParent.rc = 2 ∧ sourceChild.rc = 1 := by
  obtain ⟨memory, am, memRel⟩ := erasedPackedMemRel
  have parentAt : sourceHeap[1]? = some sourceParent := by simp [sourceHeap]
  have childAt : sourceHeap[0]? = some sourceChild := by simp [sourceHeap]
  obtain ⟨parent, parentMap, parentHeap, _⟩ := memRel.1.live 1 sourceParent parentAt rfl
  obtain ⟨child, childMap, childHeap, _⟩ := memRel.1.live 0 sourceChild childAt rfl
  have parentValue : SpecValueRel am (.word32 parent) (.object (.heap 1)) :=
    .heap 1 parent parentMap parentHeap
  have liveParent : Spec.live sourceHeap 1 = .ok sourceParent := by
    simp [Spec.live, sourceHeap, sourceParent, need, ensure, Bind.bind, Except.bind, pure, Except.pure]
  have takeable : Takeable sourceHeap 1 sourceParent 2 #[.object (.heap 0)] := by
    refine ⟨by decide, ?_, ?_⟩
    · intro v member
      simp at member
      subst v
      decide
    · exact ⟨sourceAfter, sourceTransferred⟩
  have fine : Fine erasedTables sourceHeap am (storeFor memory) [objectArg parent]
      (.closureMatches `f 2 1) := by
    unfold storeFor
    change (storeFor memory).host.closureRemaining = 0 ∧
      (storeFor memory).host.closureDispatch = erasedTables.dispatch ∧
      (storeFor memory).host.closureDescriptors = erasedTables.descriptors ∧
      ∃ w l c f arity captures, [objectArg parent] = [objectArg w] ∧
        SpecValueRel am (.word32 w) (.object (.heap l)) ∧
        Spec.live sourceHeap l = .ok c ∧ c.object = .closure f arity captures ∧
        Takeable sourceHeap l c arity captures
    exact ⟨by simp [storeFor, erasedTables], by simp [storeFor, erasedTables],
      by simp [storeFor, erasedTables],
      parent, 1, sourceParent, `f, 2,
      #[.object (.heap 0)], rfl, parentValue, liveParent, rfl, takeable⟩
  refine ⟨memory, am, parent, child, memRel, parentMap, childMap, ?_, rfl, rfl⟩
  exact ⟨erasedTables, sourceHeap, am, memRel, fine⟩

end ClosureErasedDescriptor

#print axioms ClosureErasedDescriptor.sourceTransferred
#print axioms ClosureErasedDescriptor.erasedStrictJustified
