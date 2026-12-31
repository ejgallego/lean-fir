module

public import Fir.LeanIR.Interpreter
public import Fir.LeanIR.Pipeline

@[expose] public section

namespace Fir.LeanIR

open Lean
open Lean.Compiler

/-- A phase-specific semantic interface used by pass theorems. -/
structure PhaseSemantics (phase : LCNF.Phase) where
  Value : Type
  Observation : Type
  Evaluates : Program phase → Name → Array Value → Observation → Prop

def SamePhaseCorrect (semantics : PhaseSemantics phase) (before after : Program phase)
    (originalEntries : Array Name) : Prop :=
  ∀ entry, entry ∈ originalEntries → ∀ args observation,
    semantics.Evaluates before entry args observation ↔
      semantics.Evaluates after entry args observation

/-- Same-phase correctness restricted to entry arguments satisfying an
explicit phase invariant. -/
def SamePhaseCorrectOn (semantics : PhaseSemantics phase)
    (before after : Program phase) (entries : Array Name)
    (admissible : Name → Array semantics.Value → Prop) : Prop :=
  ∀ entry, entry ∈ entries → ∀ args, admissible entry args → ∀ observation,
    semantics.Evaluates before entry args observation ↔
      semantics.Evaluates after entry args observation

structure PhaseSimulation (source target : LCNF.Phase)
    (sourceSemantics : PhaseSemantics source) (targetSemantics : PhaseSemantics target) where
  valueRel : sourceSemantics.Value → targetSemantics.Value → Prop
  observationRel : sourceSemantics.Observation → targetSemantics.Observation → Prop

inductive ListRel (relation : α → β → Prop) : List α → List β → Prop where
  | nil : ListRel relation [] []
  | cons {left : α} {right : β} {leftTail : List α} {rightTail : List β}
      (head : relation left right) (tail : ListRel relation leftTail rightTail) :
      ListRel relation (left :: leftTail) (right :: rightTail)

def LoweringCorrect (sourceSemantics : PhaseSemantics source)
    (targetSemantics : PhaseSemantics target)
    (simulation : PhaseSimulation source target sourceSemantics targetSemantics)
    (before : Program source) (after : Program target) (originalEntries : Array Name) : Prop :=
  ∀ entry, entry ∈ originalEntries → ∀ sourceArgs targetArgs,
    ListRel simulation.valueRel sourceArgs.toList targetArgs.toList →
    ∀ sourceObservation,
      sourceSemantics.Evaluates before entry sourceArgs sourceObservation →
      ∃ targetObservation,
        targetSemantics.Evaluates after entry targetArgs targetObservation ∧
        simulation.observationRel sourceObservation targetObservation

namespace Impure

/-- Big-step behavior derived from the canonical small-step relation. -/
def Evaluates (externals : ExternalSpec) (program : ImpureProgram) (entry : Name)
    (args : Array Value) (observation : Observation) : Prop :=
  ∃ count final,
    Steps externals count (initialState program entry args) final ∧
    coreStep final = .done observation

def semantics (externals : ExternalSpec) : PhaseSemantics .impure :=
  { Value := Value
    Observation := Observation
    Evaluates := Evaluates externals }

structure AddressRenaming where
  forward : Location → Option Location
  reverse : Location → Option Location
  leftInverse : ∀ {left right}, forward left = some right → reverse right = some left
  rightInverse : ∀ {left right}, reverse right = some left → forward left = some right

inductive ValueRel (rho : AddressRenaming) : Value → Value → Prop where
  | tagged (payload : UInt64) :
      ValueRel rho (.object (.tagged payload)) (.object (.tagged payload))
  | heap {left right : Location} (mapped : rho.forward left = some right) :
      ValueRel rho (.object (.heap left)) (.object (.heap right))
  | usize (value : UInt64) : ValueRel rho (.usize value) (.usize value)
  | scalar (value : ScalarValue) : ValueRel rho (.scalar value) (.scalar value)
  | erased : ValueRel rho .erased .erased
  | reuseNone : ValueRel rho (.reuseToken none) (.reuseToken none)
  | reuseSome {left right : Location} (mapped : rho.forward left = some right) :
      ValueRel rho (.reuseToken (some left)) (.reuseToken (some right))

def ArrayRel (relation : α → β → Prop) (left : Array α) (right : Array β) : Prop :=
  ListRel relation left.toList right.toList

inductive HeapObjectRel (rho : AddressRenaming) : HeapObject → HeapObject → Prop where
  | ctor {left right : ConstructorObject}
      (tag : left.tag = right.tag)
      (objects : ArrayRel (ValueRel rho) left.objectFields right.objectFields)
      (usizes : left.usizeFields = right.usizeFields)
      (scalars : left.scalarFields = right.scalarFields) :
      HeapObjectRel rho (.ctor left) (.ctor right)
  | closure {leftFixed rightFixed : Array Value} {function : Name} {arity : Nat}
      (fixed : ArrayRel (ValueRel rho) leftFixed rightFixed) :
      HeapObjectRel rho (.closure function arity leftFixed)
        (.closure function arity rightFixed)
  | boxed {type : Expr} {left right : Value}
      (value : ValueRel rho left right) :
      HeapObjectRel rho (.boxed type left) (.boxed type right)
  | string (value : String) : HeapObjectRel rho (.string value) (.string value)
  | natural (value : Nat) : HeapObjectRel rho (.natural value) (.natural value)
  | integer (value : Int) : HeapObjectRel rho (.integer value) (.integer value)
  | byteArray (value : Array UInt8) :
      HeapObjectRel rho (.byteArray value) (.byteArray value)
  | array {left right : Array Value} {capacity : Nat}
      (elements : ArrayRel (ValueRel rho) left right) :
      HeapObjectRel rho (.array left capacity) (.array right capacity)
  | opaque (typeName : Name) : HeapObjectRel rho (.opaque typeName) (.opaque typeName)

def HeapCellRel (rho : AddressRenaming) (left right : HeapCell) : Prop :=
  left.rc = right.rc ∧
  left.persistent = right.persistent ∧
  left.live = right.live ∧
  HeapObjectRel rho left.object right.object

inductive Reachable (heap : Heap) (roots : List Value) : Location → Prop where
  | root {location : Location}
      (member : Value.object (.heap location) ∈ roots) : Reachable heap roots location
  | child {parent child : Location} {cell : HeapCell} {value : Value}
      (parentReachable : Reachable heap roots parent)
      (cellFound : findCell? heap parent = some cell)
      (member : value ∈ cell.object.ownedValues.toList)
      (reference : value = .object (.heap child)) : Reachable heap roots child

def HeapRel (rho : AddressRenaming) (left right : Heap)
    (leftRoots rightRoots : List Value) : Prop :=
  (∀ location, Reachable left leftRoots location →
    ∃ mapped leftCell rightCell,
      rho.forward location = some mapped ∧
      findCell? left location = some leftCell ∧
      findCell? right mapped = some rightCell ∧
      HeapCellRel rho leftCell rightCell) ∧
  (∀ location, Reachable right rightRoots location →
    ∃ mapped rightCell leftCell,
      rho.reverse location = some mapped ∧
      findCell? right location = some rightCell ∧
      findCell? left mapped = some leftCell ∧
      HeapCellRel rho leftCell rightCell)

def EventRel (rho : AddressRenaming) (left right : ExternalEvent) : Prop :=
  left.name = right.name ∧
  ArrayRel (ValueRel rho) left.args right.args ∧
  ValueRel rho left.result right.result

/-- Runtime faults are observationally identical either literally or, for
the two address-bearing diagnostics, through the active heap renaming.
Keeping an explicit `same` constructor preserves exact fault observations
even when the reported location is not otherwise reachable. -/
inductive RuntimeFaultRel (rho : AddressRenaming) :
    RuntimeFault → RuntimeFault → Prop where
  | same (fault : RuntimeFault) : RuntimeFaultRel rho fault fault
  | deadObject {left right : Location}
      (mapped : rho.forward left = some right) :
      RuntimeFaultRel rho (.deadObject left) (.deadObject right)
  | referenceCountUnderflow {left right : Location}
      (mapped : rho.forward left = some right) :
      RuntimeFaultRel rho
        (.referenceCountUnderflow left) (.referenceCountUnderflow right)

def OutcomeRel (rho : AddressRenaming) : Outcome → Outcome → Prop
  | .returned left, .returned right => ValueRel rho left right
  | .fault left, .fault right => RuntimeFaultRel rho left right
  | _, _ => False

def Observation.roots (observation : Observation) : List Value :=
  let outcomeRoots :=
    match observation.outcome with
    | .returned value => [value]
    | .fault _ => []
  outcomeRoots ++ observation.trace.toList.flatMap fun event =>
    event.result :: event.args.toList

/-- Observable equality ignores addresses and heap cells unreachable from observable roots. -/
def ObservationRel (left right : Observation) : Prop :=
  ∃ rho : AddressRenaming,
    OutcomeRel rho left.outcome right.outcome ∧
    left.world = right.world ∧
    ArrayRel (EventRel rho) left.trace right.trace ∧
    HeapRel rho left.heap right.heap left.roots right.roots

theorem samePhaseCorrect_refl (externals : ExternalSpec) (program : ImpureProgram)
    (entries : Array Name) :
    SamePhaseCorrect (semantics externals) program program entries := by
  intro entry _ args observation
  rfl

theorem HeapOwnershipFrame.reachable
    (frame : HeapOwnershipFrame before after)
    (reachable : Reachable before roots location) :
    Reachable after roots location := by
  induction reachable with
  | root member => exact .root member
  | child parentReachable cellFound member reference ih =>
      rename_i parent child cell value
      have objectRead := frame parent
      rw [cellFound] at objectRead
      cases afterFound : findCell? after parent with
      | none => simp [afterFound] at objectRead
      | some afterCell =>
          simp only [afterFound, Option.map_some, Option.some.injEq] at objectRead
          exact .child ih afterFound
            (by simpa [← objectRead] using member) reference

/-- Termination from an arbitrary machine state, rather than a program entry. -/
def EvaluatesState (externals : ExternalSpec) (initial : MachineState)
    (observation : Observation) : Prop :=
  ∃ count final,
    Steps externals count initial final ∧
    coreStep final = .done observation

/-- Reachability hides the exact number of small steps. -/
def Reaches (externals : ExternalSpec) (before after : MachineState) : Prop :=
  ∃ count, Steps externals count before after

@[refl] theorem reaches_refl (state : MachineState) :
    Reaches externals state state :=
  ⟨0, .refl state⟩

theorem reaches_of_step (step : Step externals before after) :
    Reaches externals before after :=
  ⟨1, .step step (.refl after)⟩

theorem Reaches.trans
    (first : Reaches externals before middle)
    (second : Reaches externals middle after) :
    Reaches externals before after := by
  rcases first with ⟨count, first⟩
  induction first with
  | refl state => exact second
  | step head tail ih =>
      rcases ih second with ⟨tailCount, combined⟩
      exact ⟨tailCount + 1, .step head combined⟩

/-- One-sided finite-stuttering simulation. -/
structure StutteringSimulation (externals : ExternalSpec)
    (relation : MachineState → MachineState → Prop) : Prop where
  terminal : ∀ {left right observation}, relation left right →
    coreStep left = .done observation →
      EvaluatesState externals right observation
  advance : ∀ {leftBefore leftAfter right}, relation leftBefore right →
    Step externals leftBefore leftAfter →
      ∃ rightAfter, Reaches externals right rightAfter ∧
        relation leftAfter rightAfter

/-- Equality is the degenerate one-step instance of finite stuttering. -/
theorem equalitySimulation (externals : ExternalSpec) :
    StutteringSimulation externals (fun left right => left = right) where
  terminal := by
    intro left right observation related done
    subst right
    exact ⟨0, left, .refl left, done⟩
  advance := by
    intro leftBefore leftAfter right related step
    subst right
    exact ⟨_, reaches_of_step step, rfl⟩

end Impure

end Fir.LeanIR
