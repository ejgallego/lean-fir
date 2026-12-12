import FirBlueprint.Targets.UnifiedPrefixGuard
import FirBlueprint.Targets.UnifiedCapacity

/-! Earliest failures in returning programs. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open LCNF.ImpureType (tobject uint64 uint32)
open private emptyDecl pushDecl getDecl param letValue from FirBlueprint.Targets.ArrayFragmentPreservation
open private letBind from FirBlueprint.Targets.UnifiedFragmentAcceptance
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.UnifiedFragment.Diagnostic

set_option maxRecDepth 8192 in
theorem capacityZero (fuel : Nat) :
    first? fuel (initialState Capacity.program Capacity.entry (Capacity.args 0) {}) =
      if 4 < fuel then some (4, .pushCapacity 0 0 0) else none := by
  apply first_at (fuel := 5)
  cbv

namespace Examples

inductive Scenario where
  | unbox
  | increment
  | get
  | push
  deriving Repr

open Scenario

def entry : Name := `guardExample

def body (test : Scenario) : LCNF.Code .impure :=
  letValue `boxed (.box uint64 ⟨`input⟩) <|
  match test with
  | .unbox => letBind `wrong uint32 (.unbox ⟨`boxed⟩) (.return ⟨`wrong⟩)
  | .increment => .inc ⟨`boxed⟩ (UInt32.size - 1) true false (.return ⟨`boxed⟩)
  | .get =>
    .inc ⟨`boxed⟩ (UInt32.size - 2) true false <|
    letValue `zero (.lit (.nat 0)) <|
    letValue `array (.fap ``Array.emptyWithCapacity #[.erased, .fvar ⟨`zero⟩]) <|
    letValue `read (.fap ``Array.get!Internal
      #[.erased, .fvar ⟨`boxed⟩, .fvar ⟨`array⟩, .fvar ⟨`zero⟩]) <|
    .return ⟨`read⟩
  | .push =>
    letValue `one (.lit (.nat 1)) <|
    letValue `array (.fap ``Array.emptyWithCapacity #[.erased, .fvar ⟨`one⟩]) <|
    .inc ⟨`array⟩ 1 true false <|
    letValue `pushed (.fap ``Array.push #[.erased, .fvar ⟨`array⟩, .fvar ⟨`boxed⟩]) <|
    .return ⟨`pushed⟩

def program (test : Scenario) : ImpureProgram :=
  let type := match test with | .unbox => uint32 | _ => tobject
  let decl : LCNF.Decl .impure :=
    { name := entry, type, inlineAttr? := none, levelParams := [], params := #[param `input uint64],
      value := .code (body test) }
  ⟨#[decl, emptyDecl, getDecl, pushDecl]⟩

theorem admitted (test : Scenario) : UnifiedProgram (program test) entry := by
  apply (checkUnifiedProgram_iff _ _).mp
  cases test <;> cbv

def args (x : UInt64) : Array Value := #[.scalar (.uint64 x)]

def index : Scenario → Nat
  | .unbox | .increment => 2
  | .get | .push => 7

def reason : Scenario → Failure
  | .unbox => .unbox ⟨`boxed⟩ uint32
  | .increment => .increment 0 1 (UInt32.size - 1)
  | .get => .getRetain 0 (UInt32.size - 1)
  | .push => .pushOwnership 1 false 2

set_option maxRecDepth 8192 in
theorem diagnostic (test : Scenario) (x : UInt64) (fuel : Nat) :
    first? fuel (initialState (program test) entry (args x) {}) =
      if index test < fuel then some (index test, reason test) else none := by
  apply first_at (fuel := index test + 1)
  cases test <;> cbv

private def boxCell (x : UInt64) (rc : Nat) : HeapCell :=
  { object := .boxed uint64 (.scalar (.uint64 x)), rc }

private def ptr (l : Nat) : Value := .object (.heap l)

def final (test : Scenario) (x : UInt64) : RuntimeState :=
  match test with
  | .unbox => { heap := [(0, boxCell x 1)], nextLocation := 1 }
  | .increment => { heap := [(0, boxCell x UInt32.size)], nextLocation := 1 }
  | .get =>
    let zero := Value.object (.tagged 0)
    { heap := [(1, { object := .array #[] 0 }), (0, boxCell x UInt32.size)]
      nextLocation := 2
      trace := #[⟨``Array.emptyWithCapacity, #[.erased, zero], ptr 1⟩,
        ⟨``Array.get!Internal, #[.erased, ptr 0, ptr 1, zero], ptr 0⟩] }
  | .push =>
    { heap := [(2, { object := .array #[ptr 0] 1 }), (1, { object := .array #[] 1 }),
        (0, boxCell x 1)]
      nextLocation := 3
      trace := #[⟨``Array.emptyWithCapacity, #[.erased, .object (.tagged 1)], ptr 1⟩,
        ⟨``Array.push, #[.erased, ptr 1, ptr 0], ptr 2⟩] }

def answer (test : Scenario) (x : UInt64) : Value :=
  match test with
  | .unbox => .scalar (.uint64 x)
  | .increment | .get => ptr 0
  | .push => ptr 2

def fuelNeeded : Scenario → Nat
  | .unbox | .increment => 5
  | .get | .push => 12

set_option maxRecDepth 8192 in
theorem returns (test : Scenario) (x : UInt64) :
    runProgram (fuelNeeded test) validationExternals (program test) entry (args x) {} =
      .done (ReturnedObservation (final test x) (answer test x)) := by
  cases test <;> cbv

theorem accepts_iff (test : Scenario) (x : UInt64) (fuel : Nat) :
    (∃ budget, SafeInvocation fuel budget (program test) entry (args x) {}) ↔
      fuel ≤ index test := by
  rw [prefix_reserve_iff fuel (admitted test) (returns test x) (value := answer test x) rfl,
    diagnostic]
  split <;> simp <;> omega

theorem rcBound {heap w s l c} (related : LiveHeapRel heap w s)
    (found : findCell? s.heap l = some c) (live : c.live = true) : c.rc < UInt32.size := by
  obtain ⟨_, _, cell⟩ := related.semanticToConcrete _ _ found
  have bounded (header : Header) (eq : header.refCount.toNat = c.rc) : c.rc < UInt32.size :=
    eq ▸ UInt32.toNat_lt_size header.refCount
  cases cell.live_of_eq_true live with
  | constructor _ _ _ _ _ eq | boxed _ _ _ eq | natural _ _ _ eq
  | integer _ _ _ eq | string _ _ _ eq | array _ _ _ eq => exact bounded _ eq
  | closure rel => cases rel with | closure _ _ _ _ _ _ _ eq => exact bounded _ eq

def resultKind : Scenario → AbiKind
  | .unbox => .uint32
  | _ => .tobject

theorem entryKind (test : Scenario) :
    ∃ decl, (program test).findDecl? entry = some decl ∧
      effectiveDeclarationResultKind? decl = some (resultKind test) := by
  cases test <;> refine ⟨_, rfl, ?_⟩ <;> cbv

/-- A wrong scalar lane or an overflowing live count precludes any
related final store. A shared push instead uses the source copy path. -/
theorem impossible (test : Scenario) (x : UInt64) (bad : test ≠ .push)
    {s : RuntimeState} {v : Value}
    (same : ReturnedObservation (final test x) (answer test x) = ReturnedObservation s v)
    (store : Wasm.Store Host) (results : List Wasm.Value) :
    ¬ RefinedReturnPost s v (resultKind test) [] store results := by
  have heap : (final test x).heap = s.heap := congrArg Observation.heap same
  have val : answer test x = v := Outcome.returned.inj (congrArg Observation.outcome same)
  subst v
  rintro ⟨_, _, related, _, repr, _⟩
  cases test with
  | unbox =>
    change PhysicalValueRel _ .uint32 _ (.scalar (.uint64 x)) at repr
    cases repr <;> rename_i value <;> cases value
  | increment | get =>
    exact Nat.lt_irrefl UInt32.size
      (rcBound (l := 0) (c := boxCell x UInt32.size) related.heap (by rw [← heap]; rfl) rfl)
  | push => contradiction

/-- Compilation, a represented input, available address space and a
source return do not by themselves imply even existence of a target
run satisfying the return postcondition for that observation. -/
theorem boundary (test : Scenario) (bad : test ≠ .push) :
    ∃ symbolic target hosts,
      lowerSupported (program test) = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts ∧
      ∀ x : UInt64, ∃ initial w,
        ExecutionState unifiedProvider {} initial w 1024 ∧
        ConstructorArgumentsRelated w [.uint64] [physicalOfLane (.word64 x)] (args x).toList ∧
        runProgram (fuelNeeded test) validationExternals (program test) entry (args x) {} =
          .done (ReturnedObservation (final test x) (answer test x)) ∧
        ¬ ConcreteExportTerminatesWith hosts.env target.wasmModule entry.toString initial
          [physicalOfLane (.word64 x)] (fun store results =>
            ∃ s v, ReturnedObservation (final test x) (answer test x) = ReturnedObservation s v ∧
              RefinedReturnPost s v (resultKind test) [] store results) := by
  obtain ⟨_, _, _, _, sym, target, hosts, lower, valid, adapt, resolve⟩ :=
    unifiedCompilerAcceptance_sourceOnly (admitted test)
  refine ⟨sym, target, hosts, lower, valid, adapt, resolve, ?_⟩
  intro x
  have state : ExecutionState unifiedProvider {} Capacity.initial (initialWitness #[] #[]) 1024 :=
    ⟨ConcreteRuntimeRel.moduleInitial #[] #[] [], by simp [FirBlueprint.Targets.CoreFragment.AllObjectFields],
      rfl, rfl, ⟨rfl, rfl⟩, by constructor <;> decide +kernel⟩
  refine ⟨_, _, state, .cons (.word64 .uint64) .nil, returns test x, ?_⟩
  rintro ⟨_, _, limit, run⟩
  obtain ⟨_, _, _, s, v, same, post⟩ := run limit (Nat.le_refl _)
  exact impossible test x bad same _ _ post

end Examples

end FirBlueprint.Targets.UnifiedFragment.Diagnostic
