import FirBlueprint.Targets.NatFragmentAcceptance
import FirBlueprint.Targets.NatAddResidentLinked

/-! A targeted linker for the immediate Nat ABI. The helper has its own frame,
so generated scratch-local names never collide with user binders. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit
open private RewritePlan RewritePlan.mk rewriteInstructionsBatch rewriteInstructionBatch from Fir.Wasm.Emit.ResidentLinker
open private natAddCallSiteRewriteFor natAddCallSiteBody boxImmediatePayload from Fir.Wasm.Emit.ResidentBigNumeric
open private naturalFunction checkedWord u32 operationName from Fir.Wasm.Emit.ResidentLiteral

namespace FirBlueprint.Targets.NatFragment.Resident

def word (n : Nat) : UInt32 := UInt32.ofNat (n * 2 + 1)

/-- The literal instruction is the first instruction of FIR's actual helper. -/
theorem literalFunction_immediate (ordinal n : Nat) (fits : n ≤ maxImmediatePayload) :
    ResidentLiteral.literalFunction ordinal (.literal (.nat n) .tobject) =
      .ok { name := ResidentLiteral.naturalName ordinal
            params := #[], locals := #[], results := #[.tobject], body := [.i32Const .tobject (word n), .ret] } := by
  have bounded : n * 2 + 1 < UInt32.size := by
    change n * 2 + 1 < 4294967296
    change n ≤ 2147483647 at fits
    omega
  simp [ResidentLiteral.literalFunction, operationName, naturalFunction,
    ResidentLiteral.isNaturalLiteral, ResidentLiteral.isImmediateNatural, fits,
    checkedWord, bounded, u32, word, RuntimeOp.abiWellFormed, Bind.bind, Except.bind,
    pure, Except.pure]
  rfl

/-- Use the production typed Nat.add call-site rule as a defined helper. The
ordinary batch linker replaces only its two out-of-domain fallback calls by
traps. Both tag tests and the unsigned overflow check remain executable. -/
def addHelper : Fir.Wasm.Function :=
  let rule := ResidentBigNumeric.callSiteRewrites[0]!
  let plan := RewritePlan.mk (({} : Std.HashMap CallTarget (List Instruction)).insert
    (.declaration (ResidentBigNumeric.externalName ``Nat.add)) [.unreachable]) #[]
  let a : FVarId := ⟨`a⟩
  let b : FVarId := ⟨`b⟩
  let result : FVarId := ⟨`result⟩
  { name := ``Nat.add, params := #[(a, .tobject), (b, .tobject)], results := #[.tobject]
    locals := #[(result, .tobject)] ++ rule.locals
    body := [.localGet a, .localGet b] ++ rewriteInstructionsBatch plan rule.body ++
      [.localSet result, .localGet result, .ret] }

def physicalHelper : Wasm.Function :=
  let cold : Wasm.Program := [.localGet 3, .localGet 4, .unreachable, .localSet 6]
  natAddResidentEntry cold cold

def replaceLiteral : Instruction → Instruction
  | .call (.runtime (.literal (.nat n) .tobject)) => .i32Const .tobject (word n)
  | instruction => instruction

def rewriteUser (f : Fir.Wasm.Function) : Fir.Wasm.Function :=
  { f with body := f.body.map replaceLiteral }

/-- On NatFragment modules all imports are either natural literals or the
binary addition declaration. Keeping the latter's name resolves every caller
to the new definition. User exports retain their original names. -/
def link (m : Fir.Wasm.Module) : Fir.Wasm.Module :=
  { m with imports := #[], runtimeOperations := #[],
           functions := (m.functions.map rewriteUser).push addHelper }

def replaceCall (m : Fir.Wasm.Module) (addIndex : Nat) : Wasm.Instruction → Wasm.Instruction
  | .call i =>
    match (m.imports[i]?).map (fun (imp : Fir.Wasm.Import) => imp.key) with
    | some (.runtime (.literal (.nat n) .tobject)) => .const (word n)
    | some (.external name) => if name == ``Nat.add then .call addIndex else .call i
    | _ => .call i
  | i => i

private theorem firstRule :
    ResidentBigNumeric.callSiteRewrites[0]! =
      natAddCallSiteRewriteFor ``Nat.add (ResidentBigNumeric.externalName ``Nat.add) := rfl

/-- Expose the production traversal equations before reducing the fixed
helper. This keeps well-founded recursion proofs out of kernel conversion. -/
local macro "expandResidentAdd" : tactic => `(tactic|
  simp only [addHelper, firstRule, natAddCallSiteRewriteFor, natAddCallSiteBody,
    ResidentBigNumeric.immediateNaturalPayload, boxImmediatePayload, rewriteInstructionsBatch,
    rewriteInstructionBatch, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append])

open private natAddResidentEntryTerminates from FirBlueprint.Targets.NatAddResidentLinked

theorem helperTerminates {host : Type} {m : Wasm.Module} {idx : Nat}
    (closed : m.imports = []) (installed : m.funcs[idx]? = some physicalHelper)
    (env : Wasm.HostEnv host) (store : Wasm.Store host) (a b : Nat)
    (fits : a + b ≤ maxImmediatePayload) :
    Wasm.TerminatesWith env m idx store [.i32 (word b), .i32 (word a)]
      (fun final values => final = store ∧ values = [.i32 (word (a + b))]) := by
  apply natAddResidentEntryTerminates (left := a) (right := b) (sumFits := fits)
  · simp [closed]
  · simpa only [closed, List.length_nil, Nat.sub_zero, physicalHelper] using installed

open Fir.Wasm.collectRuntimeOpsFrom (collectInstruction)

local instance : ReflBEq CallTarget where
  rfl := by
    intro a
    cases a with
    | declaration name => exact beq_self_eq_true name
    | runtime op => exact beq_self_eq_true op
local instance : LawfulBEq CallTarget where
  eq_of_beq := by
    intro a b eq
    cases a <;> cases b
    · exact congrArg CallTarget.declaration (eq_of_beq eq)
    · contradiction
    · contradiction
    · exact congrArg CallTarget.runtime (eq_of_beq eq)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem helperAdapted (m : Fir.Wasm.Module) :
    FirTalos.function m addHelper = .ok physicalHelper := by
  have terminal : FirTalos.functionTerminal m addHelper = [] := by
    unfold FirTalos.functionTerminal
    have last : addHelper.body.getLast? = some .ret := by
      unfold addHelper
      rw [List.getLast?_append]
      rfl
    simp only [last, ite_self]
    split <;> rfl
  simp only [FirTalos.function, terminal]
  expandResidentAdd
  simp only [Std.HashMap.getD_insert_self, List.cons_append, List.nil_append]
  cbv

set_option maxHeartbeats 400000 in
theorem helperCollectsNone :
    (addHelper.body.foldl collectInstruction (#[], Std.HashSet.emptyWithCapacity 2)).1 = #[] := by
  expandResidentAdd
  simp only [Std.HashMap.getD_insert_self, List.cons_append, List.nil_append]
  cbv

set_option maxHeartbeats 400000 in
theorem helperValid (m : Fir.Wasm.Module) : validateFunction m addHelper = .ok () := by
  expandResidentAdd
  simp only [Std.HashMap.getD_insert_self, List.cons_append, List.nil_append]
  cbv

end FirBlueprint.Targets.NatFragment.Resident
