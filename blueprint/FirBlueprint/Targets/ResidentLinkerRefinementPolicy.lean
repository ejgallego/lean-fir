import FirBlueprint.Targets.ResidentLinkerRefinementSymbolic
import FirBlueprint.Targets.ResidentLinkerRefinementExecution
import FirBlueprint.Targets.NatAddResidentLinkedUnconditional

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit
open FirBlueprint.Contracts.NatFragment
open private emptyRefine from FirBlueprint.Targets.NatAddResidentLinkedUnconditional
open private validatePolicy availableCallSiteRewrites applySteps checkPostconditions
  from Fir.Wasm.Emit.ResidentLinker

namespace FirBlueprint.Targets.NatFragment.Resident

/-- After substituting the resident definitions, use the production linker's
validation and import-closure checks. The immediate path needs no memory. -/
def natFragmentResidentPolicy : ResidentLinker.Policy where
  steps := #[]
  validateEachStep := true
  requireResidentMemory := false

private def supportedInstruction : Instruction → Bool
  | .localGet _ | .localSet _ | .ret => true
  | .call (.declaration name) => name == ``Nat.add
  | .call (.runtime op@(.literal (.nat _) .tobject)) => ResidentLiteral.isImmediateNatural op
  | _ => false

/-- Executable checked entry point. Check literal bounds before encoding,
then submit the specialized symbolic output to the production resident linker. -/
def linkImmediate (source : Fir.Wasm.Module) : Except Fir.Wasm.Emit.Source.CompileError Fir.Wasm.Module := do
  let [f] := source.functions.toList | throw (.manifest "expected one Nat fragment function")
  unless f.body.all supportedInstruction do
    throw (.manifest "unsupported instruction or literal outside the immediate range")
  match validateModule source with
  | .error e => throw (.manifest s!"invalid Nat fragment module: {repr e}")
  | .ok () => ResidentLinker.linkModule natFragmentResidentPolicy (link source)

private theorem finalized (m : Fir.Wasm.Module) (valid : validateModule m = .ok ())
    (noImports : m.imports = #[]) (noOps : m.runtimeOperations = #[]) :
    ResidentLinker.linkModule natFragmentResidentPolicy m = .ok m := by
  have policy : validatePolicy natFragmentResidentPolicy = .ok () := by cbv
  have rules : availableCallSiteRewrites natFragmentResidentPolicy.steps m = #[] := rfl
  have registry : ResidentCallSite.validateRewrites #[] m = .ok () := rfl
  have refined : m.functions.map (ResidentCallSite.refineFunctionLocals #[]) = m.functions := by
    simp [show ResidentCallSite.refineFunctionLocals #[] = id from funext emptyRefine]
  have checks : checkPostconditions natFragmentResidentPolicy m = .ok () := by
    simp [checkPostconditions, natFragmentResidentPolicy, valid, noImports, noOps, pure, Except.pure]
  cases m
  simp only [ResidentLinker.linkModule, policy, valid, rules, registry, refined, Except.mapError,
    show natFragmentResidentPolicy.steps.contains .releases = false by cbv,
    show natFragmentResidentPolicy.validateEachStep = true from rfl,
    show natFragmentResidentPolicy.steps.toList = [] from rfl,
    show natFragmentResidentPolicy.publicExports = none from rfl, checks, applySteps,
    Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]

private theorem supportedBody {borrowed produced code} (h : SourceCode borrowed produced code)
    {values : Name → Nat} {n : Nat} (evaluated : evalImmediate values code = some n) :
    (symbolicBody code).all supportedInstruction = true := by
  induction h generalizing values with
  | ret => rfl
  | @literal produced decl tail k value fresh next ih =>
    have ok : (if k ≤ maxImmediatePayload then
      evalImmediate (bindNatural values decl.fvarId k) tail else none) = some n := by
      simpa [evalImmediate, value] using evaluated
    split at ok
    next small => simp [symbolicBody, value, supportedInstruction, ResidentLiteral.isImmediateNatural, small, ih ok]
    next => cases ok
  | @add produced decl tail a b value left right fresh next ih =>
    have ok : (if values a.name + values b.name ≤ maxImmediatePayload then
      evalImmediate (bindNatural values decl.fvarId (values a.name + values b.name)) tail
      else none) = some n := by simpa [evalImmediate, value] using evaluated
    split at ok
    next => simp [symbolicBody, value, supportedInstruction, ih ok]
    next => cases ok

theorem linkImmediate_eq {program : Fir.LeanIR.ImpureProgram} {entryName : Name}
    (p : EntryProfile program entryName) (k : AbiKind) (compatible : AbiKind.tobject.leanCompatible k = true)
    {a b result : Nat} (evaluated : evalNamed program entryName a b = some result) :
    linkImmediate (p.symbolic k) = .ok (linked p k) := by
  have ev : evalImmediate (inputNaturals p.left.fvarId p.right.fvarId a b) p.code = some result := by
    simpa [evalNamed, p.findEntry, p.entryParams, p.entryCode] using evaluated
  have body : (p.symbolicFunction k).body.all supportedInstruction = true := supportedBody p.sourceCode ev
  simp only [linkImmediate, show (p.symbolic k).functions.toList = [p.symbolicFunction k] from rfl,
    body, ↓reduceIte, p.validated k compatible]
  exact finalized _ (validated p k compatible) rfl rfl

end FirBlueprint.Targets.NatFragment.Resident
