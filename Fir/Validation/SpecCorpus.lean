module

public import Fir.Validation.SpecLCNF
public import Fir.LeanIR.Spec.Ownership.Check
public import Lean.Elab.Command
meta import Fir.Validation.SpecLCNF
meta import Fir.LeanIR.Spec.Ownership.Check
meta import Lean.Elab.Command
import all Fir.Validation.Corpus.Source

/-!
# The validation corpus agrees with the specification machine

Building this module compiles every corpus case to Final Impure LCNF, runs it
with `Spec.step` and compares the result with the native value of the same Lean
term, evaluated in this process. `make validate` compares the same native terms
in a compiled executable.

The control exchanges the arms of each two-way `cases`. A comparison that could
not fail would accept those programs too.

The last lines count the programs that the two safety checks accept. The numbers
are in `docs/lcnf-semantics.md`; change both together.
-/

public section

namespace Fir.Validation.SpecCorpus

open Lean Elab Command Lean.Compiler

private partial def exchange : LCNF.Code .impure → LCNF.Code .impure
  | .let d k => .let d (exchange k)
  | .jp d k => .jp d (exchange k)
  | .inc x n c p k => .inc x n c p (exchange k)
  | .dec x n c p o k => .dec x n c p o (exchange k)
  | .cases cs =>
    let codes := cs.alts.map (·.getCode)
    .cases (cs.updateAlts (cs.alts.mapIdx fun i alt =>
      if codes.size == 2 then alt.updateCode (codes[1-i]?.getD alt.getCode) else alt))
  | k => k

private def exchangeArms (artifact : Lcnf.Artifact) : Lcnf.Artifact :=
  { artifact with program := ⟨artifact.program.decls.map fun d => match d.value with
    | .code k => { d with value := .code (exchange k) }
    | _ => d⟩ }

private def agrees (case : Corpus.Case) (result : BackendResult) : Bool :=
  match result.outcome with
  | .success { termination := .returned value, .. } => value == case.native ()
  | _ => false

run_cmd do
  -- The captured declarations must not reach the C code of this module.
  let saved ← getEnv
  let mut caught := 0
  let mut strict := 0
  let mut wide := 0
  let mut ordered := 0
  for case in Corpus.cases do
    let artifact ← liftCoreM <| Lcnf.compileEntry case.entry case.dependencies
    let case := { case with entry := artifact.entry }
    let env ← getEnv
    let (result, m) := SpecLcnf.execute env case artifact
    unless agrees case result do
      logError m!"{case.id}: {repr result.outcome}, native {repr (case.native ())}"
    unless Fir.LeanIR.Spec.checkModule SpecLcnf.arch m do
      logError m!"{case.id}: rejected by checkModule"
    if Fir.LeanIR.Spec.checkOwnership SpecLcnf.arch m case.entry matches .ok _ then
      strict := strict + 1
    if Fir.LeanIR.Spec.checkTier1Wide SpecLcnf.arch m case.entry matches .ok _ then
      wide := wide + 1
    else if !m.initOrder.isEmpty then ordered := ordered + 1
    -- Effects are compared with the reference interpreter, which `make validate`
    -- compares with the native effect log.
    if let (.success spec, .success reference) :=
        (result.outcome, (Lcnf.execute case artifact).outcome) then
      unless spec.effects == reference.effects do logError m!"{case.id}: effects differ"
    unless agrees case (SpecLcnf.execute env case (exchangeArms artifact)).1 do
      caught := caught + 1
  if caught < 80 then logError m!"control: only {caught} programs with exchanged arms differ"
  let counts := (Corpus.cases.size, strict, wide, ordered)
  unless counts == (730, 451, 647, 48) do
    logError m!"programs, accepted by checkOwnership, accepted by checkTier1Wide, \
      rejected with an initialization order: {counts}"
  setEnv saved

/-- Regression test for `FIR-BUG-capture-transient-closed-term-env-ext`:
`closedTermCacheExt` and `simpleGroundDeclExt` are transient `EnvExtension`s in
Lean 4.37.1. Capturing inside `withoutModifyingEnv` must snapshot both sets onto
`Lcnf.Artifact` so `SpecLcnf.moduleOfArtifact` still classifies extracted
`_closed_` and simple-ground constants as non-eager after the environment unwinds. -/
private def closedTermRegressionHelper (b : Bool) : String :=
  if b then "closed-term-alpha" else "closed-term-beta"

run_cmd do
  let saved ← getEnv
  -- 1. Locally defined helper: verify both closedTermNames and simpleGroundNames
  --    are snapshotted onto Artifact before `withoutModifyingEnv` unwinds.
  let localArt ← liftCoreM <| withoutModifyingEnv <|
    Lcnf.compileEntry ``closedTermRegressionHelper #[]
  unless !localArt.closedTermNames.isEmpty do
    logError "expected closedTermNames snapshot on captured Artifact"
  unless !localArt.simpleGroundNames.isEmpty do
    logError "expected simpleGroundNames snapshot on captured Artifact"
  -- 2. Imported declaration (`Int.toNat`): neither transient EnvExtension has
  --    entries for it in `saved`, so an unwound `withoutModifyingEnv` capture
  --    misclassifies `Int.toNat._closed_0` as eager without the snapshot.
  let impArt ← liftCoreM <| withoutModifyingEnv <|
    Lcnf.compileEntry ``Int.toNat #[]
  let unwoundEnv ← getEnv
  unless impArt.closedTermNames.contains `Int.toNat._closed_0 do
    logError s!"expected Int.toNat._closed_0 in closedTermNames, got {impArt.closedTermNames}"
  let mUnwound := SpecLcnf.moduleOf unwoundEnv impArt.program (fun _ => false)
  unless !mUnwound.initOrder.isEmpty do
    logError "control: expected unwound env without snapshot to misclassify Int.toNat._closed_0 as eager"
  let mFixed := SpecLcnf.moduleOfArtifact unwoundEnv impArt (fun _ => false)
  unless mFixed.initOrder.isEmpty do
    logError m!"expected empty initOrder from moduleOfArtifact, got {mFixed.initOrder}"
  unless Fir.LeanIR.Spec.checkModule SpecLcnf.arch mFixed do
    logError "expected checkModule = true on moduleOfArtifact"
  setEnv saved

end Fir.Validation.SpecCorpus
