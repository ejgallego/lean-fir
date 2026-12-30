import Fir.Validation.SpecLCNF
import Lean.Elab.Command

/-!
# The validation corpus agrees with the specification machine

Building this module compiles every corpus case to Final Impure LCNF, runs it
with `Spec.step` and compares the result with the native value of the same Lean
term, evaluated in this process. `make validate` compares the same native terms
in a compiled executable.

The control exchanges the arms of each two-way `cases`. A comparison that could
not fail would accept those programs too.
-/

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
  for case in Corpus.cases do
    let artifact ← liftCoreM <| Lcnf.compileEntry case.entry case.dependencies
    let case := { case with entry := artifact.entry }
    let env ← getEnv
    let (result, m) := SpecLcnf.execute env case artifact
    unless agrees case result do
      logError m!"{case.id}: {repr result.outcome}, native {repr (case.native ())}"
    unless Fir.LeanIR.Spec.checkModule SpecLcnf.arch m do
      logError m!"{case.id}: rejected by checkModule"
    -- Effects are compared with the reference interpreter, which `make validate`
    -- compares with the native effect log.
    if let (.success spec, .success reference) :=
        (result.outcome, (Lcnf.execute case artifact).outcome) then
      unless spec.effects == reference.effects do logError m!"{case.id}: effects differ"
    unless agrees case (SpecLcnf.execute env case (exchangeArms artifact)).1 do
      caught := caught + 1
  if caught < 80 then logError m!"control: only {caught} programs with exchanged arms differ"
  setEnv saved

end Fir.Validation.SpecCorpus
