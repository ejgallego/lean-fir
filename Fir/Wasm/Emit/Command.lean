module

public import Fir.Validation.WasmSource
public import Lean.Elab.Command
public meta import Fir.Validation.WasmSource
public meta import Lean.Elab.Command

@[expose] public section

namespace Fir.Wasm.Emit.Source

open Lean Elab Command

syntax (name := firWasmEmit) "#fir_wasm_emit " ident " to " str : command
syntax (name := firWasmEmitModule) "#fir_wasm_emit_module " ident " to " str : command
syntax (name := firWasmEmitCase) "#fir_wasm_emit_case " str " to " str : command
declare_syntax_cat firWasmArg
syntax "erased" : firWasmArg
syntax "tagged" "(" num ")" : firWasmArg
syntax "nat" "(" num ")" : firWasmArg
syntax "uint8" "(" num ")" : firWasmArg
syntax "uint16" "(" num ")" : firWasmArg
syntax "uint32" "(" num ")" : firWasmArg
syntax "uint64" "(" num ")" : firWasmArg
syntax "float32Bits" "(" num ")" : firWasmArg
syntax "float64Bits" "(" num ")" : firWasmArg
syntax "usize" "(" num ")" : firWasmArg
syntax "string" "(" str ")" : firWasmArg
syntax "natList" "(" "[" num,* "]" ")" : firWasmArg
syntax (name := firWasmEmitWith)
  "#fir_wasm_emit " ident " with " "[" firWasmArg,* "]" " to " str : command

private def naturalLiteral (literal : TSyntax `num) : CommandElabM Nat := do
  let some value := literal.raw.isNatLit? |
    throwErrorAt literal "expected a natural-number literal"
  return value

private def checkedNat (kind : String) (literal : TSyntax `num) (max : Nat) :
    CommandElabM Nat := do
  let value ← naturalLiteral literal
  unless value ≤ max do
    throwErrorAt literal "{kind} argument exceeds {max}"
  return value

private def elabArgument (runtime : Fir.LeanIR.Impure.RuntimeState) :
    TSyntax `firWasmArg →
      CommandElabM (Fir.LeanIR.Impure.RuntimeState × Fir.LeanIR.Impure.Value)
  | `(firWasmArg| erased) => pure (runtime, .erased)
  | `(firWasmArg| tagged($value:num)) => do
      pure (runtime, .object (.tagged (UInt64.ofNat
        (← checkedNat "tagged" value Fir.LeanIR.Impure.maxTaggedPayload))))
  | `(firWasmArg| nat($value:num)) => do
      return Fir.LeanIR.Impure.literal runtime (.nat (← naturalLiteral value))
  | `(firWasmArg| uint8($value:num)) => do
      pure (runtime, .scalar (.uint8 (UInt8.ofNat (← checkedNat "uint8" value 255))))
  | `(firWasmArg| uint16($value:num)) => do
      pure (runtime, .scalar (.uint16 (UInt16.ofNat (← checkedNat "uint16" value 65535))))
  | `(firWasmArg| uint32($value:num)) => do
      pure (runtime, .scalar (.uint32 (UInt32.ofNat
        (← checkedNat "uint32" value 4294967295))))
  | `(firWasmArg| uint64($value:num)) => do
      pure (runtime, .scalar (.uint64 (UInt64.ofNat
        (← checkedNat "uint64" value 18446744073709551615))))
  | `(firWasmArg| float32Bits($value:num)) => do
      pure (runtime, .scalar (.float32Bits (UInt32.ofNat
        (← checkedNat "float32Bits" value 4294967295))))
  | `(firWasmArg| float64Bits($value:num)) => do
      pure (runtime, .scalar (.float64Bits (UInt64.ofNat
        (← checkedNat "float64Bits" value 18446744073709551615))))
  | `(firWasmArg| usize($value:num)) => do
      pure (runtime, .usize (UInt64.ofNat
        (← checkedNat "usize" value 18446744073709551615)))
  | `(firWasmArg| string($value:str)) => do
      let some value := value.raw.isStrLit? |
        throwErrorAt value "expected a string literal"
      let (runtime, reference) := Fir.LeanIR.Impure.alloc runtime (.string value)
      pure (runtime, .object reference)
  | `(firWasmArg| natList([$[$values],*])) => do
      values.foldrM (init := (runtime, .object (.tagged 0)))
        fun literal (runtime, tail) => do
          let (runtime, head) := Fir.LeanIR.Impure.literal runtime
            (.nat (← naturalLiteral literal))
          match Fir.LeanIR.Impure.allocCtor runtime {
              name := ``List.cons, cidx := 1, size := 2, «usize» := 0, ssize := 0 }
              #[head, tail] with
          | .ok result => pure result
          | .error fault =>
              throwErrorAt literal "failed to allocate Nat list argument: {repr fault}"
  | stx => throwErrorAt stx "unsupported Wasm semantic argument"

private def writeCompiledArtifact (stx errorAt output : Syntax) (label : String)
    (result : CoreM (Except CompileError Artifact)) : CommandElabM Unit := do
  let some outputPath := output.isStrLit? |
    throwErrorAt output "expected an output path"
  let result ← liftCoreM result
  let artifact ← match result with
    | .ok artifact => pure artifact
    | .error error => throwErrorAt errorAt "failed to emit {label}: {repr error}"
  artifact.write outputPath
  logInfoAt stx s!"wrote {artifact.bytes.size} bytes to {outputPath}"

private def writeArtifact (stx entry output : Syntax)
    (runtime : Fir.LeanIR.Impure.RuntimeState)
    (args : Array Fir.LeanIR.Impure.Value) : CommandElabM Unit := do
  let entryName ← resolveGlobalConstNoOverload entry
  writeCompiledArtifact stx entry output entryName.toString <|
    if runtime.heap.isEmpty then compile entryName args
    else compileWithRuntime entryName runtime args

private def writeModuleArtifact (stx entry output : Syntax) : CommandElabM Unit := do
  let some outputPath := output.isStrLit? |
    throwErrorAt output "expected an output path"
  let entryName ← resolveGlobalConstNoOverload entry
  let result ← liftCoreM <| compileModule entryName
  let artifact ← match result with
    | .ok artifact => pure artifact
    | .error error => throwErrorAt entry "failed to emit {entryName}: {repr error}"
  match ← artifact.write outputPath with
  | .ok () => logInfoAt stx s!"wrote {artifact.bytes.size} bytes to {outputPath}"
  | .error error => throwErrorAt output "failed to describe {entryName}: {repr error}"

@[command_elab firWasmEmit]
def elabFirWasmEmit : CommandElab
  | stx@`(#fir_wasm_emit $entry:ident to $output:str) => do
      writeArtifact stx entry output {} #[]
  | _ => throwUnsupportedSyntax

@[command_elab firWasmEmitModule]
def elabFirWasmEmitModule : CommandElab
  | stx@`(#fir_wasm_emit_module $entry:ident to $output:str) => do
      writeModuleArtifact stx entry output
  | _ => throwUnsupportedSyntax

@[command_elab firWasmEmitWith]
def elabFirWasmEmitWith : CommandElab
  | stx@`(#fir_wasm_emit $entry:ident with [$[$args],*] to $output:str) => do
      let (runtime, args) ← args.foldlM (init := ({}, #[]))
        fun (runtime, values) argument => do
          let (runtime, value) ← elabArgument runtime argument
          return (runtime, values.push value)
      writeArtifact stx entry output runtime args
  | _ => throwUnsupportedSyntax

@[command_elab firWasmEmitCase]
def elabFirWasmEmitCase : CommandElab
  | stx@`(#fir_wasm_emit_case $caseId:str to $output:str) => do
      let some caseIdValue := caseId.raw.isStrLit? |
        throwErrorAt caseId "expected a validation case ID"
      let some validationCase := Fir.Validation.Corpus.findCase? caseIdValue |
        throwErrorAt caseId "unknown validation case: {caseIdValue}"
      writeCompiledArtifact stx caseId output s!"validation case {caseIdValue}" <|
        compileValidationInvocation validationCase.id validationCase.entry
          validationCase.argSchemas validationCase.args validationCase.resultSchema
          validationCase.dependencies validationCase.argumentAliases
          validationCase.nestedArgumentAliases
  | _ => throwUnsupportedSyntax

end Fir.Wasm.Emit.Source
