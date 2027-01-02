module

public import Fir.Wasm.LowerErasureTests
public import Fir.Validation.Corpus
meta import Fir.Wasm.LowerErasureTests
meta import Fir.Validation.Corpus

@[expose] public section

open Lean Lean.Compiler Elab Command
open Fir.Wasm Fir.Wasm.LowerErasureTests

namespace Fir.Wasm.LowerCacheTests

theorem capturedAddCacheEmpty : cachedDeclarationNames addProgram = #[] := by
  have decls : addProgram.decls = #[addEntry, addExternal] := rfl
  have external : addExternal.value =
      .extern { entries := [.standard `all "lean_nat_add"] } := rfl
  have addEntryParams : addEntry.params.isEmpty = false := rfl
  have skip := collectCachedCallsCode_nonemptyFap #[] addCall (.return addCall.fvarId)
    ``Nat.add _ captureCall (by rfl)
  simp [cachedDeclarationNames, isCachedConstantDecl, decls, captureBody, addEntryParams, external, skip,
    collectCachedCallsCode_return]

run_cmd do
  let captured ← liftCoreM <| withoutModifyingEnv <|
    Fir.Compiler.Lcnf.compileEntry ``Fir.Validation.Corpus.Source.idUInt64
  let _ ← liftCoreM <| Fir.Compiler.Lcnf.Reify.defineArtifact
    `Fir.Wasm.LowerCacheTests.u64Program captured
  liftTermElabM <| Fir.Compiler.Lcnf.Reify.defineDeclEquations
    `Fir.Wasm.LowerCacheTests.u64Program ``Fir.Validation.Corpus.Source.idUInt64
    `Fir.Wasm.LowerCacheTests.u64Entry

theorem capturedUInt64CacheEmpty : cachedDeclarationNames u64Program = #[] := by
  have decls : u64Program.decls = #[u64Entry] := rfl
  have body : u64Entry.value = .code (.return u64Entry.params[0]!.fvarId) := rfl
  have u64Params : u64Entry.params.isEmpty = false := rfl
  simp [cachedDeclarationNames, isCachedConstantDecl, decls, body, u64Params, collectCachedCallsCode_return]

private def input : FVarId := ⟨`input⟩
private def result : FVarId := ⟨`result⟩
private def stop : LCNF.Code .impure := .return result
private def call (name : Name) (args : Array (LCNF.Arg .impure))
    (rest : LCNF.Code .impure := stop) : LCNF.Code .impure :=
  .let {
    fvarId := result
    binderName := `result
    type := LCNF.ImpureType.tobject
    value := .fap name args } rest
private def nullary (name : Name) (rest : LCNF.Code .impure := stop) : LCNF.Code .impure :=
  call name #[] rest
private def alternatives (alts : Array (LCNF.Alt .impure)) : LCNF.Code .impure :=
  .cases (.mk ``Nat LCNF.ImpureType.tobject input alts)
private def join (body continuation : LCNF.Code .impure) : LCNF.Code .impure :=
  .jp (.mk ⟨`jp⟩ `jp #[] LCNF.ImpureType.tobject body) continuation
private def wrap (body : LCNF.Code .impure) : LCNF.Code .impure :=
  .oset input 0 .erased (.uset input 0 input
    (.sset input 0 0 input LCNF.ImpureType.tobject (.setTag input 0
      (.inc input 1 false false (.dec input 1 false false none (.del input body))))))

private structure Case where
  label : String
  names : Array Name := #[]
  code : LCNF.Code .impure
  expected : Array Name

private def cases : Array Case := #[
  { label := "return-empty", code := stop, expected := #[] },
  { label := "return-preseed", names := #[`Seed, `Alpha, `Seed], code := stop, expected := #[`Seed, `Alpha, `Seed] },
  { label := "nonempty-fvar", names := #[`Seed], code := call `Alpha #[.fvar input], expected := #[`Seed] },
  { label := "nonempty-erased", names := #[`Seed], code := call `Alpha #[.erased], expected := #[`Seed] },
  { label := "nonempty-two", names := #[`Seed], code := call `Alpha #[.fvar input, .erased], expected := #[`Seed] },
  { label := "nullary", code := nullary `Alpha, expected := #[`Alpha] },
  { label := "nullary-preseed", names := #[`Seed], code := nullary `Alpha, expected := #[`Seed, `Alpha] },
  { label := "duplicate-call", code := nullary `Alpha (nullary `Beta (nullary `Alpha)), expected := #[`Alpha, `Beta] },
  { label := "preserve-preseed-duplicates", names := #[`Seed, `Alpha, `Seed],
    code := nullary `Alpha (nullary `Beta (nullary `Alpha)), expected := #[`Seed, `Alpha, `Seed, `Beta] },
  { label := "nonempty-then-nullary", code := call `Alpha #[.fvar input] (nullary `Beta), expected := #[`Beta] },
  { label := "join-body-before-continuation", code := join (nullary `JoinBody) (nullary `Continuation),
    expected := #[`JoinBody, `Continuation] },
  { label := "join-preserves-preseed-order", names := #[`Continuation],
    code := join (nullary `JoinBody) (nullary `Continuation), expected := #[`Continuation, `JoinBody] },
  { label := "join-duplicate", code := join (nullary `Alpha) (nullary `Alpha), expected := #[`Alpha] },
  { label := "cases-empty", names := #[`Seed], code := alternatives #[], expected := #[`Seed] },
  { label := "cases-order", code := alternatives #[.default (nullary `Alpha),
      .ctorAlt default (nullary `Beta), .default (nullary `Alpha)], expected := #[`Alpha, `Beta] },
  { label := "cases-reversed", code := alternatives #[.default (nullary `Beta), .default (nullary `Alpha)],
    expected := #[`Beta, `Alpha] },
  { label := "cases-preseed", names := #[`Beta, `Seed],
    code := alternatives #[.default (nullary `Alpha), .default (nullary `Beta)], expected := #[`Beta, `Seed, `Alpha] },
  { label := "join-cases-continuation", code := join
      (alternatives #[.default (nullary `Alpha), .default (nullary `Beta)]) (nullary `Gamma),
    expected := #[`Alpha, `Beta, `Gamma] },
  { label := "nested-case-order", code := alternatives #[.default
      (alternatives #[.default (nullary `Alpha), .default (nullary `Beta)]), .default (nullary `Gamma)],
    expected := #[`Alpha, `Beta, `Gamma] },
  { label := "all-continuation-constructors", names := #[`Seed], code := wrap (nullary `Alpha),
    expected := #[`Seed, `Alpha] },
  { label := "jump", names := #[`Seed], code := .jmp input #[], expected := #[`Seed] },
  { label := "unreach", names := #[`Seed], code := .unreach LCNF.ImpureType.tobject, expected := #[`Seed] }
]

private def runCase (test : Case) : IO Unit := do
  let actual := collectCachedCallsCode test.names test.code
  unless actual == test.expected do
    throw <| IO.userError s!"{test.label}: expected {test.expected}, got {actual}"
  IO.println <| Json.compress <| Json.mkObj [
    ("label", toJson test.label), ("names", toJson (actual.toList.map Name.toString))]

#eval do
  cases.forM runCase
  for (label, alternative) in #[
      ("default-alt", LCNF.Alt.default (nullary `Alpha)),
      ("ctor-alt", LCNF.Alt.ctorAlt default (nullary `Alpha))] do
    let actual := collectCachedCallsAlt #[`Seed] alternative
    unless actual == #[`Seed, `Alpha] do
      throw <| IO.userError s!"{label}: unexpected direct-alt traversal"
    IO.println <| Json.compress <| Json.mkObj [
      ("label", toJson label), ("names", toJson (actual.toList.map Name.toString))]

#print axioms collectCachedCallsCode
#print axioms collectCachedCallsAlt
#print axioms collectCachedCallsCode_return
#print axioms collectCachedCallsCode_nonemptyFap
#print axioms capturedAddCacheEmpty
#print axioms capturedUInt64CacheEmpty

end Fir.Wasm.LowerCacheTests
