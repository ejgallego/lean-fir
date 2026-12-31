import Fir.LeanIR.Spec
import Fir.Compiler.Contract
import Fir.Compiler.OwnedArguments
import Fir.Wasm.Emit.Binary
import Fir.Wasm.Emit.BinaryNames
import Fir.Wasm.Emit.ResidentPanicReport

/-!
Minimal reproducer for `FIR-BUG-wasm-none-direct-exported-lazy-constant-uncached`.

Compiles three minimal valid modules with `compileBinaryArtifact` and evaluates
their repeated-call `Spec` semantics (`Spec.stickyRcPolicy`, `callPrimitives.meaning`,
persistent `rt` and `trace` across calls):

1. `direct_panic` (BUG): Directly exported 0-param `closedLazy` constant `c_direct`
   (no internal caller) that calls `panicCore "direct-lazy-boom"` and returns `42`.
   Calls `[c_direct(), c_direct()]`: `Spec` caches `c_direct` (1 report); the binary
   has `initializers = []` and emits 2 reports.
2. `direct_obj_uaf` (BUG): Directly exported 0-param `closedLazy` constant `c_obj`
   (no internal caller) returning a heap `Pair(2^64+111, 2^64+222)`, followed by two
   owned consumptions `[c_obj(), ownedSum(res 0), ownedSum(res 0)]`. `Spec` persists
   `c_obj` (`persistent = true`, so `dec` is a no-op and both calls return `333`);
   the binary returns a non-persistent `rc = 1` object, frees it on Call 1, and traps
   with `RuntimeError: unreachable` (UAF) on Call 2.
3. `slotted_panic` (CONTROL): Same panicking constant `c_slotted` with one internal
   caller `wrap`. `cachedDeclarationNames` gives `c_slotted` a cache slot,
   `CachedExport.route` wraps its export, and `[c_slotted(), c_slotted()]` emits
   exactly 1 report, matching `Spec`.

Run:
  export LAKE_CACHE_DIR="$(bash scripts/fir-lake-cache-path.sh)" LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
  lake env lean --run bugs/repro/DirectExportedLazyConstant.lean .deps/repro/direct-exported-lazy-constant
  node bugs/repro/direct-exported-lazy-constant.mjs .deps/repro/direct-exported-lazy-constant
-/

open Lean Lean.Compiler Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler Fir.Compiler.Contract
open Lean.Compiler.LCNF.ImpureType (tobject object uint32)

private abbrev C := LCNF.Code .impure
private abbrev D := LCNF.Decl .impure

private def fv (s : String) : FVarId := ⟨.mkSimple s⟩
private def mkP (s : String) (t : Expr) (borrow := false) : LCNF.Param .impure :=
  ⟨fv s, .mkSimple s, t, borrow⟩
private def mkLet (s : String) (t : Expr) (e : LCNF.LetValue .impure) (k : C) : C :=
  .let ⟨fv s, .mkSimple s, t, e⟩ k
private def mkFn (n : Name) (ps : Array (LCNF.Param .impure)) (t : Expr) (k : C) : D :=
  { name := n, params := ps, levelParams := [], type := t, inlineAttr? := none, value := .code k }
private def mkExt (n : Name) (c : String) (ps : Array (LCNF.Param .impure)) (t : Expr) : D :=
  { name := n, params := ps, levelParams := [], type := t, inlineAttr? := none,
    value := .extern { entries := [.standard `all c] } }

private def erTy : Expr := LCNF.ImpureType.erased

private def modOf (decls : Array D) : Spec.Module :=
  let mm : Std.HashMap Name Spec.DeclMeta := decls.foldl (init := {}) fun m d =>
    m.insert d.name {
      initClass := if d.params.isEmpty then .closedLazy else .regular
      publicIO := false
      boxedABI := Spec.boxedABI d
      resultMode := Spec.resultModeFor d.name
    }
  { program := { decls }, initOrder := [],
    metaOf := fun n => mm.getD n { publicIO := false, resultMode := Spec.resultModeFor n } }

private inductive CallArg where
  | u32 (n : UInt32)
  | result (i : Nat)

private structure CallSpec where
  entry : Name
  args : List CallArg

private inductive CallOutcome where
  | ret (rt' : Spec.Runtime .bits32) (v : Spec.Value .bits32)
  | wrong (t : Array (Spec.Event .bits32))
  | fail (t : Array (Spec.Event .bits32)) (why : String)
  | limit
  deriving Inhabited

private partial def runOne (m : Spec.Module) (fuel : Nat) (st : Spec.State .bits32) : CallOutcome :=
  if fuel == 0 then .limit
  else match Spec.step m (Spec.stickyRcPolicy .bits32) Primitives.callPrimitives.meaning st with
  | .inr s => runOne m (fuel - 1) s
  | .inl (.goesWrong t) => .wrong t
  | .inl (.terminates _ _ _) =>
    match st.control with
    | .ret v _ => .ret st.rt v
    | _ => .limit
  | .inl (.definedFail t _ f) =>
    let why := match f with | .externalRefusal n r => s!"refusal {n}: {r}" | .panic r => s!"panic {r}"
    .fail t why
  | .inl _ => .limit

private def valJson : Spec.Value .bits32 → Json
  | .erased => Json.mkObj [("k", "erased")]
  | .object (.tagged n _) => Json.mkObj [("k", "tagged"), ("n", toString n)]
  | .object (.heap l) => Json.mkObj [("k", "heap"), ("loc", l)]
  | .scalar s => Json.mkObj [("k", "scalar"), ("bits", toString s.bits)]

private def reportsJson (m : Spec.Module) (t : Array (Spec.Event .bits32)) : Json :=
  .arr <| (Spec.publicTrace m t).map fun e =>
    match Contract.observed m e with | .report s => .str s | .io _ => .str "IO"

private def runCalls (m : Spec.Module) (calls : List CallSpec) : Json :=
  let rec go (rt : Spec.Runtime .bits32) (vs : List (Spec.Value .bits32)) : List CallSpec → Json
    | [] => Json.mkObj [
        ("k", "terminates"),
        ("rep", reportsJson m rt.trace),
        ("results", .arr (vs.toArray.map valJson))
      ]
    | c :: rest =>
      let argVals? : Option (List (Spec.Value .bits32)) := c.args.mapM fun
        | .u32 n => some (.scalar (.uint32 n))
        | .result i => vs[i]?
      match argVals? with
      | none => Json.mkObj [("k", "wrong"), ("rep", reportsJson m rt.trace)]
      | some argVals =>
        match runOne m 200000 (Spec.start m c.entry argVals.toArray rt) with
        | .ret rt' v => go rt' (vs ++ [v]) rest
        | .wrong t => Json.mkObj [("k", "wrong"), ("rep", reportsJson m t)]
        | .fail t why => Json.mkObj [("k", "fail"), ("why", why), ("rep", reportsJson m t)]
        | .limit => Json.mkObj [("k", "limit")]
  go { heap := #[], globals := [], world := 0, trace := #[] } [] calls

private def reportStartOf (art : BinaryArtifact) : Nat :=
  let dataEnd := art.linked.dataSegments.foldl (fun acc seg => Nat.max acc (seg.offset.toNat + seg.bytes.size)) 1024
  let aligned := ((dataEnd + 7) / 8) * 8
  if aligned < 1024 then 1024 else aligned

private def emitCase (outDir : System.FilePath) (id : String)
    (decls : Array D) (entries : Array Name) (calls : List CallSpec) : IO Json := do
  let m := modOf decls
  if !Spec.checkModule .bits32 m then
    throw <| IO.userError s!"{id}: Spec.checkModule failed"
  let art ← match compileBinaryArtifact m.program entries with
    | .ok a => pure a
    | .error e => throw <| IO.userError s!"{id}: compileBinaryArtifact failed: {e}"
  let wasmFile := s!"{id}.wasm"
  IO.FS.writeBinFile (outDir / wasmFile) art.bytes
  let src := runCalls m calls
  let callsJson := calls.toArray.map fun c =>
    let expName := (Fir.Wasm.Emit.BinaryNames.reference art.source c.entry).toString
    let argsJson := c.args.toArray.map fun
      | .u32 n => Json.mkObj [("k", "u32"), ("v", n.toNat)]
      | .result i => Json.mkObj [("k", "result"), ("i", i)]
    Json.mkObj [("entry", c.entry.toString), ("export", expName), ("args", .arr argsJson)]
  return Json.mkObj [
    ("id", id),
    ("wasm", wasmFile),
    ("slots", .arr (art.linked.initializers.map fun n => .str n.toString)),
    ("reportStart", reportStartOf art),
    ("calls", .arr callsJson),
    ("source", src)
  ]

private def extPanicCore : D := mkExt `panicCore "lean_panic_fn"
  #[mkP "ty" erTy false, mkP "defVal" tobject true, mkP "msg" object false] tobject
private def extNatAdd : D := mkExt `Nat.add "lean_nat_add"
  #[mkP "a" tobject true, mkP "b" tobject true] tobject
private def extUInt32OfNat : D := mkExt `UInt32.ofNat "lean_uint32_of_nat"
  #[mkP "a" tobject true] uint32

private def ctorPair : LCNF.CtorInfo :=
  { name := `Pair.mk, cidx := 0, size := 2, usize := 0, ssize := 0 }

def main (args : List String) : IO Unit := do
  let outDir : System.FilePath :=
    args.head?.map System.FilePath.mk |>.getD ".deps/repro/direct-exported-lazy-constant"
  IO.FS.createDirAll outDir

  -- Case 1: Directly exported 0-param closedLazy constant with panicCore (no internal caller)
  let c1 ← emitCase outDir "direct_panic" #[
    extPanicCore, extUInt32OfNat,
    mkFn `c_direct #[] tobject (
      mkLet "msg" object (.lit (.str "direct-lazy-boom")) <|
      mkLet "dv" tobject (.lit (.nat 42)) <|
      mkLet "r" tobject (.fap `panicCore #[.erased, .fvar (fv "dv"), .fvar (fv "msg")]) <|
      .return (fv "r")
    ),
    mkFn `toU32 #[mkP "x" tobject true] uint32 (
      mkLet "u" uint32 (.fap `UInt32.ofNat #[.fvar (fv "x")]) <| .return (fv "u")
    )
  ] #[`c_direct, `toU32] [
    ⟨`c_direct, []⟩,
    ⟨`c_direct, []⟩,
    ⟨`toU32, [.result 0]⟩,
    ⟨`toU32, [.result 1]⟩
  ]

  -- Case 2: Directly exported 0-param closedLazy heap-object constant consumed owned twice
  let c2 ← emitCase outDir "direct_obj_uaf" #[
    extNatAdd, extUInt32OfNat,
    mkFn `c_obj #[] object (
      mkLet "a" tobject (.lit (.nat (2^64 + 111))) <|
      mkLet "b" tobject (.lit (.nat (2^64 + 222))) <|
      mkLet "p" object (.ctor ctorPair #[.fvar (fv "a"), .fvar (fv "b")]) <|
      .return (fv "p")
    ),
    mkFn `ownedSum #[mkP "p" object false] uint32 (
      mkLet "a" tobject (.oproj 0 (fv "p")) <|
      mkLet "b" tobject (.oproj 1 (fv "p")) <|
      mkLet "s" tobject (.fap `Nat.add #[.fvar (fv "a"), .fvar (fv "b")]) <|
      mkLet "u" uint32 (.fap `UInt32.ofNat #[.fvar (fv "s")]) <|
      .dec (fv "s") 1 true false none <|
      .dec (fv "p") 1 true false none <|
      .return (fv "u")
    )
  ] #[`c_obj, `ownedSum] [
    ⟨`c_obj, []⟩,
    ⟨`ownedSum, [.result 0]⟩,
    ⟨`ownedSum, [.result 0]⟩
  ]

  -- Positive control: same panicking constant with one internal caller `wrap` -> slotted!
  let c3 ← emitCase outDir "slotted_panic_control" #[
    extPanicCore, extUInt32OfNat,
    mkFn `c_slotted #[] tobject (
      mkLet "msg" object (.lit (.str "slotted-boom")) <|
      mkLet "dv" tobject (.lit (.nat 42)) <|
      mkLet "r" tobject (.fap `panicCore #[.erased, .fvar (fv "dv"), .fvar (fv "msg")]) <|
      .return (fv "r")
    ),
    mkFn `wrap #[mkP "d" uint32 false] uint32 (
      mkLet "v" tobject (.fap `c_slotted #[]) <|
      mkLet "u" uint32 (.fap `UInt32.ofNat #[.fvar (fv "v")]) <|
      .return (fv "u")
    )
  ] #[`c_slotted, `wrap] [
    ⟨`c_slotted, []⟩,
    ⟨`c_slotted, []⟩
  ]

  IO.FS.writeFile (outDir / "manifest.json") (Json.pretty (.arr #[c1, c2, c3]))
  IO.println s!"wrote manifest to {outDir / "manifest.json"}"
