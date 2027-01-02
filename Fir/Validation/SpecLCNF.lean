module

public import Fir.Validation.LCNF
public import Fir.LeanIR.Spec.Check
public import Fir.LeanIR.Spec.Execution
public import Lean.Compiler.ClosedTermCache
public import Lean.Compiler.LCNF.SimpleGroundExpr
public import Lean.Compiler.InitAttr

/-!
# Running the validation corpus on the specification machine

`Fir.LeanIR.Spec` is the machine that the compiler theorems use. This module
runs it on Final Impure LCNF captured from Lean, and decodes the result for the
comparison with native execution.

Imported primitives come from `validationExternals`, which works on the heap of
the reference interpreter. `oracle` translates the heap before and after each
call. A cell that the call leaves alone keeps its specification contents, so
the translation of initialized bytes to typed scalar fields is never needed.
The machine itself is `Spec.step`, unchanged.
-/

public section

namespace Fir.Validation.SpecLcnf

open Lean Lean.Compiler Fir.LeanIR

/-- The native reference runs on a 64-bit target. -/
abbrev arch : WordSize := .bits64
abbrev Value := Spec.Value arch
abbrev Heap := Spec.Heap arch
abbrev State := Spec.State arch

/-! ## Translation to and from the reference heap -/

def valueOut : Value → Impure.Value
  | .object (.tagged n _) => .object (.tagged (UInt64.ofNat n))
  | .object (.heap l) => .object (.heap l)
  | .scalar (.uint8 v) => .scalar (.uint8 v)
  | .scalar (.uint16 v) => .scalar (.uint16 v)
  | .scalar (.uint32 v) => .scalar (.uint32 v)
  | .scalar (.uint64 v) => .scalar (.uint64 v)
  | .scalar (.usize v) => .usize (UInt64.ofNat v.toNat)
  | .scalar (.float32 v) => .scalar (.float32Bits v)
  | .scalar (.float v) => .scalar (.float64Bits v)
  | .erased => .erased

def valueIn : Impure.Value → Except String Value
  | .object (.tagged n) =>
    if h : n.toNat ≤ arch.maxTaggedPayload then .ok (.object (.tagged n.toNat h))
    else .error "tagged payload out of range"
  | .object (.heap l) => .ok (.object (.heap l))
  | .scalar (.uint8 v) => .ok (.scalar (.uint8 v))
  | .scalar (.uint16 v) => .ok (.scalar (.uint16 v))
  | .scalar (.uint32 v) => .ok (.scalar (.uint32 v))
  | .scalar (.uint64 v) => .ok (.scalar (.uint64 v))
  | .scalar (.float32Bits v) => .ok (.scalar (.float32 v))
  | .scalar (.float64Bits v) => .ok (.scalar (.float v))
  | .usize v => .ok (.scalar (.usize (BitVec.ofNat _ v.toNat)))
  | .erased => .ok .erased
  | .reuseToken _ => .error "reuse token outside of a reset"

def scalarType (s : Spec.ScalarValue arch) : Expr :=
  match s.type with
  | .uint8 => LCNF.ImpureType.uint8
  | .uint16 => LCNF.ImpureType.uint16
  | .uint32 => LCNF.ImpureType.uint32
  | .uint64 => LCNF.ImpureType.uint64
  | .usize => LCNF.ImpureType.usize
  | .float32 => LCNF.ImpureType.float32
  | .float => LCNF.ImpureType.float

def objectOut : Spec.HeapObject arch → Impure.HeapObject
  | .ctor c => .ctor {
      tag := c.tag
      objectFields := c.objectFields.map valueOut
      usizeFields := c.usizeFields.map fun w => UInt64.ofNat ((w.map (·.toNat)).getD 0)
      scalarFields := [] }
  | .closure f n xs => .closure f n (xs.map valueOut)
  | .boxed s => .boxed (scalarType s) (valueOut (.scalar s))
  | .string s => .string s
  | .natural n => .natural n
  | .integer i => .integer i
  | .byteArray b => .byteArray b.data
  | .array xs => .array (xs.map valueOut) xs.size
  | .opaque n => .opaque n

/-- Little-endian bytes of the packed scalar area. A byte that no field
covers stays uninitialized. -/
def scalarBytes (fields : List Impure.ScalarField) : Except String (Array (Option UInt8)) := do
  let mut pieces : Array (Nat × Spec.ScalarValue arch) := #[]
  for f in fields do
    let .scalar s ← valueIn (.scalar f.value) | throw "scalar field"
    pieces := pieces.push (f.offset, s)
  let size := pieces.foldl (fun n (off, s) => max n (off + s.type.byteWidth arch)) 0
  let mut bytes := Array.replicate size none
  for (off, s) in pieces do
    for i in [:s.type.byteWidth arch] do
      bytes := bytes.setIfInBounds (off + i) (some (s.bits / 256^i).toUInt8)
  return bytes

def objectIn : Impure.HeapObject → Except String (Spec.HeapObject arch)
  | .ctor c => return .ctor {
      tag := c.tag
      objectFields := ← c.objectFields.mapM valueIn
      usizeFields := c.usizeFields.map fun w => some (BitVec.ofNat _ w.toNat)
      scalarBytes := ← scalarBytes c.scalarFields }
  | .closure f n xs => return .closure f n (← xs.mapM valueIn)
  | .boxed _ v => do
    let .scalar s ← valueIn v | throw "boxed value"
    return .boxed s
  | .string s => return .string s
  | .natural n => return .natural n
  | .integer i => return .integer i
  | .byteArray b => return .byteArray ⟨b⟩
  | .array xs _ => return .array (← xs.mapM valueIn)
  | .opaque n => return .opaque n

def cellOut (c : Spec.HeapCell arch) : Impure.HeapCell :=
  { object := objectOut c.object, rc := c.rc, persistent := c.persistent, live := c.live }

def heapOut (h : Heap) : Impure.Heap :=
  (h.mapIdx fun i c => (i, cellOut c)).toList.reverse

/-- An unchanged object keeps its specification contents. -/
def heapIn (before : Heap) (after : Impure.Heap) (size : Nat) : Except String Heap := do
  let cells := after.foldl (init := Array.replicate size none) fun cs (l, c) =>
    cs.setIfInBounds l (some c)
  cells.mapIdxM fun l cell? => do
    let some cell := cell? | throw s!"location {l} is missing"
    if let some old := before[l]? then
      let same := cellOut old
      if same == cell then return old
      if same.object == cell.object then
        return { old with rc := cell.rc, persistent := cell.persistent, live := cell.live }
    return { object := ← objectIn cell.object, rc := cell.rc
             persistent := cell.persistent, live := cell.live }

def oracle : Spec.ExternalOracle arch := fun q h w =>
  let request : Impure.ExternalRequest := {
    name := q.name
    paramTypes := q.params.map (·.type)
    resultType := .const ``Unit []
    args := q.args.map valueOut }
  let runtime : Impure.RuntimeState := { heap := heapOut h, nextLocation := h.size, world := w }
  match Lcnf.validationExternals.call request runtime with
  | .error fault => .refuse (toString (repr fault))
  | .ok r => match (do return (← valueIn r.value, ← heapIn h r.heap r.nextLocation) : Except String _) with
    | .ok (v, heap) => .ok v heap r.world
    | .error message => .refuse s!"translation: {message}"

/-! ## Declaration metadata -/

private partial def references (code : LCNF.Code .impure) : Array Name :=
  match code with
  | .let d k =>
    let own := match d.value with | .fap f _ | .pap f _ => #[f] | _ => #[]
    own ++ references k
  | .jp d k => references d.value ++ references k
  | .cases cs => cs.alts.foldl (fun acc alt => acc ++ references alt.getCode) #[]
  | .oset (k := k) .. | .uset (k := k) .. | .sset (k := k) .. | .setTag (k := k) ..
  | .inc (k := k) .. | .dec (k := k) .. | .del (k := k) .. => references k
  | _ => #[]

private partial def visit (p : ImpureProgram) (state : NameSet × List Name) (n : Name) :
    NameSet × List Name :=
  if state.1.contains n then state else
    let seen := (state.1.insert n, state.2)
    match p.findDecl? n with
    | some d => match d.value with
      | .code body =>
        let (names, order) := (references body).foldl (visit p) seen
        (names, n :: order)
      | .extern _ => seen
    | none => seen

/-- Classify declarations as `EmitC.emitDeclInit` does. An imported constant
is data of another module, which that module has already initialized.
Optional `closedTermNames` and `simpleGroundNames` carry the snapshots taken
from Lean's transient `closedTermCacheExt` and `simpleGroundDeclExt` before
`withoutModifyingEnv` unwinds the capture environment. -/
def moduleOf (env : Environment) (p : ImpureProgram) (isPublic : Name → Bool)
    (closedTermNames : Array Name := #[]) (simpleGroundNames : Array Name := #[]) : Spec.Module :=
  let kind (d : Spec.Decl) : Spec.DeclMeta :=
    let io := { publicIO := isPublic d.name : Spec.DeclMeta }
    if d.value matches .extern _ then
      if d.params.isEmpty then { io with initClass := .closedLazy } else io
    else if isIOUnitInitFn env d.name then { io with initClass := .initEffect }
    else if !d.params.isEmpty then io
    else if let some f := getInitFnNameFor? env d.name then
      { io with initClass := .ioInit, initializer? := some f }
    else if LCNF.isSimpleGroundDecl env d.name || simpleGroundNames.contains d.name then
      { io with initClass := .simpleGround }
    else
      { io with
        initClass := .closedLazy
        eager := !(isClosedTermName env d.name || closedTermNames.contains d.name) }
  let table : NameMap Spec.DeclMeta := p.decls.foldl (fun t d => t.insert d.name (kind d)) {}
  let metaOf n := (table.find? n).getD {}
  let order := (p.decls.foldl (fun s d => visit p s d.name) ({}, [])).2.reverse
  Spec.Module.ofProgram p metaOf (order.filter fun n => (metaOf n).scheduled)

/-- Build a `Spec.Module` directly from a captured `Lcnf.Artifact`, using its
snapshotted `closedTermNames` and `simpleGroundNames` metadata. -/
def moduleOfArtifact (env : Environment) (artifact : Lcnf.Artifact)
    (isPublic : Name → Bool) : Spec.Module :=
  moduleOf env artifact.program isPublic artifact.closedTermNames artifact.simpleGroundNames

/-! ## Decoding and execution -/

partial def decode (h : Heap) (schema : ValidationSchema) (v : Value) :
    Except String ValidationDatum := do
  let object : Except String (Spec.HeapObject arch) := do
    let .object (.heap l) := v | throw s!"{repr schema}: expected a heap object, got {repr v}"
    let some c := h[l]? | throw "missing cell"
    unless c.live do throw "dead cell"
    return c.object
  match schema, v with
  | .unit, .object (.tagged 0 _) => return .unit
  | .bool, .scalar (.uint8 0) | .bool, .object (.tagged 0 _) => return .bool false
  | .bool, .scalar (.uint8 1) | .bool, .object (.tagged 1 _) => return .bool true
  | .nat, .object (.tagged n _) => return .nat n
  | .int, .object (.tagged n _) => return .int (← Lcnf.decodeImmediateInt (UInt64.ofNat n))
  | .usize, .scalar (.usize n) => return .usize (UInt64.ofNat n.toNat)
  | .bits 8, .scalar (.uint8 n) => return .bits 8 n.toUInt64
  | .bits 16, .scalar (.uint16 n) => return .bits 16 n.toUInt64
  | .bits 32, .scalar (.uint32 n) => return .bits 32 n.toUInt64
  | .bits 64, .scalar (.uint64 n) => return .bits 64 n
  | .float32, .scalar (.float32 n) => return .bits 32 n.toUInt64
  | .float64, .scalar (.float n) => return .bits 64 n
  | .seq _, .object (.tagged 0 _) => return .seq #[]
  | .ctor name tag #[], .object (.tagged n _) =>
    if n == tag then return .ctor name tag #[] else throw s!"{name}: tag {n}, expected {tag}"
  | .boxed scalar, _ => do
    let ty : ScalarType ← match scalar with
      | .bool | .bits 8 => pure .uint8
      | .bits 16 => pure .uint16
      | .bits 32 => pure .uint32
      | .bits 64 => pure .uint64
      | .usize => pure .usize
      | .float32 => pure .float32
      | .float64 => pure .float
      | s => throw s!"not a scalar: {repr s}"
    let .ok s := Spec.unbox h v ty | throw "unbox"
    decode h scalar (.scalar s)
  | _, _ => match schema, ← object with
    | .nat, .natural n => return .nat n
    | .int, .integer i => return .int i
    | .string, .string s => return .string s
    | .bytes, .byteArray b => return .bytes (b.data.map (·.toNat))
    | .array e, .array xs => return .seq (← xs.mapM (decode h e))
    | .seq e, .ctor c => do
      let (1, #[x, xs]) := (c.tag, c.objectFields) | throw "expected List.cons"
      let .seq tail ← decode h (.seq e) xs | throw "expected a list"
      return .seq (#[← decode h e x] ++ tail)
    | .ctor name tag schemas, .ctor c => do
      let kinds ← schemas.mapM Lcnf.constructorFieldKind
      let totals := Lcnf.constructorFieldCounts kinds
      unless c.tag == tag && c.layout == ⟨totals.objects, totals.usizes, totals.scalarBytes⟩ do
        throw s!"{name}: tag {c.tag}, layout {repr c.layout}"
      let mut seen : Lcnf.ConstructorFieldCounts := {}
      let mut fields := #[]
      for s in schemas, k in kinds do
        match k with
        | .object =>
          let some x := c.objectFields[seen.objects]? | throw "object field"
          fields := fields.push (← decode h s x)
          seen := { seen with objects := seen.objects + 1 }
        | .usize =>
          let some (some x) := c.usizeFields[seen.usizes]? | throw "uninitialized word field"
          fields := fields.push (← decode h s (.scalar (.usize x)))
          seen := { seen with usizes := seen.usizes + 1 }
        | .scalar bytes =>
          let ty : ScalarType ← match s with
            | .bool | .bits 8 => pure .uint8
            | .bits 16 => pure .uint16
            | .bits 32 => pure .uint32
            | .bits 64 => pure .uint64
            | .float32 => pure .float32
            | .float64 => pure .float
            | s => throw s!"packed field {repr s}"
          let off := totals.scalarBaseOffset bytes + bytes * seen.scalarCount bytes
          let .ok x := c.read (totals.objects + totals.usizes) off ty
            | throw "uninitialized scalar field"
          fields := fields.push (← decode h s (.scalar x))
          seen := seen.incrementScalar bytes
      return .ctor name tag fields
    | s, _ => throw s!"cannot decode {repr v} as {repr s}"

inductive Ended where
  | returned (heap : Heap) (v : Value)
  | wrong (control : String)
  | failed (why : Fir.Compiler.DefinedFailure)
  | outOfFuel

structure Run where
  ended : Ended
  effects : Array EffectEvent := #[]
  steps : Nat := 0

private def describe (s : State) : String :=
  match s.control with
  | .initialize ns .. => s!"initialize {ns.head?}"
  | .call f xs => s!"call {f} {repr xs}"
  | .apply f xs => s!"apply {repr f} {repr xs}"
  | .code _ k => s!"code {Fir.Compiler.Lcnf.codeHeadForm k}"
  | .ret v _ => s!"return {repr v}"

/-- Iterate `Spec.step`, and decode each projected external call at its time. -/
def drive (m : Spec.Module) (projections : Array Corpus.EffectProjection) :
    Nat → State → Run → Except String Run
  | 0, _, run => .ok { run with ended := .outOfFuel }
  | fuel+1, s, run => do
    match Spec.step m (Spec.stickyRcPolicy arch) oracle s with
    | .inl (.terminates ..) =>
      let .ret v _ := s.control | throw "terminated without a result"
      return { run with ended := .returned s.rt.heap v, steps := run.steps + 1 }
    | .inl (.definedFail _ _ why) => return { run with ended := .failed why }
    | .inl _ => return { run with ended := .wrong (describe s) }
    | .inr next =>
      let mut effects := run.effects
      if s.rt.trace.size < next.rt.trace.size then
        if let (.call f xs, .ret v _) := (s.control, next.control) then
          if let some p := projections.find? (·.external == f) then
            unless p.argSchemas.size == xs.size do throw s!"effect arity of {f}"
            let args ← (p.argSchemas.zip xs).mapM fun (t, x) => decode s.rt.heap t x
            let result ← p.resultSchema.mapM fun t => decode next.rt.heap t v
            effects := effects.push { operation := p.operation, args, result }
      drive m projections fuel next { run with effects, steps := run.steps + 1 }

def execute (env : Environment) (case : Corpus.Case) (artifact : Lcnf.Artifact) :
    BackendResult × Spec.Module :=
  let m := moduleOfArtifact env artifact fun n => case.effectProjections.any (·.external == n)
  let result : Except String Run := do
    let (rt, args) ← Lcnf.encodeArgs case.argSchemas case.args case.argumentAliases
      case.nestedArgumentAliases
    let heap ← heapIn #[] rt.heap rt.nextLocation
    let start := Spec.start m case.entry (← args.mapM valueIn) { heap }
    -- Suspended calls and returns are separate steps, so allow more of them.
    drive m case.effectProjections (4 * case.fuel) start { ended := .outOfFuel }
  let outcome : BackendOutcome := match result with
    | .error message => .failure message
    | .ok run => match run.ended with
      | .outOfFuel => .outOfFuel case.fuel
      | .wrong at_ => .success {
          termination := .runtimeFault "goes-wrong" at_, effects := run.effects }
      | .failed why => .success {
          termination := .runtimeFault "external-failure" (toString (repr why)), effects := run.effects }
      | .returned h v => match decode h case.resultSchema v with
        | .ok datum => .success { termination := .returned datum, effects := run.effects }
        | .error message => .failure message
  ({ caseId := case.id, backend := "spec", outcome }, m)

def runCase (case : Corpus.Case) : CoreM (BackendResult × Spec.Module) := do
  let artifact ← Lcnf.compileEntry case.entry case.dependencies
  return execute (← getEnv) { case with entry := artifact.entry } artifact

end Fir.Validation.SpecLcnf
