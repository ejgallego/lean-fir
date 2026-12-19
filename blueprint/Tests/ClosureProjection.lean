import FirBlueprint.Targets.EmbedBase
import FirBlueprint.Targets.WarmPlan
import FirBlueprint.Targets.PairProgram
import FirBlueprint.Targets.CompiledPapRcProjectionReturn
import FirBlueprint.Targets.UnifiedFragmentAcceptance
import Fir.LeanIR.InterpreterExamples

/-! Distinct inputs expose permutations across capture and argument slots.
Check both sides of the source fuel threshold and compare the result,
heap ownership and caller stack suffix with the generated Wasm export.
The signed-count oracle is independent of the schedule validator. -/

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.LeanIR.InterpreterExamples
open Fir.Wasm.Concrete FirTalos.Concrete
open FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

namespace FirBlueprint.Tests.ClosureProjection

-- Two supported declarations compile to the same instructions. Arity
-- determines how much of the stack belongs to the caller. Use distinct
-- words and vary both the import offset and the declaration order.
run_cmd do
  let ty := LCNF.ImpureType.uint32
  let one := decl `one #[param x ty] ty (.code (.return x))
  let two := decl `two #[param y ty, param z ty] ty (.code (.return y))
  let tick := decl `tick #[param u LCNF.ImpureType.uint64] LCNF.ImpureType.uint64
    (.extern { entries := [] })
  for (flip, imported) in [(false, false), (true, false), (false, true), (true, true)] do
    let ds := if flip then #[two, one] else #[one, two]
    let prog : Fir.LeanIR.ImpureProgram := ⟨if imported then ds.push tick else ds⟩
    unless Fir.Wasm.supportedProgram prog && Fir.Wasm.closureFlowSafeProgram prog do
      throwError "unsupported projection pair"
    let .ok compiled := checkUnifiedCompilation prog | throwError "projection pair rejected"
    let m := compiled.target.wasmModule
    let offset := if imported then 1 else 0
    unless m.imports.length == offset do throwError "unexpected import count"
    for (d, pos, vals, answer, rest) in
        [(one, if flip then 1 else 0, #[Value.scalar (.uint32 7)], (7 : UInt32), [Wasm.Value.i32 9]),
         (two, if flip then 0 else 1, #[.scalar (.uint32 9), .scalar (.uint32 7)], 9, [])] do
      let some idx := m.findExport d.name.toString | throwError "missing export {d.name}"
      let some fn := m.funcs[pos]? | throwError "missing row {pos}"
      unless idx == offset + pos && fn.numParams == vals.size && fn.results.length == 1 do
        throwError "wrong export or signature for {d.name}"
      let [.localGet 0, .ret] := fn.body | throwError "unexpected projection for {d.name}"
      let .done obs := runProgram 3 rejectExternals prog d.name vals
        | throwError "source exhausted fuel for {d.name}"
      unless obs.outcome == .returned (.scalar (.uint32 answer)) do
        throwError "unexpected source result for {d.name}"
      let .Success stack st := Wasm.run 16 m idx (initialStore compiled.symbolic m)
          [.i32 7, .i32 9, .i64 77] compiled.hosts.env | throwError "Wasm failed for {d.name}"
      unless st.host.failure?.isNone && stack == .i32 answer :: (rest ++ [.i64 77]) do
        throwError "wrong result or caller suffix for {d.name}"

-- The call slot is always general. Vary the selected parameter and
-- the declared result independently. The value is a tag even when
-- the static comparison alone cannot establish the narrower result.
open Fir.Wasm in
run_cmd do
  let ty := LCNF.ImpureType.tobject
  let pap := letDecl c ty (.pap `project #[.fvar x])
  let grow := letDecl j ty (.fvar c #[.fvar y])
  let finish := letDecl r ty (.fvar j #[.fvar z])
  let body := LCNF.Code.let pap (.let grow (.let finish (.return r)))
  for (arg, slot) in [(ty, AbiKind.tobject), (taggedType, .tagged)] do
    for (expected, kind) in [(ty, AbiKind.tobject), (taggedType, .tagged)] do
      let callback := decl `project #[param x arg, param y ty, param z ty] ty (.code (.return x))
      let main := decl `entry #[param x arg, param y ty, param z ty] expected (.code body)
      let prog : Fir.LeanIR.ImpureProgram := ⟨#[callback, main]⟩
      let selected := projectedKind? prog callback x
      unless selected == some slot &&
          selected.any (·.refines kind) == (kind == .tobject || slot == .tagged) do
        throwError "wrong projected kind or static return test"
      unless supportedProgram prog && closureFlowSafeProgram prog &&
          effectiveDeclarationResultKind? main == some kind do
        throwError "unsupported or unexpected export kind"
      let .ok compiled := checkUnifiedCompilation prog | throwError "check failed"
      let .ok () := validateModule compiled.symbolic | throwError "module rejected"
      let .done obs := runProgram 25 rejectExternals prog `entry
          #[.object (.tagged 0), .object (.tagged 1), .object (.tagged 2)] | throwError "source timeout"
      unless obs.outcome == .returned (.object (.tagged 0)) do throwError "source did not return a tag"
      let m := compiled.target.wasmModule
      let some index := m.findExport "entry" | throwError "no export"
      let some sf := compiled.symbolic.functions[index - compiled.symbolic.imports.size]?
        | throwError "missing entry row"
      unless sf.name == `entry && sf.results == #[kind] &&
          findLocalKind? (FirTalos.Correctness.functionBindings sf) r == some .tobject do
        throwError "wrong slot or export kind"
      let .Success [.i32 1, .i64 37] st := Wasm.run 256 m index (initialStore compiled.symbolic m)
          [.i32 5, .i32 3, .i32 1, .i64 37] compiled.hosts.env | throwError "wrong stack"
      unless st.host.failure?.isNone do throwError "host failure"
      let some snap := st.host.closureApplication? | throwError "missing second call"
      unless snap.function == `project && snap.arity == 3 &&
          snap.captureKinds == #[slot, .tobject] do throwError "wrong enlarged receiver"

-- The returned tag cannot satisfy the same postcondition at the heap
-- object kind. This rules out deriving a semantic coercion from word size.
example (rt : RuntimeState) (tail : List Wasm.Value) (st : Wasm.Store Host)
    (results : List Wasm.Value) :
    ¬ RefinedReturnPost rt (.object (.tagged 0)) .object tail st results := by
  rintro ⟨_, _, _, _, represented, _⟩
  cases represented.semanticValueAtAbi

-- The empty row is a copy. Only the following nonempty call may
-- consume the receiver. Vary its kind and read both argument positions.
open Fir.Wasm in
run_cmd do
  let hi : UInt64 := 0xfedcba9876543210
  let lo : UInt64 := 0x8000000000000001
  for ty in [objType, LCNF.ImpureType.tobject] do
    for first in [false, true] do
      let d := decl `pick #[param x u64Type, param y u64Type] u64Type
        (.code (.return (if first then x else y)))
      let base := letDecl c ty (.pap `pick #[.fvar p])
      let copy := letDecl j ty (.fvar c #[])
      let finish := letDecl r u64Type (.fvar j #[.fvar u])
      for applyLast in [false, true] do
        let k := if applyLast then LCNF.Code.let finish (.return r) else .return j
        let main := decl `entry #[param p u64Type, param u u64Type]
          (if applyLast then u64Type else ty) (.code (.let base (.let copy k)))
        let prog : Fir.LeanIR.ImpureProgram := ⟨#[d, main]⟩
        unless supportedProgram prog do throwError "empty-row copy is outside the supported fragment"
        let .ok compiled := checkUnifiedCompilation prog | throwError "rejected empty-row copy"
        let .done obs := runProgram 20 rejectExternals prog `entry
            #[.scalar (.uint64 hi), .scalar (.uint64 lo)] | throwError "source timeout"
        let some cell := findCell? obs.heap 0 | throwError "missing PAP"
        let payload := if first then hi else lo
        let answer := if applyLast then Value.scalar (.uint64 payload) else .object (.heap 0)
        unless obs.outcome == .returned answer && cell.live == !applyLast &&
            cell.rc == (if applyLast then 0 else 1) &&
            cell.object == .closure `pick 2 #[.scalar (.uint64 hi)] &&
            (findCell? obs.heap 1).isNone do throwError "copy changed source receiver"
        let m := compiled.target.wasmModule
        let some index := m.findExport "entry" | throwError "missing copy export"
        let init := initialStore compiled.symbolic m
        let start := init.host.runtime.heap.heapCursor
        let some addr := Word32.ofNat? start | throwError "copy address"
        let .Success [word, .i32 37] st := Wasm.run 256 m index init
            [.i64 lo, .i64 hi, .i32 37] compiled.hosts.env | throwError "copy export or suffix"
        let heap := st.host.runtime.heap
        let result := if applyLast then Wasm.Value.i64 payload else .i32 addr.value.toUInt32
        unless st.host.failure?.isNone && word == result &&
            heap.heapCursor == start + (ClosureLayout.ofCaptures #[.uint64]).allocationBytes do
          throwError "unexpected result or allocation count"
        if applyLast then
          let .error (.deadObject _) := heap.readLiveHeader addr | throwError "receiver not consumed"
          let some snap := st.host.closureApplication? | throwError "missing application"
          unless snap.object == addr && snap.function == `pick && snap.arity == 2 &&
              snap.captureKinds == #[.uint64] do throwError "wrong receiver"
        else
          let .ok hdr := heap.readLiveHeader addr | throwError "copy consumed the receiver"
          unless hdr.kind == .closure && hdr.refCount.toNat == 1 && st.host.closureApplication?.isNone do
            throwError "empty row dispatched or changed ownership"


private def key (i : Nat) : FVarId := ⟨.num `slot i⟩

private def program (arity fixed ret : Nat) (steps : List (Bool × Nat)) :
    Fir.LeanIR.ImpureProgram :=
  let ty := LCNF.ImpureType.tobject
  let ps := (Array.range arity).map fun i => param (key i) ty
  let slots : Array (LCNF.Arg .impure) := (Array.range arity).map fun i => .fvar (key i)
  let target := decl `project ps ty (.code (.return (key ret)))
  let entry := decl `main ps ty (.code <|
    .let (letDecl c ty (.pap target.name (slots.extract 0 fixed))) <|
    rcPrefix c steps <|
      .let (letDecl r ty (.fvar c (slots.extract fixed arity))) <|
      .return r)
  ⟨#[target, entry]⟩

private def sequences : Nat → List (List (Bool × Nat))
  | 0 => [[]]
  | n + 1 => (sequences n).flatMap fun tail =>
    [(true, 1), (false, 1), (true, 2), (false, 2)].map (· :: tail)

private def oracle (steps : List (Bool × Nat)) : Option Nat := Id.run do
  let mut count : Int := 1
  for (increment, n) in steps do
    count := count + if increment then Int.ofNat n else -Int.ofNat n
    if count ≤ 0 || count ≥ 4294967296 then return none
  return some count.toNat

run_cmd do
  let mut total : Nat := 0
  let mut held : Nat := 0
  for steps in (List.range 5).flatMap sequences do
    let expected := oracle steps
    unless expected == rcBalance 1 steps do throwError "bad balance"
    let some owners := expected | do
      held := held + 1
      continue
    for arity in [1,2,3,4] do
      let inputs := (Array.range arity).map fun i => Value.object (.tagged (i + 2).toUInt64)
      let stack := ((List.range arity).reverse.map fun i => Wasm.Value.i32 (2 * i + 5).toUInt32) ++ [.i64 77]
      for fixed in [:arity] do
        for ret in [:arity] do
          let cfg := s!"arity {arity} fixed {fixed} ret {ret} steps {repr steps}"
          let prog := program arity fixed ret steps
          let .outOfFuel _ := runProgram (steps.length + 7) rejectExternals prog `main inputs
            | throwError "{cfg} projection finished below the proved fuel threshold"
          let .done obs := runProgram (steps.length + 8) rejectExternals prog `main inputs
            | throwError "{cfg} source exhausted fuel"
          let some old := findCell? obs.heap 0 | throwError "{cfg} missing closure"
          unless obs.outcome == .returned (.object (.tagged (ret + 2).toUInt64)) &&
              old.live == (owners > 1) && old.rc == owners - 1 && obs.heap.length == 1 do
            throwError "{cfg} wrong source projection or ownership"
          unless Fir.Wasm.supportedProgram prog do throwError "{cfg} unsupported"
          let .ok compiled := checkUnifiedCompilation prog | throwError "{cfg} compilation failed"
          let m := compiled.target.wasmModule
          let some i := m.findExport "main" | throwError "{cfg} missing main"
          let .Success [.i32 bits, .i64 77] store := Wasm.run 64 m i
              (initialStore compiled.symbolic m) stack compiled.hosts.env
            | throwError "{cfg} target failed or changed the caller stack"
          let heap := store.host.runtime.heap
          let .ok header := Header.read heap.memory (Word32.ofUInt32 (UInt32.ofNat heapBase))
            | throwError "{cfg} cannot read closure header"
          unless bits == (2 * ret + 5).toUInt32 && header.live == old.live &&
              header.refCount.toNat == old.rc && store.host.failure?.isNone do
            throwError "{cfg} wrong target projection or ownership"
          total := total + 1
  -- 116 valid schedules × (1² + 2² + 3² + 4²) split and result choices.
  unless total == 3480 && held == 225 do
    throwError "unexpected coverage of {total} cases and {held} excluded schedules"

-- Exercise the exact declarations and schedule used by the kernel proof.
-- Include the largest immediate so the returned i32 can have its high bit set.
run_cmd do
  let values : List Nat := [0, 1, maxImmediatePayload]
  for first in [true, false] do
    let prog := PairProgram.program first PairProgram.schedule
    let .ok compiled := checkUnifiedCompilation prog | throwError "pair rejected"
    let expected := PairProgram.symbolic first
    unless compiled.symbolic.functions == expected.functions &&
        compiled.symbolic.runtimeOperations == expected.runtimeOperations &&
        compiled.symbolic.imports == expected.imports &&
        compiled.symbolic.exports == expected.exports &&
        compiled.symbolic.closureDispatch == expected.closureDispatch &&
        compiled.symbolic.closureDescriptors == expected.closureDescriptors &&
        compiled.symbolic.initializers.isEmpty do
      throwError "unexpected pair module"
    let m := compiled.target.wasmModule
    let some i := m.findExport "main" | throwError "missing pair export"
    for a in values do
      for b in values do
        let actuals := #[Value.object (.tagged a.toUInt64), .object (.tagged b.toUInt64)]
        let selected := if first then a else b
        let .outOfFuel _ := runProgram 9 rejectExternals prog `main actuals
          | throwError "pair returned too soon"
        let .done obs := runProgram 10 rejectExternals prog `main actuals
          | throwError "pair exhausted source fuel"
        let stack := [Wasm.Value.i32 (2 * b + 1).toUInt32, .i32 (2 * a + 1).toUInt32, .i64 53]
        let .Success [.i32 bits, .i64 53] store := Wasm.run 64 m i
            (initialStore compiled.symbolic m) stack compiled.hosts.env
          | throwError "pair execution failed or lost caller stack"
        unless obs.outcome == .returned (.object (.tagged selected.toUInt64)) &&
            bits == (2 * selected + 1).toUInt32 && store.host.failure?.isNone do
          throwError "pair first={first} a={a} b={b} returned a different payload"

-- Distinguish repeated calls from new import rows. Exercise zero updates,
-- the top of the live header range, and schedules longer than the small sweep.
-- Keep decrements small since both interpreters iterate once per unit released.
run_cmd do
  let many := (List.replicate 32 [(true, 1), (false, 1)]).flatten
  let cases : List (List (Bool × Nat) × Nat) :=
    [([], 8), ([(true, 0), (false, 0)], 10),
     ([(true, 4294967294)], 9), ([(true, 4294967294), (false, 1)], 10),
     (many, 10), (many ++ [(true, 2)], 11),
     ((List.range 16).flatMap fun n => [(true, n), (false, n)], 40)]
  for (steps, width) in cases do
    let some owners := oracle steps | throwError "invalid test schedule"
    for first in [true, false] do
      let prog := PairProgram.program first steps
      let .ok compiled := checkUnifiedCompilation prog | throwError "scheduled pair rejected"
      let m := compiled.target.wasmModule
      let some f := m.funcs[1]? | throwError "missing scheduled entry"
      unless m.imports.length == width && compiled.hosts.hosts.length == width &&
          f.body.length == 10 + 2 * steps.length &&
          f.body.allInstrs.length == 36 + 2 * steps.length do
        throwError "unexpected physical layout for {repr steps}"
      let inputs := #[Value.object (.tagged 2), .object (.tagged 3)]
      let .done obs := runProgram (steps.length + 8) rejectExternals prog `main inputs
        | throwError "scheduled source did not return"
      let some old := findCell? obs.heap 0 | throwError "missing source closure"
      let some idx := m.findExport "main" | throwError "missing scheduled export"
      let .Success [.i32 bits, .i64 83] store := Wasm.run (64 + 2 * steps.length) m idx
          (initialStore compiled.symbolic m) [.i32 7, .i32 5, .i64 83] compiled.hosts.env
        | throwError "scheduled execution failed for {repr steps}"
      let .ok hdr := Header.read store.host.runtime.heap.memory
          (Word32.ofUInt32 (UInt32.ofNat heapBase)) | throwError "missing physical header"
      unless old.rc == owners - 1 && old.live == (owners > 1) &&
          hdr.live == old.live && hdr.refCount.toNat == old.rc &&
          bits == (if first then 5 else 7) && store.host.failure?.isNone &&
          obs.outcome == .returned (.object (.tagged (if first then 2 else 3))) do
        throwError "wrong scheduled return or header for {repr steps}"

      -- Sharing and independent promotions move the closure to different
      -- addresses. Both must preserve the count and the two physical inputs.
      let tag : UInt64 := 18446744073709551615
      let args := #[Value.object (.tagged tag), .object (.tagged tag)]
      let .done source := runProgram (steps.length + 8) rejectExternals prog `main args
        | throwError "full-width source did not return"
      let start := initialStore compiled.symbolic m
      for share in [true, false] do
        let .ok (heap, left, right) :=
            ObjectBoundary.Shape.prepareTags start.host.runtime.heap share tag tag
          | throwError "failed to prepare equal inputs"
        let some cell := Word32.ofNat? heap.heapCursor | throwError "closure address overflow"
        let stack := [Wasm.Value.i32 right.value.toUInt32, .i32 left.value.toUInt32, .i64 83]
        let .Success [.i32 out, .i64 83] final := Wasm.run (64 + 2 * steps.length) m idx
            (replaceHeap start heap) stack compiled.hosts.env
          | throwError "equal full-width inputs failed"
        let after := final.host.runtime.heap
        let .ok header := Header.read after.memory cell | throwError "missing closure"
        unless (left == right) == share && heap.heapCursor == heapBase + (if share then 40 else 80) &&
            header.live == old.live && header.refCount.toNat == owners - 1 &&
            source.outcome == .returned (.object (.tagged tag)) && final.host.failure?.isNone do
          throwError "unexpected sharing, return or header"
        for addr in [left, right, Word32.ofUInt32 out] do
          let .ok value := readTag after addr | throwError "tag no longer readable"
          unless value == tag do throwError "wrong equal payload"

-- Exercise every strict split and result position with promoted arguments
-- on either side of the split. Decode the whole original stack after return.
run_cmd do
  let tags : Array UInt64 := #[2147483648, 0, 18446744073709551615, 2147483647]
  for steps in [[], [(true, 2)], [(true, 2), (false, 2)]] do
    let some owners := oracle steps | throwError "invalid test schedule"
    for arity in [1,2,3,4] do
      let payloads := tags.extract 0 arity
      let args := payloads.map fun t => Value.object (.tagged t)
      for fixed in [:arity] do
        for ret in [:arity] do
          let cfg := s!"mixed row {arity}/{fixed}/{ret} {repr steps}"
          let prog := program arity fixed ret steps
          let some entry := prog.findDecl? `main | throwError "{cfg} missing entry"
          let .done obs := runProgram (steps.length + 8) rejectExternals prog `main args
            | throwError "{cfg} source exhausted fuel"
          let .ok compiled := checkUnifiedCompilation prog | throwError "{cfg} failed compilation"
          let m := compiled.target.wasmModule
          let some idx := m.findExport "main" | throwError "{cfg} missing export"
          let start := initialStore compiled.symbolic m
          let some (heap, stack) := embedInputs? prog entry args start.host.runtime.heap
            | throwError "{cfg} failed preparation"
          let some cell := Word32.ofNat? heap.heapCursor | throwError "{cfg} closure address overflow"
          let .Success [.i32 bits, .i64 17, .i32 29] final := Wasm.run 64 m idx
              (replaceHeap start heap) (stack ++ [.i64 17, .i32 29]) compiled.hosts.env
            | throwError "{cfg} failed target or changed suffix"
          let after := final.host.runtime.heap
          let .ok header := Header.read after.memory cell | throwError "{cfg} missing closure"
          let .ok chosen := readTag after (Word32.ofUInt32 bits) | throwError "{cfg} invalid return"
          unless stack.length == arity && chosen == payloads[ret]! &&
              obs.outcome == .returned (.object (.tagged chosen)) && final.host.failure?.isNone &&
              header.live == (owners > 1) && header.refCount.toNat == owners - 1 do
            throwError "{cfg} result or ownership mismatch"
          for v in stack.reverse, t in payloads do
            let .i32 word := v | throwError "{cfg} expected a word"
            let .ok decoded := readTag after (Word32.ofUInt32 word) | throwError "{cfg} lost input"
            unless decoded == t do throwError "{cfg} wrong input"

-- A different export reads a lazy constant. The projection must preserve
-- the flag, value and host slot both before and after initialization.
open Fir.Wasm in
run_cmd do
  let n : UInt64 := 0xfedcba9876543210
  let value := decl `constant #[] u64Type (.code <|
    .let (letDecl x u64Type (.lit (.uint64 n))) (.return x))
  let warm := decl `warm #[] u64Type (.code <|
    .let (letDecl y u64Type (.fap `constant #[])) (.return y))
  for ret in [0, 1] do
    let base := program 2 1 ret []
    let prog : Fir.LeanIR.ImpureProgram := ⟨#[value, warm] ++ base.decls⟩
    unless cachedDeclarationNames prog == #[`constant] && closureFlowSafeProgram prog do
      throwError "projection cache or flow"
    let .done obs := runProgram 12 rejectExternals prog `warm #[] | throwError "initializer"
    unless obs.outcome == .returned (.scalar (.uint64 n)) do throwError "source cache"
    let inputs : Array Value := #[.object (.tagged 2), .object (.tagged 3)]
    for globals in [[], [(`constant, Value.scalar (.uint64 n))]] do
      let initial : RuntimeState := { globals }
      let .outOfFuel _ := runProgram 7 rejectExternals prog `main inputs initial
        | throwError "projection finished early"
      let .done projection := runProgram 8 rejectExternals prog `main inputs initial
        | throwError "source projection"
      unless projection.outcome == .returned inputs[ret]! do throwError "source result"
    let .ok ordinary := lowerSupported prog | throwError "ordinary projection"
    let .ok filtered := lowerSupportedWithClosureTargets prog #[`project]
      | throwError "filtered projection"
    for sm in [ordinary, filtered] do
      unless sm.initializers == #[`constant] do throwError "cache table"
      let .ok () := validateModule sm | throwError "validation"
      let .ok adapted := FirTalos.adapt sm | throwError "adapter"
      let .ok hosts := resolveHosts sm | throwError "hosts"
      let m := adapted.wasmModule
      let some index := m.findExport "main" | throwError "entry"
      let some init := m.findExport "warm" | throwError "cache reader"
      let cold := initialStore sm m
      let .Success [.i64 raw] hot := Wasm.run 128 m init cold [] hosts.env
        | throwError "initialize"
      unless raw == n do throwError "wrong constant"
      for (start, ready) in [(cold, false), (hot, true)] do
        let .Success [.i32 bits, .i64 87] after := Wasm.run 128 m index start
            [.i32 7, .i32 5, .i64 87] hosts.env | throwError "cache projection"
        unless bits == (if ret == 0 then 5 else 7) && after.host.failure?.isNone do
          throwError "wrong projection with lazy globals"
        for st in [start, after] do
          let [slot] := st.host.runtime.globals | throwError "cache slot"
          let initialized := match slot.value? with
            | some (.word64 v) => ready && v == n
            | none => !ready
            | _ => false
          unless slot.name == `constant && slot.kind == .uint64 && initialized &&
              st.globals.globals[0]? == some (.i32 (if ready then 1 else 0)) &&
              st.globals.globals[1]? == some (.i64 (if ready then n else 0)) do
            throwError "projection disturbed the initializer"
        let .Success [.i64 read] _ := Wasm.run 128 m init after [] hosts.env
          | throwError "cache after projection"
        unless read == n do throwError "changed constant"

-- Place a scalar on either side of the capture boundary and return
-- each operand in turn. A tag from either row can refine the call result.
open Fir.Wasm in
run_cmd do
  let n : UInt64 := 0xfedcba9876543210
  let general := LCNF.ImpureType.tobject
  let scalar := Value.scalar (.uint64 n)
  let tag := Value.object (.tagged 42)
  for (front, precise) in [(true, false), (false, false), (true, true), (false, true)] do
    let obj := if precise then taggedType else general
    let first := if front then u64Type else obj
    let second := if front then obj else u64Type
    let inputs := if front then #[scalar, tag] else #[tag, scalar]
    let stack : List Wasm.Value := if front then [.i32 85, .i64 n] else [.i64 n, .i32 85]
    for retScalar in [true, false] do
      let ty := if retScalar then u64Type else general
      let result := if retScalar then scalar else tag
      let target := decl `select #[param x first, param y second] ty
        (.code (.return (if retScalar == front then x else y)))
      let actual := if retScalar then AbiKind.uint64 else if precise then .tagged else .tobject
      unless effectiveDeclarationResultKind? target == some actual do
        throwError "mixed result selection"
      for shared in [false, true] do
        let cfg := s!"front={front}, precise={precise}, scalar={retScalar}, shared={shared}"
        let entry := decl `main #[param u first, param p second] ty (.code <|
          .let (letDecl c general (.pap target.name #[.fvar u])) <|
          rcPrefix c (if shared then [(true, 1)] else []) <|
            .let (letDecl r ty (.fvar c #[.fvar p])) <|
            .return r)
        let prog : Fir.LeanIR.ImpureProgram := ⟨#[target, entry]⟩
        unless closureFlowSafeProgram prog do throwError "{cfg} closure flow"
        let fuel := if shared then 9 else 8
        let .outOfFuel _ := runProgram (fuel - 1) rejectExternals prog `main inputs
          | throwError "{cfg} finished early"
        let .done obs := runProgram fuel rejectExternals prog `main inputs
          | throwError "{cfg} source timeout"
        let some old := findCell? obs.heap 0 | throwError "{cfg} parent"
        unless obs.outcome == .returned result && old.live == shared &&
            old.rc == (if shared then 1 else 0) do
          throwError "{cfg} wrong source result or ownership"
        let .ok ordinary := checkUnifiedCompilation prog | throwError "{cfg} compile"
        let .ok filtered := lowerSupportedWithClosureTargets prog #[target.name]
          | throwError "{cfg} filtered"
        let .ok adapted := FirTalos.adapt filtered | throwError "{cfg} adapter"
        let .ok hosts := resolveHosts filtered | throwError "{cfg} hosts"
        for compiled in [ordinary, ⟨filtered, adapted, hosts⟩] do
          let sm := compiled.symbolic
          let .ok () := validateModule sm | throwError "{cfg} validation"
          let m := compiled.target.wasmModule
          let some i := m.findExport "main" | throwError "{cfg} entry"
          let .Success [word, .i64 77] store := Wasm.run 128 m i (initialStore sm m)
              (stack ++ [.i64 77]) compiled.hosts.env | throwError "{cfg} execution or caller stack"
          let .ok header := Header.read store.host.runtime.heap.memory
              (Word32.ofUInt32 (UInt32.ofNat heapBase)) | throwError "{cfg} physical parent"
          unless word == (if retScalar then .i64 n else .i32 85) &&
              header.live == old.live && header.refCount.toNat == old.rc &&
              store.host.failure?.isNone do throwError "{cfg} result or ownership"

end FirBlueprint.Tests.ClosureProjection
