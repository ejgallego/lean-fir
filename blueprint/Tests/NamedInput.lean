import FirBlueprint.Targets.EmbedBase
import FirBlueprint.Targets.WarmPlan
import FirBlueprint.Targets.InputCanonical
import FirBlueprint.Targets.ObjectBoundaryLayout

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos.Concrete
open FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary

/-! The two floating inputs are NaNs with payloads. Compare their actual
bit patterns and the order of the entire operand prefix. -/

run_cmd do
  let ks : List AbiKind := [.erased, .reuseToken, .uint8, .uint16, .uint32, .uint64,
    .float32, .float, .usize, .tagged, .tobject]
  let vs : List Value := [.erased, .reuseToken none, .scalar (.uint8 255),
    .scalar (.uint16 65535), .scalar (.uint32 0x80000000), .scalar (.uint64 0xffffffffffffffff),
    .scalar (.float32Bits 0x7fc00123), .scalar (.float64Bits 0xfff8000000000123),
    .usize 0xfedcba9876543210, .object (.tagged 2147483647), .object (.tagged 0)]
  let words : List Wasm.Value := [.i32 1, .i32 0xffffffff, .i64 0xfedcba9876543210,
    .f64 0xfff8000000000123, .f32 0x7fc00123, .i64 0xffffffffffffffff,
    .i32 0x80000000, .i32 65535, .i32 255, .i32 0, .i32 0]
  let encode := encodeStack? (encodeInput? {})
  unless encode ks vs == some words do throwError "wrong mixed ABI stack"
  unless encode [] [] == some [] do throwError "bad empty input"
  for (kinds, values) in [(ks, vs.tail), (ks.tail, vs), ([.object], [.object (.heap 0)]),
      ([.reuseToken], [.reuseToken (some 0)]), ([.uint32], [.scalar (.float32Bits 0)]),
      ([.uint64], [.usize 0]), ([.object], [.object (.tagged 1)]),
      ([.tobject], [.object (.tagged 2147483648)])] do
    unless (encode kinds values).isNone do throwError "accepted invalid fresh input"

  -- Exercise the independent encoder with a large tag before and after the
  -- mixed row. The arrival order fixes the addresses, the stack reverses it.
  let start := MemoryState.initial
  let large := Value.object (.tagged 18446744073709551615)
  let kinds := .tagged :: ks ++ [.tobject]
  let values := large :: vs ++ [large]
  let suffix : List Wasm.Value := [.i64 83, .i32 29]
  let .some (heap, mixed) := embedRow? start kinds values suffix
    | throwError "mixed promotion failed"
  let expected := Wasm.Value.i32 (UInt32.ofNat (heapBase + 40)) ::
    words ++ [.i32 (UInt32.ofNat heapBase)] ++ suffix
  unless heap.heapCursor == heapBase + 80 && rowBytes values == 80 && mixed == expected do
    throwError "wrong mixed allocation or stack"
  for (k, v) in ([(.object, Value.object (.heap 0)), (.reuseToken, .reuseToken (some 0)),
      (.tobject, .object (.heap 0)), (.uint32, .scalar (.float32Bits 0)), (.object, large)] : List (AbiKind × Value)) do
    unless (embedRow? start (kinds ++ [k]) (values ++ [v]) suffix).isNone do
      throwError "accepted bad final argument"
  unless (embedRow? start kinds (values ++ [large]) suffix).isNone &&
      (embedRow? start (kinds ++ [.tagged]) values suffix).isNone do
    throwError "accepted wrong arity after promotions"

/-! The oracle fixes the raw non-allocating lanes and charges 40 bytes per
large argument. Check every ordered triple, including repeated payloads. -/

run_cmd do
  let cases : List (AbiKind × Value × Option Wasm.Value) := [
    (.erased, .erased, some (.i32 0)),
    (.uint32, .scalar (.uint32 0xffffffff), some (.i32 0xffffffff)),
    (.float, .scalar (.float64Bits 0x7ff8000000000037), some (.f64 0x7ff8000000000037)),
    (.tobject, .object (.tagged 2147483647), some (.i32 0xffffffff)),
    (.tagged, .object (.tagged 2147483648), none),
    (.tobject, .object (.tagged 18446744073709551615), none)]
  let suffix : List Wasm.Value := [.i64 91]
  for a in cases do
    for b in cases do
      for c in cases do
        let row := [a, b, c]
        let values := row.map (·.2.1)
        let some (heap, stack) :=
          embedRow? MemoryState.initial (row.map (·.1)) values suffix
          | throwError "rejected a valid triple"
        let mut cursor := heapBase
        let mut expected := suffix
        for (_, v, raw) in row do
          match raw with
          | some x => expected := x :: expected
          | none =>
            let .object (.tagged n) := v | throwError "bad oracle"
            let some addr := Word32.ofNat? cursor | throwError "bad cursor"
            let .ok x := readTag heap addr | throwError "lost promotion"
            unless n == x do throwError "wrong tag"
            expected := .i32 (UInt32.ofNat cursor) :: expected
            cursor := cursor + 40
        unless cursor == heap.heapCursor && rowBytes values == cursor - heapBase &&
            stack == expected do throwError "wrong triple allocation or stack"

/-! Run the generated projection over persistent promoted tags. A source
tag can have two physical representations in a single reachable heap.
Both must survive the consuming dispatch. -/

run_cmd do
  for paramFlag in [false, true] do
    for binderFlag in [false, true] do
      let s : Shape := ⟨paramFlag, binderFlag⟩
      let label := s!"param={paramFlag}, binder={binderFlag}"
      let .ok compiled := checkUnifiedCompilation s.source | throwError m!"{label} failed"
      let m := compiled.target.wasmModule
      let some idx := m.findExport "main" | throwError m!"{label} no entry"
      let start := initialStore compiled.symbolic m
      for (a, b) in ([(0, 2147483647), (2147483647, 0), (11, 23)] : List (UInt64 × UInt64)) do
        let some inputs := freshInputs? s.source s.caller #[.object (.tagged a), .object (.tagged b)]
          | throwError m!"{label} failed to encode immediate inputs"
        let .Success result _ := Wasm.run 4 m idx start inputs compiled.hosts.env
          | throwError m!"{label} fresh invocation failed"
        unless result == [.i32 (UInt32.ofNat (b.toNat * 2 + 1))] do
          throwError m!"{label} wrong fresh result"
      for b in ([2147483648, 4294967296, 9223372036854775807] : List UInt64) do
        let .ok (first, left) := encodeTagged start.host.runtime.heap b
          | throwError m!"{label} first promotion failed"
        let .ok (second, right) := encodeTagged first b
          | throwError m!"{label} second promotion failed"
        unless left != right do throwError m!"{label} expected two allocations"
        let fresh := initialWitness compiled.symbolic.closureDispatch compiled.symbolic.closureDescriptors
        let once := fresh.promoteTag b left
        let twice := once.promoteTag b right
        unless (encodeRef? fresh (.tagged b)).isNone do throwError m!"{label} unexpected immediate"
        unless encodeRef? once (.tagged b) == some left &&
            encodeRef? twice (.tagged b) == some right do
          throwError m!"{label} expected the first matching promotion"
        let runtime := { start.host.runtime with heap := second }
        let host := { start.host with runtime }
        let warm := { start with host }
        let raw (w : Word32) := Wasm.Value.i32 (UInt32.ofNat w.value)
        let small := Word32.encodeImmediate 11 (by decide)
        for (arg, a, captured, ret) in
            [("first", 11, small, left), ("second", 11, small, right),
             ("both", b, left, right), ("alias", b, right, right)] do
          let caseName := s!"{label} b={b} input={arg}"
          let args : Array Value := #[.object (.tagged a), .object (.tagged b)]
          unless (freshInputs? s.source s.caller args).isNone do
            throwError m!"{caseName} fresh encoder accepted a promoted input"
          let some warmInputs := encodeStack? (encodeInput? twice) [.tobject, .tobject] args.toList
            | throwError m!"{caseName} failed to encode warm inputs"
          let .Success warmResult _ := Wasm.run 4 m idx warm warmInputs compiled.hosts.env
            | throwError m!"{caseName} computed stack failed"
          unless warmResult == [raw right] do throwError m!"{caseName} wrong chosen address"
          let .done obs := runProgram 8 rejectExternals s.source `main args
            | throwError m!"{caseName} source failed"
          unless obs.outcome == .returned (.object (.tagged b)) do
            throwError m!"{caseName} bad source"
          let inputs := [raw ret, raw captured, .i64 83]
          let .OutOfFuel := Wasm.run 3 m idx warm inputs compiled.hosts.env
            | throwError m!"{caseName} expected exhaustion at three"
          let .Success result st := Wasm.run 4 m idx warm inputs compiled.hosts.env
            | throwError m!"{caseName} target failed at four"
          unless result == [raw ret, .i64 83] && st.host.failure?.isNone do
            throwError m!"{caseName} result identity or host failure"
          let heap := st.host.runtime.heap
          unless heap.heapCursor == second.heapCursor + 40 do
            throwError m!"{caseName} unexpected frontier"
          for addr in [left, right] do
            let .ok payload := readTag heap addr | throwError m!"{caseName} lost promotion"
            unless payload == b do throwError m!"{caseName} tag changed"
          let some cell := Word32.ofNat? second.heapCursor | throwError "bad closure address"
          let .error (.deadObject released) := heap.readLiveHeader cell
            | throwError m!"{caseName} expected a released closure"
          unless released == cell do throwError m!"{caseName} wrong released address"
      -- The third component is the cost before the 40-byte closure.
      for (share, a, b, cost, shared) in ([
          (false, 0, 2147483647, 0, false),
          (false, 2147483647, 2147483647, 0, true),
          (false, 2147483648, 0, 40, false),
          (true, 0, 2147483648, 40, false),
          (true, 2147483648, 2147483648, 40, true),
          (false, 2147483648, 2147483648, 80, false),
          (true, 18446744073709551615, 9223372036854775808, 80, false),
          (true, 18446744073709551615, 18446744073709551615, 40, true),
          (false, 18446744073709551615, 18446744073709551615, 80, false)
        ] : List (Bool × UInt64 × UInt64 × Nat × Bool)) do
        let caseName := s!"{label} share={share} a={a} b={b}"
        let .ok (heap, x, y) := Shape.prepareTags start.host.runtime.heap share a b
          | throwError m!"{caseName} failed to prepare"
        unless (x == y) == shared && heap.heapCursor == heapBase + cost &&
            Shape.inputBytes share a b == cost do throwError m!"{caseName} cost or sharing"
        let args : Array Value := #[.object (.tagged a), .object (.tagged b)]
        let .done obs := runProgram 8 rejectExternals s.source `main args
          | throwError m!"{caseName} source failed"
        unless obs.outcome == .returned (.object (.tagged b)) do throwError m!"{caseName} source"
        let ret := Wasm.Value.i32 (UInt32.ofNat y.value)
        let expected := [ret, .i32 (UInt32.ofNat x.value)]
        let (ready, words) ← if share then
            pure (replaceHeap start heap, expected)
          else do
            let some (h, xs) := embedInputs? s.source s.caller args start.host.runtime.heap
              | throwError m!"{caseName} generic embedding failed"
            unless xs == expected && h.heapCursor == heap.heapCursor do
              throwError m!"{caseName} specialized and generic preparation disagree"
            pure (replaceHeap start h, xs)
        let inputs := words ++ [.i64 83]
        let .OutOfFuel := Wasm.run 3 m idx ready inputs compiled.hosts.env
          | throwError m!"{caseName} expected exhaustion at three"
        let .Success result st := Wasm.run 4 m idx ready inputs compiled.hosts.env
          | throwError m!"{caseName} target failed at four"
        let final := st.host.runtime.heap
        unless result == [ret, .i64 83] && st.host.failure?.isNone &&
            final.heapCursor == heapBase + cost + 40 do throwError m!"{caseName} bad return"
        let .ok a' := readTag final x | throwError m!"{caseName} lost capture"
        let .ok b' := readTag final y | throwError m!"{caseName} lost parameter"
        unless a == a' && b == b' do throwError m!"{caseName} payload mismatch"
        let some cell := Word32.ofNat? heap.heapCursor | throwError m!"{caseName} bad address"
        let .error (.deadObject released) := final.readLiveHeader cell
          | throwError m!"{caseName} closure still live"
        unless released == cell do throwError m!"{caseName} wrong released address"
