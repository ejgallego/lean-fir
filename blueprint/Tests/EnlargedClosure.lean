import FirBlueprint.Targets.CheckedReapplyReturn
import FirBlueprint.Targets.CompiledPapRcReturn
import FirBlueprint.Targets.ClosureExportNames
import FirBlueprint.Targets.PapTargets
import Fir.LeanIR.InterpreterExamples
import Fir.Wasm.Emit.ClosureDispatch

/-! Ownership across successive applications of a generated closure. -/

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure Fir.LeanIR.InterpreterExamples
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
open FirTalos.Concrete

namespace EnlargedClosureTest

private def x0 := Value.object (.heap 0)
private def limit := UInt32.size - 1

-- Entry has no older cells. If the argument names the first parent,
-- one owner dies and the remaining count must fit both occurrences.
private theorem first (n : Nat) :
    EnlargedRoom {} n #[.erased] #[x0, x0] ↔
      1 < n ∧ n - 1 + 2 < UInt32.size := by
  simp [EnlargedRoom, x0, retainsLocation]

example : ¬ EnlargedRoom {} 1 #[.erased] #[x0, x0] := by
  rw [first]
  decide +kernel

example : EnlargedRoom {} (limit - 1) #[.erased] #[x0, x0] := by
  rw [first]
  decide +kernel

example : ¬ EnlargedRoom {} limit #[.erased] #[x0, x0] := by
  rw [first]
  decide +kernel

-- The same two occurrences cost nothing after an exclusive take.
-- Conversely a surviving first parent may run out of count capacity.
example : EnlargedCounts {} 1 #[.erased] #[x0, x0] ∧
    ¬ EnlargedLive {} 1 #[.erased] #[x0, x0] := by
  simp [EnlargedCounts, EnlargedLive, x0]

example : EnlargedLive {} limit #[.erased] #[x0, x0] ∧
    ¬ EnlargedCounts {} limit #[.erased] #[x0, x0] := by
  have live : EnlargedLive {} limit #[.erased] #[x0, x0] :=
    ⟨fun _ => by decide +kernel, fun l lt => (Nat.not_lt_zero l lt).elim⟩
  exact ⟨live, fun fits => (by rw [first]; decide +kernel :
    ¬ EnlargedRoom {} limit #[.erased] #[x0, x0]) (enlargedRoom_split.mpr ⟨live, fits⟩)⟩

-- A shared first take retains both copies. The next check sees three.
-- A persistent child is unchanged by the first take.
private def older (rc : Nat) (frozen : Bool) : RuntimeState :=
  { heap := [(0, { object := .boxed u64Type (.scalar (.uint64 7)), rc, persistent := frozen })]
    nextLocation := 1 }

private theorem repeatBound (rc : Nat) (frozen : Bool) :
    EnlargedRoom (older rc frozen) 2 #[x0, .erased, x0] #[x0] ↔
      rc + (if frozen then 1 else 5) < UInt32.size := by
  cases frozen <;>
    simp [EnlargedRoom, older, x0, findCell?, cellAfterTake, retainDemand,
      retainsLocation, List.countP_cons, Nat.add_assoc]

example : EnlargedRoom (older (limit - 5) false) 2 #[x0, .erased, x0] #[x0] := by
  rw [repeatBound]
  decide +kernel

example : ¬ EnlargedRoom (older (limit - 4) false) 2 #[x0, .erased, x0] #[x0] := by
  rw [repeatBound]
  decide +kernel

example : EnlargedRoom (older (limit - 1) true) 2 #[x0, .erased, x0] #[x0] := by
  rw [repeatBound]
  decide +kernel

-- An exclusive first take can release the pointer just supplied.
-- It is safe to transfer the new row, but a shared take would scan it.
example : ReapplyRoom {} 1 1 #[.erased] #[x0] ∧
    ¬ ReapplyRoom {} 1 2 #[.erased] #[x0] := by
  simp [ReapplyRoom, EnlargedLive, EnlargedCounts, x0]

example : ¬ EnlargedRoom {} 1 #[.erased] #[x0] := by
  rw [enlargedRoom_iff_reapply_live (remaining := 1) (by simp)]
  simp [EnlargedLive, x0]

private def released : RuntimeState :=
  { heap := [(0, { object := .boxed u64Type (.scalar (.uint64 7)), rc := 0, live := false })]
    nextLocation := 1 }

-- Moving a dead older cell from the fixed row to the supplied row
-- removes the first scan's obligation, while retaining the second.
example (owners remaining : Nat) :
    ReapplyRoom released owners remaining #[x0] #[.erased] ↔
      owners ≤ 1 ∧ remaining ≤ 1 := by
  simp [ReapplyRoom, EnlargedCounts, EnlargedLive, released, x0, findCell?]

example (owners remaining : Nat) :
    ReapplyRoom released owners remaining #[.erased] #[x0] ↔ remaining ≤ 1 := by
  simp [ReapplyRoom, EnlargedCounts, EnlargedLive, released, x0, findCell?]

-- Even with two exclusive takes, the static count bound charges
-- an older live cell for all occurrences in the enlarged closure.
example : ¬ ReapplyRoom (older limit false) 1 1 #[x0] #[.erased] := by
  simp [ReapplyRoom, EnlargedCounts, older, x0, findCell?, cellAfterTake,
    retainDemand, retainsLocation, limit, UInt32.size]

-- A hand-built call passes the first closure as its own argument.
-- With no extra reference the enlarged closure stores a dead pointer.
-- An exclusive take transfers it. A shared take tries to retain it.
-- With an extra reference both paths return the original live closure.
open Fir.Wasm.Concrete in
run_cmd do
  -- Repeat the self-reference with a live box at location zero.
  -- Reading a constant receiver address would return the box instead.
  let payload : UInt64 := 0xfedcba9876543210
  let box := HeapObject.boxed u64Type (.scalar (.uint64 payload))
  let (occupied, _) := alloc {} box
  for (shared, offset, broad) in
      [false, true].flatMap fun shared => [false, true].flatMap fun offset =>
        [false, true].map fun broad => (shared, offset, broad) do
    let prior : RuntimeState := if offset then occupied else {}
    let loc := prior.nextLocation
    let ty := if broad then LCNF.ImpureType.tobject else objType
    let kind := if broad then AbiKind.tobject else .object
    let d := decl `project #[param x LCNF.ImpureType.void, param y ty,
      param z u64Type] ty (.code (.return y))
    let base := letDecl c ty (.pap `project #[.erased])
    let grow := letDecl j ty (.fvar c #[.fvar c])
    let finish := letDecl r ty (.fvar j #[.fvar u])
    -- Force dispatch before main so filtering relocates the real target.
    let unused := decl `unused d.params ty (.code (.return y))
    let echo := decl `echo #[param x ty] ty (.code (.return x))
    let seed := letDecl c ty (.pap `echo #[])
    let probe := decl `dispatch #[param u u64Type] ty
      (.code (.let seed (.let grow (.return j))))
    for (finalUse, scheduled) in [(none, false), (some false, false), (some true, false),
        (some false, true), (some true, true)] do
      -- Include the exact guarded prefixes used by the block proof.
      let firstSteps := [(true, 2), (false, if shared then 1 else 2)]
      let lastSteps := [(true, 3), (false, if finalUse == some true then 2 else 3)]
      let call := LCNF.Code.let finish (.return r)
      let next : LCNF.Code .impure := match finalUse with
        | none => .return j
        | some keep => if scheduled then rcPrefix j lastSteps call
            else if keep then .inc j 1 false false call else call
      let tail := LCNF.Code.let grow next
      let enter := if scheduled then rcPrefix c firstSteps tail
        else if shared then LCNF.Code.inc c 1 false false tail else tail
      let main := decl `main #[param u u64Type] ty (.code (.let base enter))
      let prog : Fir.LeanIR.ImpureProgram :=
        if scheduled then ⟨#[unused, d, echo, probe, main]⟩ else ⟨#[d, main]⟩
      unless closureFlowSafeProgram prog && (FirBlueprint.Targets.UnifiedFragment.checkUnifiedCompilation prog).isOk do
        throwError "checked self-application"
      let execute := fun fuel => runProgram fuel rejectExternals prog `main #[.scalar (.uint64 7)] prior
      let .done obs := execute 25 | throwError "source timeout"
      let some parent := findCell? obs.heap loc | throwError "first closure"
      let some child := findCell? obs.heap (loc + 1) | throwError "enlarged closure"
      let blocked := !shared && finalUse == some true
      if scheduled then
        unless rcBalance 1 firstSteps == some (if shared then 2 else 1) &&
            rcBalance 1 lastSteps == some (if finalUse == some true then 2 else 1) do
          throwError "self-application count balance"
        unless blocked do
          let threshold := 11 + firstSteps.length + lastSteps.length
          let .outOfFuel saved := execute (threshold - 1) | throwError "early self-application"
          let .done resumed := run 1 rejectExternals saved | throwError "final transition"
          let .done exactRun := execute threshold | throwError "self-application cutoff"
          unless obs == resumed && obs == exactRun do throwError "self-application result changed"
      let expected := if blocked then Outcome.fault (.deadObject loc)
        else .returned (.object (.heap (if finalUse.isNone then loc + 1 else loc)))
      let firstRC : Nat := if shared then (if finalUse == some true then 2 else 1) else 0
      let secondRC : Nat := if blocked then 2 else if finalUse == some false then 0 else 1
      unless obs.outcome == expected && parent.rc == firstRC && parent.live == shared &&
          child.rc == secondRC && child.live == (secondRC != 0) &&
          child.object == .closure `project 3 #[.erased, .object (.heap loc)] do
        throwError "unexpected source result at {shared}/{repr finalUse}"
      if offset then
        let some saved := findCell? obs.heap 0 | throwError "lost older box in source"
        unless saved.live && saved.rc == 1 && saved.object == box do
          throwError "changed older box in source"
      let .ok full := lowerSupported prog | throwError "full"
      let .ok early := lowerSupportedWithClosureTargets prog (targets prog) | throwError "early"
      let .ok (late, _) := Emit.ClosureDispatch.pruneClosedProgram prog full | throwError "late"
      let .ok ordinary := closureTargetId full.closureDispatch `project | throwError "target"
      let .ok filtered := closureTargetId early.closureDispatch `project | throwError "target"
      unless (!scheduled || ordinary != filtered) && late.closureDispatch == full.closureDispatch do
        throwError "expected a relocated target only under early filtering"
      for sm in [full, early, late] do
        let .ok () := validateModule sm | throwError "validation"
        let .ok adapted := FirTalos.adapt sm | throwError "adapter"
        let .ok hosts := resolveHosts sm | throwError "hosts"
        let m := adapted.wasmModule
        let some index := m.findExport "main" | throwError "no main"
        let init := initialStore sm m
        let (init, olderBox) ← if offset then do
            let .ok (heap, ptr) := boxScalar init.host.runtime.heap (.uint64 payload)
              | throwError "box before self-application"
            pure (replaceHeap init heap, some ptr)
          else pure (init, none)
        let start := init.host.runtime.heap.heapCursor
        let some first := Word32.ofNat? start | throwError "first address"
        let some second := Word32.ofNat? (start + (ClosureLayout.ofCaptures #[.erased]).allocationBytes)
          | throwError "second address"
        let result := Wasm.run 256 m index init [.i64 7, .i64 99] hosts.env
        let (st, returned) ← if blocked then do
            let .Trap st _ := result | throwError "shared take missed dead object"
            unless st.host.failure? == some (.runtime (.source (.address (.deadObject first)))) do
              throwError "wrong host fault"
            pure (st, [])
          else do
            let .Success [.i32 bits, .i64 99] st := result | throwError "export or caller stack"
            let addr := if finalUse.isNone then second else first
            unless st.host.failure?.isNone && Word32.ofUInt32 bits == addr do
              throwError "wrong returned closure"
            pure (st, [Wasm.Value.i32 bits])
        let heap := st.host.runtime.heap
        if let some ptr := olderBox then
          let .ok hdr := heap.readLiveHeader ptr | throwError "lost older box in host"
          let .ok (.uint64 n) := readBoxedScalar heap .uint64 ptr | throwError "changed box type"
          unless ptr != first && hdr.refCount.toNat == 1 && n == payload do
            throwError "changed older box in host"
        for (ptr, rc) in [(first, firstRC), (second, secondRC)] do
          match heap.readLiveHeader ptr with
          | .ok h => unless h.kind == .closure && rc != 0 && h.refCount.toNat == rc do
              throwError "closure count"
          | .error (.deadObject _) => unless rc == 0 do throwError "lost closure"
          | _ => throwError "invalid pointer"
        unless blocked do
          -- Exercise the next matcher on the actual word even on the
          -- path that exports the enlarged closure before another call.
          let consumed ← if finalUse.isNone then do
              let .Return [.i32 1] next := closureMatchesStep `project 3 2 st returned
                | throwError "follow-up match"
              pure next
            else pure st
          let some snap := consumed.host.closureApplication? | throwError "snapshot"
          let #[.word32 zero, .word32 saved] := snap.captures | throwError "snapshot lanes"
          unless snap.object == second && snap.function == `project && snap.arity == 3 &&
              snap.captureKinds == #[.erased, kind] &&
              zero == Word32.zero && saved == first do
            throwError "wrong enlarged application or payload"

-- Equal payloads make the pointer observations essential. The first
-- box occurs twice in the first row and again in the second row. An
-- unused earlier callback moves the target id under filtered lowering.
open Fir.Wasm.Concrete in
run_cmd do
  let b : FVarId := ⟨`b⟩
  let v : FVarId := ⟨`v⟩
  let w : FVarId := ⟨`w⟩
  let callback := #[param x objType, param s LCNF.ImpureType.void, param y objType,
    param v objType, param w objType, param z objType]
  let unused := decl `unused callback objType (.code (.return w))
  let fixed : Array AbiKind := #[.object, .erased, .object]
  let extended := fixed ++ #[.object, .object]
  let pap := letDecl c objType (.pap `project #[.fvar p, .erased, .fvar p])
  let grow := letDecl j objType (.fvar c #[.fvar b, .fvar p])
  let finish := letDecl r objType (.fvar j #[.fvar u])
  -- Put a matching call before the allocation so that the first-use
  -- table sees the unused candidate before the real target.
  let probe := decl `dispatch #[param j objType, param u objType] objType
    (.code (.let finish (.return r)))
  -- Calling an unknown parameter is outside the static flow check.
  -- A local PAP supplies a known receiver while still forcing an early
  -- dispatch before main. Its callback is different from the real one.
  let echo := decl `echo #[param x objType] objType (.code (.return x))
  let seed := letDecl j objType (.pap `echo #[])
  let seeded := decl `dispatch #[param u objType] objType
    (.code (.let seed (.let finish (.return r))))
  let payload := (18446744073709551615 : UInt64)
  let box := HeapObject.boxed u64Type (.scalar (.uint64 payload))
  let (rt, a0) := alloc {} box
  let (rt, b0) := alloc rt box
  let (rt, d0) := alloc rt box
  let a := Value.object a0
  let other := Value.object b0
  let last := Value.object d0
  -- Exercise both unguarded increments and the exact guarded
  -- increments and decrements generated by rcPrefix. A shared
  -- parent can retain more than one owner after the call.
  for id in [x, v, z] do
    let d := decl `project callback objType (.code (.return id))
    -- In the prepared cases the named entry begins with the PAP itself.
    -- Give the first box its two extra owners before invoking the export.
    for (firstShared, scheduled, prepared) in
        [(false, false, false), (true, false, false), (false, true, false),
         (true, true, false), (false, true, true), (true, true, true)] do
      for secondShared in [false, true] do
        let firstSteps := [(true, 3), (false, if firstShared then 1 else 3)]
        let secondSteps := [(true, 4), (false, if secondShared then 1 else 4)]
        let keptFirst : Nat := if firstShared then (if scheduled then 2 else 1) else 0
        let keptSecond : Nat := if secondShared then (if scheduled then 3 else 1) else 0
        if scheduled then
          unless rcBalance 1 firstSteps == some (keptFirst + 1) &&
              rcBalance 1 secondSteps == some (keptSecond + 1) do
            throwError "unexpected schedule balance"
        let endCall := LCNF.Code.let finish (.return r)
        let after := if scheduled then rcPrefix j secondSteps endCall
          else if secondShared then LCNF.Code.inc j 1 false false endCall else endCall
        let call := LCNF.Code.let grow after
        let before := if scheduled then rcPrefix c firstSteps call
          else if firstShared then LCNF.Code.inc c 1 false false call else call
        let edits := if scheduled then firstSteps.length + secondSteps.length
          else keptFirst + keptSecond
        let body := LCNF.Code.let pap before
        let main := decl `main #[param p objType, param b objType, param u objType] objType
          (.code (if prepared then body else .inc p 2 true false body))
        let dynamic : Fir.LeanIR.ImpureProgram := ⟨#[unused, d, probe, main]⟩
        let known : Fir.LeanIR.ImpureProgram := ⟨#[unused, d, echo, seeded, main]⟩
        if closureFlowSafeProgram dynamic || !closureFlowSafeProgram known then
          throwError "expected only the known receiver to pass closure flow"
        let prog := if prepared then known else dynamic
        let .ok full := lowerSupported prog | throwError "ordinary lowering"
        let .ok early := lowerSupportedWithClosureTargets prog (targets prog)
          | throwError "filtered lowering"
        let .ok ordinary := closureTargetId full.closureDispatch `project | throwError "target"
        let .ok filtered := closureTargetId early.closureDispatch `project | throwError "target"
        unless ordinary != filtered do throwError "target not relocated"
        for sm in [full, early] do
          let .ok () := validateModule sm | throwError "validation"
          let .ok adapted := FirTalos.adapt sm | throwError "adapter"
          let .ok hosts := resolveHosts sm | throwError "hosts"
          let m := adapted.wasmModule
          let some index := m.findExport "main" | throwError "entry"
          -- Resolve the three destinations in the actual generated caller
          -- and check the corresponding writes after numeric adaptation.
          let some sf := sm.functions[index - sm.imports.size]? | throwError "caller"
          let some fn := m.funcs[index - m.imports.length]? | throwError "adapted caller"
          unless sf.name == `main do throwError "wrong caller"
          let bindings := FirTalos.Correctness.functionBindings sf
          for (dest, pos) in [(c, 3), (j, 4), (r, 5)] do
            unless findLocalKind? bindings dest == some .object &&
                FirTalos.findFVar? bindings dest == some pos do
              throwError "caller slot {pos}"
            unless fn.body.any (fun | .localSet i => i == pos | _ => false) do
              throwError "missing result write {pos}"
          let init := initialStore sm m
          let .ok (heap, pa) := boxScalar init.host.runtime.heap (.uint64 payload)
            | throwError "first box"
          let .ok (heap, pb) := boxScalar heap (.uint64 payload) | throwError "second box"
          let .ok (heap, pd) := boxScalar heap (.uint64 payload) | throwError "third box"
          let some first := Word32.ofNat? heap.heapCursor | throwError "first address"
          let some second := Word32.ofNat?
              (heap.heapCursor + (ClosureLayout.ofCaptures fixed).allocationBytes)
            | throwError "second address"
          for frozen in [false, true] do
            let initial := if frozen then rt.markPersistent a else rt
            let .ok input := (if frozen then markPersistent heap pa else .ok heap)
              | throwError "persistent argument"
            let start := replaceHeap init input
            let (initial, start) ← if prepared then do
                let .ok ready := incValue initial a 2 true | throwError "source input"
                let .Return [] store := incrementStep 2 true start [.i32 pa.value.toUInt32]
                  | throwError "host input"
                let .ok header := store.host.runtime.heap.readLiveHeader pa
                  | throwError "prepared input"
                unless store.host.failure?.isNone && header.refCount.toNat == (if frozen then 0 else 3) do
                  throwError "prepared count"
                pure (ready, store)
              else pure (initial, start)
            -- Two calls, invocation, return and observation cost 11. Only
            -- the original cases execute an extra increment inside main.
            let threshold := edits + if prepared then 11 else 12
            let run := fun n => runProgram n rejectExternals prog `main #[a, other, last] initial
            let .outOfFuel _ := run (threshold - 1) | throwError "source finished early"
            let .done obs := run threshold | throwError "source timeout"
            let expected := if id == x then a else if id == v then other else last
            let answer := if id == x then pa else if id == v then pb else pd
            unless obs.outcome == .returned expected do throwError "source projection"
            let stack := [Wasm.Value.i32 pd.value.toUInt32, .i32 pb.value.toUInt32,
              .i32 pa.value.toUInt32, .i64 99]
            -- The proof budgets every live occurrence, even for a
            -- second call that transfers its row. Reach the maximum
            -- count exactly at the first take using real increments.
            if prepared && !frozen && id == z then
              let fill := limit - 3 - (if firstShared then 2 else 0)
              let .ok crowded := incValue initial a fill true | throwError "crowded source box"
              let .Return [] refilled := incrementStep fill true start [.i32 pa.value.toUInt32]
                | throwError "crowded host box"
              let .done high := runProgram threshold rejectExternals prog `main
                #[a, other, last] crowded | throwError "crowded timeout"
              let some src := findCell? high.heap 0 | throwError "lost source box"
              unless high.outcome == .returned last && src.rc == limit + (if secondShared then 3 else 0) do
                throwError "wrong unbounded count"
              let runHigh := Wasm.run 512 m index refilled stack hosts.env
              if secondShared then
                let .Trap failed _ := runHigh | throwError "missing overflow"
                unless failed.host.failure? ==
                    some (.runtime (.target (.memory (.headerValueOverflow "reference count" UInt32.size)))) do
                  throwError "wrong count fault"
              else
                let .Success [.i32 got, .i64 99] done := runHigh | throwError "exclusive transfer"
                let .ok header := done.host.runtime.heap.readLiveHeader pa | throwError "lost box"
                unless done.host.failure?.isNone && got == pd.value.toUInt32 &&
                    header.refCount.toNat == limit do
                  throwError "exclusive transfer changed the full count"
            let .Success [.i32 value, .i64 99] st := Wasm.run 512 m index start stack hosts.env
              | throwError "host execution or caller suffix"
            unless st.host.failure?.isNone && value == answer.value.toUInt32 do
              throwError "wrong projection"
            let some snap := st.host.closureApplication? | throwError "snapshot"
            let #[.word32 left, .word32 zero, .word32 right, .word32 mid, .word32 repeatA] :=
              snap.captures | throwError "capture lanes"
            unless snap.object == second && snap.function == `project && snap.arity == 6 &&
                snap.captureKinds == extended && left == pa && zero == Word32.zero &&
                right == pa && mid == pb && repeatA == pa && pa != pb && pb != pd && pa != pd do
              throwError "wrong snapshot"
            let out := st.host.runtime.heap
            let countA : Nat := if frozen then 0 else
              3 + (if firstShared then 2 else 0) + (if secondShared then 3 else 0)
            let countB : Nat := if secondShared then 2 else 1
            for (l, ptr, rc, persistent) in
                [(0, pa, countA, frozen), (1, pb, countB, false), (2, pd, 1, false)] do
              let some child := findCell? obs.heap l | throwError "source child"
              let .ok hdr := out.readLiveHeader ptr | throwError "host child"
              let .ok (.uint64 n) := readBoxedScalar out .uint64 ptr | throwError "payload"
              unless child.live && child.persistent == persistent && child.rc == rc && n == payload &&
                  hdr.refCount.toNat == rc && hdr.persistent == persistent do
                throwError "box ownership at {l} with shared={firstShared}/{secondShared}, persistent={frozen}"
            for (l, ptr, kept, kinds, row) in
                [(3, first, keptFirst, fixed, #[a, .erased, a]),
                 (4, second, keptSecond, extended, #[a, .erased, a, other, a])] do
              let some child := findCell? obs.heap l | throwError "source closure"
              let live := kept != 0
              unless child.live == live && child.rc == kept &&
                  child.object == .closure `project 6 row do throwError "source closure {l}"
              match out.readLiveHeader ptr with
              | .ok hdr =>
                unless live && hdr.kind == .closure && hdr.refCount.toNat == kept &&
                    ClosureDispatchTable.lookup? sm.closureDispatch hdr.aux0 == some `project &&
                    st.host.closureDescriptors.lookup? hdr.aux3 == some kinds do
                  throwError "host closure {l}"
              | .error (.deadObject _) => if live then throwError "lost closure {l}"
              | _ => throwError "invalid closure pointer"

-- Both schedules have net change zero. Releasing the second parent
-- first invalidates the address before the increment can use it.
open Fir.Wasm.Concrete in
run_cmd do
  let target := decl `select #[param x LCNF.ImpureType.void,
    param y u64Type, param z u64Type] u64Type (.code (.return y))
  let pap := letDecl c objType (.pap `select #[.erased])
  let grow := letDecl j objType (.fvar c #[.fvar u])
  let call := letDecl r u64Type (.fvar j #[.fvar p])
  let n : UInt64 := 18446744073709551615
  for releaseFirst in [false, true] do
    let edits := [(!releaseFirst, 1), (releaseFirst, 1)]
    unless rcBalance 1 edits == (if releaseFirst then none else some 1) do
      throwError "early release check"
    let body := rcPrefix j edits (.let call (.return r))
    let main := decl `main #[param u u64Type, param p u64Type] u64Type
      (.code (.let pap (.let grow body)))
    let prog : Fir.LeanIR.ImpureProgram := ⟨#[target, main]⟩
    let .done obs := runProgram 16 rejectExternals prog `main
        #[.scalar (.uint64 n), .scalar (.uint64 9)] | throwError "source timeout"
    let expected := if releaseFirst then Outcome.fault (.deadObject 1)
      else .returned (.scalar (.uint64 n))
    unless obs.outcome == expected do throwError "unexpected source outcome {repr obs.outcome}"
    let .ok full := lowerSupported prog | throwError "ordinary lowering"
    let .ok early := lowerSupportedWithClosureTargets prog (targets prog)
      | throwError "filtered lowering"
    for sm in [full, early] do
      let .ok () := validateModule sm | throwError "validation"
      let .ok adapted := FirTalos.adapt sm | throwError "adapter"
      let .ok hosts := resolveHosts sm | throwError "hosts"
      let m := adapted.wasmModule
      let some index := m.findExport "main" | throwError "entry"
      let init := initialStore sm m
      let some second := Word32.ofNat?
          (init.host.runtime.heap.heapCursor + (ClosureLayout.ofCaptures #[.erased]).allocationBytes)
        | throwError "address"
      let result := Wasm.run 256 m index init [.i64 9, .i64 n, .i64 99] hosts.env
      if releaseFirst then
        let .Trap st _ := result | throwError "released closure was reused"
        unless st.host.failure? == some (.runtime (.source (.address (.deadObject second)))) do
          throwError "wrong release fault"
      else
        let .Success [.i64 value, .i64 99] st := result | throwError "call or caller stack"
        let some snap := st.host.closureApplication? | throwError "snapshot"
        unless st.host.failure?.isNone && value == n && snap.object == second &&
            snap.function == `select && snap.captureKinds == #[.erased, .uint64] do
          throwError "wrong scalar result or descriptor"

-- The second call captures the first closure, even if it was released.
-- Only the shared third take retains its captures. The exclusive take
-- transfers the dead pointer untouched. Use a nonzero allocation frontier
-- and observe each descriptor, the full scalar lanes and the caller suffix.
open Fir.Wasm.Concrete in
run_cmd do
  let last : FVarId := ⟨`last⟩
  let decls := #[param x LCNF.ImpureType.void, param y u64Type, param z objType,
    param s u64Type, param p objType]
  let d := decl `keep decls objType (.code (.return p))
  let base := letDecl c objType (.pap `keep #[.erased])
  let grow := letDecl j objType (.fvar c #[.fvar u])
  let again := letDecl r objType (.fvar j #[.fvar c])
  let finish := letDecl last objType (.fvar r #[.fvar p])
  let n : UInt64 := 0xf23456789abcdef0
  let other : UInt64 := 0x80000000deadbeef
  let (prior, _) := alloc {} (.boxed u64Type (.scalar (.uint64 7)))
  let args := #[Value.scalar (.uint64 n), .scalar (.uint64 other)]
  let layouts : Array (Array AbiKind) := #[#[.erased], #[.erased, .uint64],
    #[.erased, .uint64, .object], #[.erased, .uint64, .object, .uint64]]
  for kept in [false, true] do
    for shared in [false, true] do
      let call := LCNF.Code.let finish (.return last)
      let tail := LCNF.Code.let again (if shared then .inc r 1 false false call else call)
      let first := LCNF.Code.let grow (.inc j 1 false false tail)
      let body := LCNF.Code.let base (if kept then .inc c 1 false false first else first)
      let main := decl `main #[param u u64Type, param p u64Type] objType (.code body)
      let prog : Fir.LeanIR.ImpureProgram := ⟨#[d, main]⟩
      let blocked := !kept && shared
      let fuel := 14 + kept.toNat + shared.toNat - (if blocked then 3 else 0)
      let .done obs := runProgram fuel rejectExternals prog `main args prior
        | throwError "short source budget {kept}/{shared}"
      let expected := if blocked then Outcome.fault (.deadObject 1)
        else .returned (.object (.heap 4))
      unless obs.outcome == expected do throwError "third take {repr obs.outcome}"
      unless blocked do
        let some final := findCell? obs.heap 4 | throwError "missing source result"
        unless final.object == .closure `keep 5
            #[.erased, .scalar (.uint64 n), .object (.heap 1), .scalar (.uint64 other)] do
          throwError "wrong source capture order"
      for spent in [:fuel] do
        let .outOfFuel saved := runProgram spent rejectExternals prog `main args prior
          | throwError "early finish at {spent}/{fuel} for {kept}/{shared}"
        let .done resumed := run (fuel - spent) rejectExternals saved
          | throwError "resume at {spent}"
        unless resumed == obs do throwError "changed observation after resuming"
      let .ok full := lowerSupported prog | throwError "full chain"
      let .ok early := lowerSupportedWithClosureTargets prog (targets prog) | throwError "filtered chain"
      for sm in [full, early] do
        let .ok () := validateModule sm | throwError "validation"
        let .ok adapted := FirTalos.adapt sm | throwError "adapter"
        let .ok hosts := resolveHosts sm | throwError "hosts"
        let m := adapted.wasmModule
        let some index := m.findExport "main" | throwError "no main"
        let initial := initialStore sm m
        let .ok (heap, old) := boxScalar initial.host.runtime.heap (.uint64 7)
          | throwError "earlier box"
        let start := replaceHeap initial heap
        let mut offset := heap.heapCursor
        let mut addresses := #[]
        for row in layouts do
          let some ptr := Word32.ofNat? offset | throwError "chain address"
          addresses := addresses.push ptr
          offset := offset + (ClosureLayout.ofCaptures row).allocationBytes
        let #[original, _, _, result] := addresses | throwError "addresses"
        let execution := Wasm.run 512 m index start [.i64 other, .i64 n, .i64 99] hosts.env
        if blocked then
          let .Trap st _ := execution | throwError "retained released grandparent"
          unless st.host.failure? == some (.runtime (.source (.address (.deadObject original)))) do
            throwError "wrong grandparent fault"
        else
          let .Success [.i32 bits, .i64 99] st := execution | throwError "wrong chain stack"
          let out := st.host.runtime.heap
          let .ok earlier := out.readLiveHeader old | throwError "earlier object"
          unless st.host.failure?.isNone && Word32.ofUInt32 bits == result &&
              out.heapCursor == offset && earlier.refCount.toNat == 1 do
            throwError "wrong enlarged result"
          let counts := #[if kept then 1 + shared.toNat else 0, 1, shared.toNat, 1]
          for i in [:4] do
            let some cell := findCell? obs.heap (i+1) | throwError "missing parent"
            let some rc := counts[i]? | throwError "count"
            let some ptr := addresses[i]? | throwError "address"
            unless cell.rc == rc && cell.live == (rc != 0) do throwError "source owner {i}"
            match out.readLiveHeader ptr with
            | .ok h =>
              unless rc != 0 && h.kind == .closure && h.refCount.toNat == rc &&
                  ClosureDispatchTable.lookup? sm.closureDispatch h.aux0 == some `keep &&
                  st.host.closureDescriptors.lookup? h.aux3 == layouts[i]? do
                throwError "wrong descriptor or owners at {i}"
            | .error (.deadObject _) => unless rc == 0 do throwError "lost parent"
            | _ => throwError "bad header"
          let .Return [.i32 1] matched := closureMatchesStep `keep 5 4 st [.i32 bits]
            | throwError "cannot consume final closure"
          let some snap := matched.host.closureApplication? | throwError "missing snapshot"
          let #[.word32 zero, .word64 a, .word32 ptr, .word64 b] := snap.captures
            | throwError "wrong final lanes"
          unless snap.object == result && some snap.captureKinds == layouts[3]? &&
              zero == Word32.zero && a == n && ptr == original && b == other do
            throwError "wrong grandparent or scalar payload"

end EnlargedClosureTest

-- Apply the checked entry theorem to the same mixed inputs under
-- both ownership schedules. Exclusive calls return the released
-- address. Shared calls leave the first parent with two owners.
namespace ReapplyTest

open Fir.Wasm.Concrete FirTalos FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.ClosureExportNames

attribute [local cbv_eval] projectPrinted mainPrinted
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

private def ty := LCNF.ImpureType.tobject
private def project := decl `project #[param x LCNF.ImpureType.void, param y ty,
  param z u64Type] ty (.code (.return y))
private def pap := letDecl c ty (.pap `project #[.erased])
private def grow := letDecl j ty (.fvar c #[.fvar c])
private def finish := letDecl r ty (.fvar j #[.fvar u])
private def incs (keep : Bool) : List (Bool × Nat) :=
  if keep then [(true, 2), (false, 1)] else []
private def body (keep : Bool) := LCNF.Code.let pap (rcPrefix c (incs keep) (.let grow
  (rcPrefix j (incs keep) (.let finish (.return r)))))
private def entry (keep : Bool) := decl `main #[param u u64Type] ty (.code (body keep))
private def prog (keep : Bool) : Fir.LeanIR.ImpureProgram := ⟨#[project, entry keep]⟩

private theorem initial_row (keep) :
    CallRowFits (prog keep) (entry keep) project c #[.uint64] #[.erased] #[.fvar c] := by
  constructor
  · intro pair member _
    change pair ∈ [(param x LCNF.ImpureType.void, .erased)] at member
    simp at member
    subst pair
    rfl
  · intro params row paramsEq rowEq
    have p : params = #[.erased, .tobject, .uint64] :=
      Option.some.inj (paramsEq.symm.trans (by cases keep <;> cbv))
    have r : row = #[.tobject] := Option.some.inj (rowEq.symm.trans (by cbv))
    subst params row
    refine ⟨?_, by decide +kernel⟩
    intro fields fieldsEq
    have f : fields = #[.erased] := Option.some.inj (fieldsEq.symm.trans (by cbv))
    subst fields
    exact (kindsRefine_iff_no_argument_gap (by decide +kernel)).mp (by decide +kernel)

private theorem final_row (keep) :
    RowFitsAt (prog keep) project
      (insertLocal (insertLocal (semanticParameterLocalKinds (entry keep).params.toList
        #[AbiKind.uint64].toList) c .tobject) j .tobject) 2 #[.fvar u] := by
  intro params row paramsEq rowEq
  have p : params = #[.erased, .tobject, .uint64] :=
    Option.some.inj (paramsEq.symm.trans (by cases keep <;> cbv))
  have r : row = #[.uint64] := Option.some.inj (rowEq.symm.trans (by cbv))
  subst params row
  decide +kernel

private theorem either_parent_export (keep : Bool) :
    ∃ compiled, checkUnifiedCompilation (prog keep) = .ok compiled ∧
    ∀ (provider : ConcreteExternalImpl) (n : UInt64),
      ∃ final next word,
        findCell? final.heap 0 =
          some { semanticClosureCell `project 3 #[.erased] with
            rc := if keep then 2 else 0, live := keep } ∧
        findCell? final.heap 1 =
          some { semanticClosureCell `project 3 #[.erased, .object (.heap 0)] with
            rc := if keep then 1 else 0, live := keep } ∧
        (∀ externals fuel obs, runProgram fuel externals (prog keep) `main #[.scalar (.uint64 n)] =
          .done obs ↔ (if keep then 15 else 11) ≤ fuel ∧ obs = ReturnedObservation final (.object (.heap 0))) ∧
        (∀ tail, ConcreteExportTerminatesWith compiled.hosts.env compiled.target.wasmModule
          "main" (initialStore compiled.symbolic compiled.target.wasmModule provider)
          (.i64 n :: tail) (ExactReturnPost next word tail)) ∧
        ∀ tail, ConcreteExportTerminatesWith compiled.hosts.env compiled.target.wasmModule
          "main" (initialStore compiled.symbolic compiled.target.wasmModule provider)
          (.i64 n :: tail) (RefinedReturnPost final (.object (.heap 0)) .tobject tail) := by
  have ok : (match checkUnifiedCompilation (prog keep) with
    | .ok result => decide (result.symbolic.imports.size ≤ UInt32.size)
    | .error _ => false) = true := by cases keep <;> cbv
  cases checked : checkUnifiedCompilation (prog keep) with
  | error _ => rw [checked] at ok; contradiction
  | ok compiled =>
    rw [checked] at ok
    have imports : compiled.symbolic.imports.size ≤ UInt32.size := of_decide_eq_true ok
    refine ⟨compiled, rfl, ?_⟩
    intro provider n
    obtain ⟨_, env, captures, values, lastValues, bound, _, fixed, added, read,
      value, final, next, _, word, selected, _, second, first, _, _, _, threshold, _, run, refined⟩ :=
      checked_reapply_return (provider := provider) (reserve := 0)
        (entry := entry keep) (target := project) (pap := pap) (decl := grow) (last := finish)
        (steps := incs keep) (later := incs keep)
        (owners := if keep then 2 else 1) (remaining := if keep then 2 else 1)
        (entryKind := .tobject) (callKind := .tobject) (lastKind := .tobject)
        (fixed := #[.erased]) (args := #[.fvar c]) (lastArgs := #[.fvar u])
        (id := y) (inputKinds := #[.uint64])
        (actuals := #[.scalar (.uint64 n)]) (inputs := [.i64 n])
        checked (by cases keep <;> decide +kernel)
        rfl rfl rfl rfl rfl rfl rfl rfl (.inr rfl) rfl (fun _ => rfl) rfl rfl
        ⟨.tobject, rfl, rfl⟩ rfl rfl (initial_row keep) (final_row keep)
        (by decide +kernel) (by cases keep <;> cbv) rfl (.cons (.word64 .uint64) .nil)
        (by cases keep <;> rfl) (by cases keep <;> rfl)
        (by unfold ReapplyEntryBudget; cases keep <;> decide +kernel)
        (by decide +kernel) imports (by decide +kernel)
    have envEq : env = [(u, .scalar (.uint64 n))] :=
      Except.ok.inj (bound.symm.trans (by cbv))
    subst env
    have fixedEq : captures = #[.erased] := Except.ok.inj (fixed.symm.trans (by cbv))
    have addedEq : values = #[.object (.heap 0)] := Except.ok.inj (added.symm.trans (by cbv))
    have lastEq : lastValues = #[.scalar (.uint64 n)] := Except.ok.inj (read.symm.trans (by cbv))
    subst captures values lastValues
    have chosen : value = .object (.heap 0) := by
      obtain ⟨i, p, hp, hy, hv⟩ := selected.position
      have h : i < 3 := (Array.getElem?_eq_some_iff.mp hp).choose
      have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases cases with rfl | rfl | rfl
      · have : p = param x LCNF.ImpureType.void := (Option.some.inj hp).symm
        subst p
        exact ((by decide +kernel : x.name ≠ y.name) (congrArg FVarId.name hy)).elim
      · exact (Option.some.inj hv).symm
      · have : p = param z u64Type := (Option.some.inj hp).symm
        subst p
        exact ((by decide +kernel : z.name ≠ y.name) (congrArg FVarId.name hy)).elim
    subst value
    refine ⟨final, next, word, ?_, ?_, ?_, ?_, ?_⟩
    · cases keep <;> exact first
    · cases keep <;> exact second
    · cases keep <;> exact threshold
    · rw [← mainPrinted]
      exact run
    · rw [← mainPrinted]
      exact fun tail => (refined tail).mpr (by simp)

end ReapplyTest
