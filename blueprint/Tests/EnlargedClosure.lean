import FirBlueprint.Targets.CompiledPapRcReturn
import FirBlueprint.Targets.PapTargets
import Fir.LeanIR.InterpreterExamples

/-! Ownership across two applications of a generated closure. -/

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

-- A hand-built call passes the first closure as its own argument.
-- With no extra reference the enlarged closure stores a dead pointer.
-- An exclusive take transfers it. A shared take tries to retain it.
-- With an extra reference both paths return the original live closure.
open Fir.Wasm.Concrete in
run_cmd do
  let d := decl `project #[param x LCNF.ImpureType.void, param y objType,
    param z u64Type] objType (.code (.return y))
  let base := letDecl c objType (.pap `project #[.erased])
  let grow := letDecl j objType (.fvar c #[.fvar c])
  let finish := letDecl r objType (.fvar j #[.fvar u])
  for shared in [false, true] do
    for finalUse in [none, some false, some true] do
      let call := LCNF.Code.let finish (.return r)
      let next : LCNF.Code .impure := match finalUse with
        | none => .return j
        | some false => call
        | some true => .inc j 1 false false call
      let tail := LCNF.Code.let grow next
      let enter := if shared then LCNF.Code.inc c 1 false false tail else tail
      let main := decl `main #[param u u64Type] objType (.code (.let base enter))
      let prog : Fir.LeanIR.ImpureProgram := ⟨#[d, main]⟩
      let .done obs := runProgram 25 rejectExternals prog `main #[.scalar (.uint64 7)]
        | throwError "source timeout"
      let some parent := findCell? obs.heap 0 | throwError "first closure"
      let some child := findCell? obs.heap 1 | throwError "enlarged closure"
      let blocked := !shared && finalUse == some true
      let expected := if blocked then Outcome.fault (.deadObject 0)
        else .returned (.object (.heap (if finalUse.isNone then 1 else 0)))
      let firstRC : Nat := if shared then (if finalUse == some true then 2 else 1) else 0
      let secondRC : Nat := if blocked then 2 else if finalUse == some false then 0 else 1
      unless obs.outcome == expected && parent.rc == firstRC && parent.live == shared &&
          child.rc == secondRC && child.live == (secondRC != 0) &&
          child.object == .closure `project 3 #[.erased, x0] do
        throwError "unexpected source result at {shared}/{repr finalUse}"
      let .ok full := lowerSupported prog | throwError "full"
      let .ok early := lowerSupportedWithClosureTargets prog (targets prog) | throwError "early"
      for sm in [full, early] do
        let .ok () := validateModule sm | throwError "validation"
        let .ok adapted := FirTalos.adapt sm | throwError "adapter"
        let .ok hosts := resolveHosts sm | throwError "hosts"
        let m := adapted.wasmModule
        let some index := m.findExport "main" | throwError "no main"
        let init := initialStore sm m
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
              snap.captureKinds == #[.erased, .object] &&
              zero == Word32.zero && saved == first do
            throwError "wrong enlarged application or payload"

end EnlargedClosureTest
