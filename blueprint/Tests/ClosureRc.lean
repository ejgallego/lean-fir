import FirBlueprint.Targets.PairProgram
import FirBlueprint.Targets.ShortCallControl
import FirBlueprint.Targets.PapTargets
import Fir.LeanIR.InterpreterExamples

/-! Run the same closure block through the source interpreter and the named
Wasm export. Compare erased and live operands at the same void position.
Only the first two parameter kinds matter. The callback can return an
object, have an unreachable body or expect and return a final UInt64.
The new closure can also capture its shared parent as the second argument.
Exercise a high-bit UInt64 in both the fixed and supplied positions.
Resume all shorter source runs, including inside a projection and at a fault. -/

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.LeanIR.InterpreterExamples
open Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete
open FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

namespace FirBlueprint.Tests.ClosureRc

private inductive Callback
  | withVoid
  | precise
  | literalVoid
  | projection
  | unreachableBody
  | scalarResult
  | heapResult
  deriving BEq, Repr

-- Both inputs are live. Change just the fixed operand, keeping the
-- formal void. The source condition must distinguish the two programs.
private def voidTarget : LCNF.Decl .impure :=
  let ty := LCNF.ImpureType.tobject
  decl `triple #[param x LCNF.ImpureType.void, param y ty, param z ty] ty (.code (.return z))

private def voidEntry (fixed : LCNF.Arg .impure) (steps : List (Bool × Nat)) :
    LCNF.Decl .impure :=
  let ty := LCNF.ImpureType.tobject
  decl `main #[param u ty, param p ty] ty (.code <|
    .let (letDecl c ty (.pap voidTarget.name #[fixed])) <|
    rcPrefix c steps <|
      .let (letDecl r ty (.fvar c #[.fvar p])) <|
      .return r)

private def voidCall (fixed : LCNF.Arg .impure) (steps : List (Bool × Nat)) :
    Fir.LeanIR.ImpureProgram :=
  ⟨#[voidTarget, voidEntry fixed steps]⟩

private def program (body : Callback) (selfArg : Bool) (steps : List (Bool × Nat)) :
    Fir.LeanIR.ImpureProgram :=
  if body == .literalVoid then voidCall .erased steps else
  let ty := LCNF.ImpureType.tobject
  let first := if body == .precise then taggedType else ty
  let fixed := if body == .withVoid then LCNF.ImpureType.void else first
  let input := if body == .withVoid then LCNF.ImpureType.erased else first
  let last := if body == .scalarResult then u64Type else ty
  let base := ShortCall.program steps (if selfArg then c else p)
    (if body == .unreachableBody then .unreach ty else .return z) fixed input last
  -- The call slot stays general when the export promises a heap object.
  if body == .heapResult then
    { base with decls := base.decls.modify 1 fun entry => { entry with type := objType } }
  else base

example (literal : Bool) (steps : List (Bool × Nat)) :
    let fixed : LCNF.Arg .impure := if literal then .erased else .fvar u
    CallRowFits (voidCall fixed steps) (voidEntry fixed steps) voidTarget c
      #[.tobject, .tobject] #[fixed] #[.fvar p] ↔ literal = true := by
  intro fixed
  constructor
  · intro h
    have erased := h.1 (param x LCNF.ImpureType.void, fixed)
      (List.mem_cons_self ..) rfl
    cases literal
    · change some AbiKind.tobject = some AbiKind.erased at erased
      cases erased
    · rfl
  · intro positive
    subst literal
    unfold CallRowFits
    intro locals
    constructor
    · intro pair mem _
      change pair ∈ [(param x LCNF.ImpureType.void, LCNF.Arg.erased)] at mem
      simp at mem
      subst pair
      rfl
    intro params row known supplied
    have types : declarationParameterKinds? (voidCall fixed steps) voidTarget =
        some #[.erased, .tobject, .tobject] := by cbv
    have actual : #[LCNF.Arg.fvar p].mapM (supportedArgKind? (insertLocal locals c .tobject)) =
        some #[.tobject] := by cbv
    cases Option.some.inj (known.symm.trans types)
    cases Option.some.inj (supplied.symm.trans actual)
    constructor
    · intro fields _
      apply no_argument_gap_of_tobject
      change ∀ k ∈ #[AbiKind.erased], k.isObjectLike = true → k = .tobject
      simp [AbiKind.isObjectLike]
    · decide +kernel

-- The two callers differ only in the first input annotation. Both
-- compile. Only a tagged local rules out a gap at the tagged formal.
private def tagCall (precise : Bool) : Fir.LeanIR.ImpureProgram :=
  let ty := LCNF.ImpureType.tobject
  ShortCall.program [(true, 1)] p (.return z) taggedType (if precise then taggedType else ty) ty

example (precise : Bool) :
    let prog := tagCall precise
    let kind := if precise then AbiKind.tagged else .tobject
    CallRowFits prog (getElem prog.decls 1 (Nat.lt_succ_self 1))
      (getElem prog.decls 0 (Nat.zero_lt_succ 1)) c #[kind, .tobject] #[.fvar u] #[.fvar p] ↔
      precise = true := by
  intro prog kind
  let locals := semanticParameterLocalKinds
    (getElem prog.decls 1 (Nat.lt_succ_self 1)).params.toList [kind, .tobject]
  have params : declarationParameterKinds? prog (getElem prog.decls 0 (Nat.zero_lt_succ 1)) =
      some #[.tagged, .tobject, .tobject] := by cases precise <;> cbv
  have fixed : #[LCNF.Arg.fvar u].mapM (supportedArgKind? locals) = some #[kind] := by
    cases precise <;> cbv
  have added : #[LCNF.Arg.fvar p].mapM (supportedArgKind? (insertLocal locals c .tobject)) =
      some #[.tobject] := by cases precise <;> cbv
  constructor
  · intro h
    have noGap := (h.2 _ _ params added).1 _ fixed
    cases precise
    · have mismatch : ObjectGap .tobject .tagged := by simp [ObjectGap, AbiKind.isObjectLike]
      exact False.elim (noGap ⟨0, by decide, by decide, mismatch⟩)
    · rfl
  · intro positive
    subst precise
    unfold CallRowFits
    constructor
    · intro pair mem void
      change pair ∈ [(param x taggedType, LCNF.Arg.fvar u)] at mem
      simp at mem
      subst pair
      cases void
    intro expected row found supplied
    cases Option.some.inj (found.symm.trans params)
    cases Option.some.inj (supplied.symm.trans added)
    constructor
    · intro fields classified
      cases Option.some.inj (classified.symm.trans fixed)
      rintro ⟨i, hi, hj, _, _, _, different⟩
      change i < 1 at hi
      obtain rfl : i = 0 := by omega
      exact different rfl
    · decide +kernel

run_cmd do
  for precise in [false, true] do
    let prog := tagCall precise
    unless closureFlowSafeProgram prog && (checkUnifiedCompilation prog).isOk &&
        (lowerSupportedWithClosureTargets prog (targets prog)).isOk do
      throwError "tagged capture must compile in both callers"

#guard rcBalance 1 [(false, 1), (true, 1)] = none
#guard rcBalance 1 [(true, UInt32.size - 1), (false, 1)] = none
#guard rcBalance 1 [(true, UInt32.size - 2)] = some (UInt32.size - 1)
#guard binderUses c #[.fvar c, .erased, .fvar p, .fvar c] = 2
#guard binderUses c #[.fvar p, .erased] = 0

-- A cut can leave a pending continuation or a live shared closure.
-- Resume the actual saved state and compare the full observation.
private def checkCuts (cfg : String) (prog : Fir.LeanIR.ImpureProgram)
    (entry : Name) (actuals : Array Value) (fuel : Nat) :
    Elab.Command.CommandElabM Observation := do
  let .done obs := runProgram fuel rejectExternals prog entry actuals
    | throwError "{cfg} exhausted at {fuel}"
  for spent in [:fuel] do
    let .outOfFuel saved := runProgram spent rejectExternals prog entry actuals
      | throwError "{cfg} finished at {spent} before {fuel}"
    let .outOfFuel _ := run (fuel - spent - 1) rejectExternals saved
      | throwError "{cfg} resumed too early at {spent}"
    let .done resumed := run (fuel - spent) rejectExternals saved
      | throwError "{cfg} failed to resume at {spent}"
    unless resumed == obs do throwError "{cfg} changed observation after {spent} steps"
  return obs

run_cmd do
  let args := #[Value.object (.tagged 11), .object (.tagged 42), .object (.tagged 7)]
  let obs ← checkCuts "unreachable callback" ShortCall.shared `triple args 2
  unless obs.outcome == .fault .unreachable do throwError "expected an unreachable callback"

run_cmd do
  for (steps, owners) in [
      ([], 1), ([(true, 2), (false, 1)], 2), ([(true, 2), (false, 2)], 1),
      ([(true, 1), (false, 1), (true, 2)], 3)] do
    unless rcBalance 1 steps == some owners do
      throwError "wrong count for {repr steps}"
    for first in [true, false] do
      let args := #[Value.object (.tagged 11), .object (.tagged 42)]
      let obs ← checkCuts s!"projection {first}/{repr steps}" (PairProgram.program first steps)
        `main args (steps.length + 8)
      unless obs.outcome == .returned (.object (.tagged (if first then 11 else 42))) do
        throwError "wrong projection after resumption"
    for body in [Callback.withVoid, .literalVoid, .precise, .projection, .unreachableBody,
        .scalarResult, .heapResult] do
      for selfArg in [false, true] do
        let void := body == .withVoid || body == .literalVoid
        if selfArg && (void || owners == 1) then continue
        let cfg := s!"{repr body}/{selfArg}/{repr steps}"
        let prog := program body selfArg steps
        let actuals : Array Value :=
          #[if body == .withVoid then .erased else .object (.tagged 11), .object (.tagged 42)]
        let payload := if void then actuals.set! 0 .erased else
          if selfArg then actuals.set! 1 (.object (.heap 0)) else actuals
        let obs ← checkCuts cfg prog `main actuals (steps.length + 7)
        let some old := findCell? obs.heap 0 | throwError "missing source parent"
        let some combined := findCell? obs.heap 1 | throwError "missing combined closure"
        unless obs.outcome == .returned (.object (.heap 1)) &&
            combined.object == .closure `triple 3 payload && combined.live && combined.rc == 1 &&
            old.live == (owners > 1) && old.rc == owners - 1 do
          throwError "wrong source closure or ownership for {cfg}"
        unless closureFlowSafeProgram prog do throwError "closure flow {cfg}"
        let kind : AbiKind := if void then .erased else if body == .precise then .tagged else .tobject
        if !void then
          let some triple := prog.findDecl? `triple | throwError "missing callback"
          let some main := prog.findDecl? `main | throwError "missing main"
          let last : AbiKind := if body == .scalarResult then .uint64 else .tobject
          unless declarationParameterKinds? prog triple == some #[kind, .tobject, last] &&
              declarationParameterKinds? prog main == some #[kind, .tobject] do
            throwError "unexpected effective parameters for {cfg}"
        let .ok compiled := checkUnifiedCompilation prog | throwError "checked compilation {cfg}"
        let .ok early := lowerSupportedWithClosureTargets prog (targets prog)
          | throwError "filtered lowering {cfg}"
        let first : UInt32 := if body == .withVoid then 0 else 23
        let .ok adapted := FirTalos.adapt early | throwError "filtered adapter {cfg}"
        let .ok resolved := resolveHosts early | throwError "filtered host resolution {cfg}"
        for artifact in [compiled, ⟨early, adapted, resolved⟩] do
          let sm := artifact.symbolic
          let .ok () := validateModule sm | throwError "validation {cfg}"
          let m := artifact.target.wasmModule
          let some i := m.findExport "main" | throwError "missing main export"
          let some sf := sm.functions[i - sm.imports.size]? | throwError "missing main row"
          let resultKind : AbiKind := if body == .heapResult then .object else .tobject
          unless sf.name == `main && sf.results == #[resultKind] &&
              findLocalKind? (FirTalos.Correctness.functionBindings sf) r == some .tobject do
            throwError "wrong result slot or export kind for {cfg}"
          -- Arguments are reversed on the stack. The last operand belongs to the caller.
          let .Success [.i32 bits, .i64 77] store := Wasm.run 64 m i (initialStore sm m)
              [.i32 85, .i32 first, .i64 77] artifact.hosts.env
            | throwError "target failed or changed the caller stack for {cfg}"
          let heap := store.host.runtime.heap
          let .ok header := Header.read heap.memory (Word32.ofUInt32 (UInt32.ofNat heapBase))
            | throwError "cannot read parent header"
          let object := Word32.ofUInt32 bits
          let .ok result := Header.read heap.memory object | throwError "cannot read result header"
          unless header.live == old.live && header.refCount.toNat == old.rc &&
              result.live && result.refCount == 1 && store.host.failure?.isNone do
            throwError "wrong target ownership for {cfg}"
          let read := projectClosureCapture heap store.host.closureDispatch store.host.closureDescriptors
            object `triple 3 2
          let .ok (.word32 a) := read 0 kind
            | throwError "missing fixed capture {cfg}"
          let .ok (.word32 b) := read 1 .tobject | throwError "missing second capture"
          let added : UInt32 := if selfArg then UInt32.ofNat heapBase else 85
          unless a.value == (if void then 0 else first.toNat) && b.value == added.toNat do
            throwError "wrong capture payload for {cfg}"
          let .Return [.i32 1] matched := closureMatchesStep `triple 3 2 store [.i32 bits]
            | throwError "returned closure did not match {cfg}"
          let some snap := matched.host.closureApplication? | throwError "snapshot {cfg}"
          let #[.word32 left, .word32 right] := snap.captures | throwError "snapshot lanes {cfg}"
          unless snap.object == object && left == a && right == b do
            throwError "wrong snapshot {cfg}"

-- Move a full-width scalar between the two supplied positions.
-- Leaving the scalar in the third position would never touch its lane.
private def mixedTarget (front : Bool) : LCNF.Decl .impure :=
  let ty := LCNF.ImpureType.tobject
  let first := if front then u64Type else ty
  let second := if front then ty else u64Type
  decl `mixed #[param x first, param y second, param z ty] ty (.code (.unreach ty))

private def mixedEntry (front shared : Bool) : LCNF.Decl .impure :=
  let ty := LCNF.ImpureType.tobject
  let first := if front then u64Type else ty
  let second := if front then ty else u64Type
  decl `main #[param u first, param p second] ty (.code <|
    .let (letDecl c ty (.pap (mixedTarget front).name #[.fvar u])) <|
    rcPrefix c (if shared then [(true, 1)] else []) <|
      .let (letDecl r ty (.fvar c #[.fvar p])) <|
      .return r)

private def mixed (front shared : Bool) : Fir.LeanIR.ImpureProgram :=
  ⟨#[mixedTarget front, mixedEntry front shared]⟩

private def mixedKinds (front : Bool) : Array AbiKind :=
  if front then #[.uint64, .tobject] else #[.tobject, .uint64]

example (front shared : Bool) :
    let prog := mixed front shared
    CallRowFits prog (mixedEntry front shared) (mixedTarget front) c (mixedKinds front) #[.fvar u] #[.fvar p] := by
  intro prog
  unfold CallRowFits
  intro locals
  constructor
  · apply value_prefix_void_vacuous (fun a => supportedArgKind? locals a = some .erased) #[.fvar u]
    intro arg h
    change arg ∈ #[param x (if front then u64Type else LCNF.ImpureType.tobject)] at h
    simp at h
    subst arg
    cases front
    · exact ⟨.tobject, rfl⟩
    · exact ⟨.uint64, rfl⟩
  intro params row known supplied
  have types : declarationParameterKinds? prog (mixedTarget front) =
      some (mixedKinds front ++ #[.tobject]) := by cases front <;> cases shared <;> cbv
  have actual : #[LCNF.Arg.fvar p].mapM (supportedArgKind? (insertLocal locals c .tobject)) =
      some #[if front then .tobject else .uint64] := by cases front <;> cases shared <;> cbv
  cases Option.some.inj (known.symm.trans types)
  cases Option.some.inj (supplied.symm.trans actual)
  constructor
  · intro fields _
    apply no_argument_gap_of_tobject
    intro k hk
    cases front
    · change k ∈ #[AbiKind.tobject] at hk
      simp at hk
      exact fun _ => hk
    · change k ∈ #[AbiKind.uint64] at hk
      simp at hk
      subst k
      intro h
      contradiction
  · cases front <;> decide +kernel

run_cmd do
  let n : UInt64 := 0xfedcba9876543210
  let scalar := Value.scalar (.uint64 n)
  let tag := Value.object (.tagged 42)
  for front in [false, true] do
    for shared in [false, true] do
      let prog := mixed front shared
      let kinds := mixedKinds front
      let inputs := if front then #[scalar, tag] else #[tag, scalar]
      let stack : List Wasm.Value := if front then [.i32 85, .i64 n] else [.i64 n, .i32 85]
      let fuel := if shared then 8 else 7
      let obs ← checkCuts s!"mixed {front}/{shared}" prog `main inputs fuel
      let some parent := findCell? obs.heap 0 | throwError "mixed parent"
      let some child := findCell? obs.heap 1 | throwError "mixed result"
      unless obs.outcome == .returned (.object (.heap 1)) && parent.live == shared &&
          child.live && child.object == .closure `mixed 3 inputs do
        throwError "mixed captures or ownership"
      unless closureFlowSafeProgram prog &&
          declarationParameterKinds? prog (mixedEntry front shared) == some kinds &&
          declarationParameterKinds? prog (mixedTarget front) == some (kinds ++ #[.tobject]) do
        throwError "mixed flow or effective kinds"
      let .ok ordinary := checkUnifiedCompilation prog | throwError "mixed compilation"
      let .ok early := lowerSupportedWithClosureTargets prog (targets prog)
        | throwError "mixed filtered"
      let .ok adapted := FirTalos.adapt early | throwError "mixed adapter"
      let .ok resolved := FirTalos.Concrete.resolveHosts early | throwError "mixed hosts"
      for artifact in [ordinary, ⟨early, adapted, resolved⟩] do
        let sm := artifact.symbolic
        let .ok () := validateModule sm | throwError "mixed validation"
        let m := artifact.target.wasmModule
        let some i := m.findExport "main" | throwError "mixed entry"
        let .Success [.i32 bits, .i64 77] store := Wasm.run 64 m i (initialStore sm m)
            (stack ++ [.i64 77]) artifact.hosts.env | throwError "mixed export"
        let .Return [.i32 1] next := closureMatchesStep `mixed 3 2 store [.i32 bits]
          | throwError "mixed match"
        let some snap := next.host.closureApplication? | throwError "mixed snapshot"
        let .ok header := Header.read store.host.runtime.heap.memory
            (Word32.ofUInt32 (UInt32.ofNat heapBase)) | throwError "mixed header"
        unless header.live == shared && store.host.failure?.isNone &&
            snap.captureKinds == kinds && snap.object == Word32.ofUInt32 bits do
          throwError "mixed descriptor or ownership"
        let #[.word64 a, .word32 b] := (if front then snap.captures else snap.captures.reverse)
          | throwError "mixed lane order"
        unless a == n && b.value == 85 do throwError "mixed payload"

end FirBlueprint.Tests.ClosureRc
