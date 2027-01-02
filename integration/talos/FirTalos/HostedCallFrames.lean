module

public import FirTalos.HostedClosureShapes
public import FirTalos.HostedClosureTables
public import FirTalos.HostedGeneralSimulation

/-!
# Frames of the calls of closures

`ClosureFrame` relates the source frame of a let to the frames of a row that
calls the function of a closure exactly.

A site without a row for its closure calls `apply_n`, and a row of `apply_n`
with too many arguments calls the next apply function. The source has no such
frames: there the closure is applied at the site.

- `ResultFrame.forward`: a row of an apply function waits for the result. It
  stores the result and returns it. The source has no frame for it.
- `ApplyFrame.pending`: a row waits for a function that it will apply to the
  arguments that are left. The source has the frame `.apply` with these
  arguments. The frame relates the words in the locals to the values only.
  Their ownership is a fact of the source, which counts the arguments of an
  `.apply` frame as roots.

A frame `.apply` of the source stands directly on the frame of a let. So below
`pending` and `forward` there is no other `pending`.

If the function of a pending row returns an erased value, the source goes wrong
when it applies this value. So nothing is needed after such a return.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.HostedSteps
open Fir.Compiler.Primitives (MemRel)
open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation Fir.Compiler.Primitives
open scoped Fir.LeanIR.Spec.RC
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace
open FirTalos.ClosureShapes (KindsFit)

/-- The kinds of the parameters and the result of a closure target. -/
def Passable (k : AbiKind) : Prop := k = .erased ∨ k.isObjectLike = true

/-- The code of `storeResult`. -/
def storeProg (n : Nat) (k : AbiKind) : Wasm.Program :=
  if k == .erased then [.localSet (n + 2), .const 0, .localSet (n + 1)] else [.localSet (n + 1)]

/-- The code of `applyExcess`. -/
def excessProg (n taken callee : Nat) : Wasm.Program :=
  .localGet (n + 1) :: (List.range (n - taken)).map (fun i => .localGet (taken + i + 1)) ++
    [.call callee, .localSet (n + 1)]

/-- The frames of a call in a row of `apply_n`, below `depth` other tests. `after` is the code of the row
after the call. -/
def rowFrames (n : Nat) (ls : Wasm.Locals) (depth : Nat) (after outer : Wasm.Program)
    (frames : List StructuredWasmFrame) : List StructuredWasmFrame :=
  .call 1 [] ls after :: (List.replicate depth (.label 0 [] []) ++
    .label 0 [] (.localGet (n + 1) :: .ret :: outer) :: frames)

variable {mod : Spec.Module} {art : HostedArtifact} {caches : Array Name}
  {closureCands : Option (Array Spec.Decl)}

/-- The caller suspended at `let y := …; tail`, without the frames below it. These are the
fields of `GeneralFrameStackRel.bind`. `rest` is the target code of `tail`, and `inner` are the
labels around the let. -/
structure KeptCaller (mod : Spec.Module) (art : HostedArtifact) (caches : Array Name)
    (closureCands : Option (Array Spec.Decl)) (sc : Spec.Scope .bits32) (y : FVarId) (letTy : ImpureType)
    (tail : Spec.Code) (ls : Wasm.Locals) (dest : Nat) (rest : Wasm.Program) (inner : List StructuredWasmFrame)
    (amSaved : AddrMap) (calleeKind callerKind : AbiKind) where
  decl : Spec.Decl
  body : Spec.Code
  fn : Fir.Wasm.Function
  labels : LabelContext
  joinsCtx : Fir.Wasm.JoinPoints
  checkLabels : List Fir.Wasm.LabelTarget
  flow : Flow
  resTy : ImpureType
  code : List Instruction
  prog : Wasm.Program
  outer : Wasm.Program
  ky : AbiKind
  mem : decl ∈ mod.program.decls
  isCode : decl.value = .code body
  lowered : lowerDeclWithClosureCandidates mod.program caches closureCands decl = .ok (some fn)
  results : resTy ≠ .void → fn.results = #[callerKind]
  tailSub : SubCode tail body
  check : ∃ g, Spec.Check.code g tail = .ok ()
  declTy : ImpureType.ofExpr? decl.type = some resTy
  resEq : sc.result = some resTy
  kept : letTy ≠ .erased ∧ letTy ≠ .void
  compiled : compileCode
    { program := mod.program, localKinds := fn.params.toList ++ fn.locals.toList, joins := joinsCtx
      cachedDeclarations := caches, closureCandidates? := closureCands } tail = .ok code
  emitted : instructions art.symbolic fn labels code = .ok prog
  restEq : rest = prog ++ outer
  validated : checkInstructions (fnCheckContextWithLabels art.symbolic fn checkLabels) (some []) code = .ok flow
  slot : findFVar? (fn.params.toList ++ fn.locals.toList) y = some dest
  slotKind : findLocalKind? (fn.params.toList ++ fn.locals.toList) y = some ky
  compat : calleeKind.leanCompatible ky = true
  nodup : ((fn.params.toList ++ fn.locals.toList).map fun r => r.fst.name).Nodup
  retSound : ∀ ky' v, callerKind.leanCompatible ky' = true → v.matchesType resTy = true → ValueMatchesKind ky' v
  image : LocalImage amSaved sc (fun _ => True) fn ls
  kindSound : KindSound (fn.params.toList ++ fn.locals.toList) sc
  hygiene : ImpureHygiene.BinderNamesUnique
    (sc.env.map Prod.fst ++ sc.joins.map Prod.fst ++ (y :: ImpureHygiene.codeBinders tail))
  labelStack : LabelStackRel mod art.symbolic fn caches closureCands sc.result body labels inner joinsCtx sc.joins
    sc.env checkLabels flow

/-- The frames of an exact application. The callee returns to the assignment of its row, below
`depth` enclosing tests and before the reload that follows the chain. `Stack` relates the rest. -/
inductive ClosureFrame (mod : Spec.Module) (art : HostedArtifact) (caches : Array Name)
    (closureCands : Option (Array Spec.Decl))
    (Stack : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop) :
    List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop where
  | exact {sc : Spec.Scope .bits32} {y : FVarId} {letTy : ImpureType} {tail : Spec.Code} {ls : Wasm.Locals}
      {dest : Nat} {rest : Wasm.Program} {inner : List StructuredWasmFrame} {amSaved am : AddrMap}
      {calleeKind callerKind : AbiKind} {sRest : List (Spec.Frame .bits32)} {wRest : List StructuredWasmFrame}
      (depth : Nat)
      (caller : Nonempty (KeptCaller mod art caches closureCands sc y letTy tail ls dest rest inner amSaved calleeKind
        callerKind))
      (amExt : amSaved.Extends am) (tailStack : Stack sRest wRest amSaved callerKind) :
      ClosureFrame mod art caches closureCands Stack (.bind sc y letTy tail :: sRest)
        (.call 1 [] ls [.localSet dest] :: (List.replicate depth (.label 0 [] []) ++
          (.label 0 [] (.localGet dest :: .localSet dest :: rest) :: (inner ++ wRest)))) am calleeKind

theorem ClosureFrame.mono {Stack : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop}
    {sFrames : List (Spec.Frame .bits32)} {wFrames : List StructuredWasmFrame} {am am' : AddrMap} {kind : AbiKind}
    (frame : ClosureFrame mod art caches closureCands Stack sFrames wFrames am kind) (ext : am.Extends am') :
    ClosureFrame mod art caches closureCands Stack sFrames wFrames am' kind := by
  cases frame with
  | exact depth caller amExt tailStack => exact .exact depth caller (amExt.trans ext) tailStack

variable {Stack : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop}

/-- The frames that wait for the result of an application: the let of the site, below any number of rows
that forward the result. The site calls from a row or after its tests (`site`). A site without rows has no tests,
and it calls the apply function directly (`bare`). -/
inductive ResultFrame (mod : Spec.Module) (art : HostedArtifact) (caches : Array Name)
    (closureCands : Option (Array Spec.Decl))
    (Stack : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop) :
    List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop where
  | site {sf : List (Spec.Frame .bits32)} {wf : List StructuredWasmFrame} {am : AddrMap} {k : AbiKind}
      (frame : ClosureFrame mod art caches closureCands Stack sf wf am k) :
      ResultFrame mod art caches closureCands Stack sf wf am k
  | bare {sc : Spec.Scope .bits32} {y : FVarId} {letTy : ImpureType} {tail : Spec.Code} {ls : Wasm.Locals}
      {dest : Nat} {rest : Wasm.Program} {inner : List StructuredWasmFrame} {amSaved am : AddrMap}
      {callerKind : AbiKind} {sRest : List (Spec.Frame .bits32)} {wRest : List StructuredWasmFrame}
      (caller : Nonempty (KeptCaller mod art caches closureCands sc y letTy tail ls dest rest inner amSaved .tobject
        callerKind))
      (amExt : amSaved.Extends am) (tailStack : Stack sRest wRest amSaved callerKind) :
      ResultFrame mod art caches closureCands Stack (.bind sc y letTy tail :: sRest)
        (.call 1 [] ls (.localSet dest :: .localGet dest :: .localSet dest :: rest) :: (inner ++ wRest)) am .tobject
  | forward {sf : List (Spec.Frame .bits32)} {wf : List StructuredWasmFrame} {am : AddrMap} {k : AbiKind}
      {n : Nat} {ls : Wasm.Locals} {outer : Wasm.Program} (depth : Nat)
      (slots : ls.params.length + ls.locals.length = n + 3) (passes : Passable k)
      (below : ResultFrame mod art caches closureCands Stack sf wf am .tobject) :
      ResultFrame mod art caches closureCands Stack sf (rowFrames n ls depth (storeProg n k) outer wf) am k

/-- The frames of a function that a site or a row of an apply function has called. -/
inductive ApplyFrame (mod : Spec.Module) (art : HostedArtifact) (caches : Array Name)
    (closureCands : Option (Array Spec.Decl))
    (Stack : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop) :
    List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop where
  | result {sf : List (Spec.Frame .bits32)} {wf : List StructuredWasmFrame} {am : AddrMap} {k : AbiKind}
      (frame : ResultFrame mod art caches closureCands Stack sf wf am k) :
      ApplyFrame mod art caches closureCands Stack sf wf am k
  | pending {sf : List (Spec.Frame .bits32)} {wf : List StructuredWasmFrame} {am : AddrMap} {k : AbiKind}
      {n taken callee : Nat} {ls : Wasm.Locals} {outer : Wasm.Program} {extra : Array (Spec.Value .bits32)}
      {fields : List Word32} (depth : Nat)
      (slots : ls.params.length + ls.locals.length = n + 3) (passes : Passable k)
      (more : taken < n) (count : extra.size = n - taken)
      (loads : ∀ (i : Nat) (w : Word32), fields[i]? = some w → ls.get (taken + i + 1) = some (objectArg w))
      (values : TraceRel (SpecValueRel am) (fields.map ConcreteValue.word32).toArray extra)
      (called : callIndex? art.symbolic (.declaration (applyName (n - taken))) = some callee)
      (below : ResultFrame mod art caches closureCands Stack sf wf am .tobject) :
      ApplyFrame mod art caches closureCands Stack (.apply extra :: sf)
        (rowFrames n ls depth (storeProg n k ++ excessProg n taken callee) outer wf) am k

theorem ResultFrame.mono {sf : List (Spec.Frame .bits32)} {wf : List StructuredWasmFrame} {am am' : AddrMap}
    {k : AbiKind} (frame : ResultFrame mod art caches closureCands Stack sf wf am k) (ext : am.Extends am') :
    ResultFrame mod art caches closureCands Stack sf wf am' k := by
  induction frame with
  | site frame => exact .site (frame.mono ext)
  | bare caller amExt tailStack => exact .bare caller (amExt.trans ext) tailStack
  | forward depth slots passes _ ih => exact .forward depth slots passes (ih ext)

theorem ApplyFrame.mono {sf : List (Spec.Frame .bits32)} {wf : List StructuredWasmFrame} {am am' : AddrMap}
    {k : AbiKind} (frame : ApplyFrame mod art caches closureCands Stack sf wf am k) (ext : am.Extends am') :
    ApplyFrame mod art caches closureCands Stack sf wf am' k := by
  cases frame with
  | result frame => exact .result (frame.mono ext)
  | pending depth slots passes more count loads values called below =>
    exact .pending depth slots passes more count loads
      ⟨values.1, fun i left right => (values.2 i left right).mono ext⟩ called (below.mono ext)

/-- The let of an application does not have the erased type. -/
theorem ApplyFrame.not_erased {sf : List (Spec.Frame .bits32)} {wf : List StructuredWasmFrame} {am : AddrMap}
    {k : AbiKind} (frame : ApplyFrame mod art caches closureCands Stack sf wf am k) {sc : Spec.Scope .bits32}
    {y : FVarId} {tail : Spec.Code} {rest : List (Spec.Frame .bits32)} : sf ≠ .bind sc y .erased tail :: rest := by
  intro eq
  cases frame with
  | pending => cases eq
  | result frame =>
    induction frame with
    | site frame =>
      cases frame with
      | exact _ caller => obtain ⟨caller⟩ := caller; cases eq; exact caller.kept.1 rfl
    | bare caller => obtain ⟨caller⟩ := caller; cases eq; exact caller.kept.1 rfl
    | forward _ _ _ _ ih => exact ih eq

/-! ## The apply functions of a module -/

/-- The function `apply_n` in the target. -/
structure ApplyEntry (mod : Spec.Module) (art : HostedArtifact) (targets : Array Spec.Decl) (n : Nat) where
  idx : Nat
  fWasm : Wasm.Function
  prog : Wasm.Program
  symAt : art.symbolic.functions[idx]? = some (applyFunction mod.program targets n)
  noImport : findImportTarget? art.symbolic (.declaration (applyName n)) = none
  callId : callIndex? art.symbolic (.declaration (applyName n)) = some (art.symbolic.imports.size + idx)
  noWasmImport : art.adapted.wasmModule.imports[art.symbolic.imports.size + idx]? = none
  funcAt : art.adapted.wasmModule.funcs[idx]? = some fWasm
  adaptedFn : FirTalos.function art.symbolic (applyFunction mod.program targets n) = .ok fWasm
  emitted : instructions art.symbolic (applyFunction mod.program targets n) []
    (applyFunction mod.program targets n).body = .ok prog
  bodyEq : fWasm.body = prog ++ functionTerminal art.symbolic (applyFunction mod.program targets n)

/-- What the lowering of a module gives for the apply functions. `targets` are the functions that have rows. -/
structure ApplyFacts (mod : Spec.Module) (art : HostedArtifact) (caches : Array Name)
    (closureCands : Option (Array Spec.Decl)) (targets : Array Spec.Decl) : Prop where
  known : ClosuresResolve art.symbolic
  fits : ∀ {f ks d}, mod.program.findDecl? f = some d → (f, ks) ∈ (ClosureTables.ofModule art.symbolic).shapes →
    ∃ params, declarationParameterKinds? mod.program d = some params ∧ KindsFit ks params
  /-- Every function that a closure can have is a target. -/
  covers : ∀ {f ks d}, mod.program.findDecl? f = some d → (f, ks) ∈ (ClosureTables.ofModule art.symbolic).shapes →
    d ∈ targets
  inProgram : ∀ t ∈ targets, t ∈ mod.program.decls
  callee : ∀ decl body, mod.program.findDecl? decl.name = some decl → Spec.boxedABI decl = true →
    decl.value = .code body → Nonempty (GeneralInternalFuncEntry mod art caches closureCands decl body)
  applies : ∀ {n i : Nat}, callIndex? art.symbolic (.declaration (applyName n)) = some i →
    ∃ e : ApplyEntry mod art targets n, i = art.symbolic.imports.size + e.idx

end FirTalos.HostedSteps
