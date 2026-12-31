import Fir.LeanIR.Spec
import Fir.LeanIR.Spec.Tests.OwnershipCall
import Fir.LeanIR.Spec.Tests.Soundness
import Fir.LeanIR.Spec.Tests.DeadObjects
import Fir.Validation.Corpus
import Fir.Compiler.LCNF
import Fir.Compiler.VerticalSliceBits32
import Fir.Compiler.ControlReusePreservedScalar
import Lean.Elab.Command

open Lean Fir.LeanIR Fir.LeanIR.Spec
namespace Fir.LeanIR.Spec.Tests

open Lean.Compiler
open Lean.Compiler.LCNF.ImpureType (uint8 uint32 tobject object)

private def x : FVarId := ⟨`x⟩
private def y : FVarId := ⟨`y⟩
private def j : FVarId := ⟨`j⟩
private def param (id : FVarId) (t : Expr) (borrow := false) : Param :=
  ⟨id, id.name, t, borrow⟩
private def fn (n : Name) (ps : Array Param) (t : Expr) (k : Code) : Decl :=
  { name := n, params := ps, levelParams := [], type := t, inlineAttr? := none, value := .code k }
private def leaf (n : Name) (ps : Array Param) (t : Expr) : Decl :=
  { fn n ps t (.unreach t) with value := .extern ⟨[]⟩ }
private def bindY (t : Expr) (v : LCNF.LetValue .impure) : Code :=
  .let ⟨y,`y,t,v⟩ (.return y)
private def accepts (ds : Array Decl) := checkTypedImpureProgram .bits32 .leanC ⟨ds⟩
private def ident := fn `plain #[param x tobject] tobject (.return x)
private def unary (k : Code) := fn `test #[param x tobject] tobject k
private def spill : LCNF.CtorInfo := ⟨`Synthetic.spill,0,1,0,0⟩

#guard accepts #[ident]
#guard !accepts #[ident,ident]
private def stub (entries : List ExternEntry) : Decl :=
  { leaf `constant #[] object with value := .extern ⟨entries⟩ }
#guard accepts #[stub []] && accepts #[stub [.opaque]]
#guard !accepts #[stub [.standard `all "c_data"]]
#guard !accepts #[stub [.inline `c "c_data"]]
#guard !accepts #[unary (.jp ⟨j,`j,#[],tobject,.jmp j #[]⟩ (.jmp j #[]))]
#guard !accepts #[unary (bindY tobject (.reset 1 x))]
#guard !accepts #[unary (bindY tobject (.reuse x spill true #[.erased]))]
#guard !accepts #[unary (.dec x 2 true false none (.return x))]
#guard !accepts #[unary (.dec x 1 true false (some 0) (.return x))]
#guard !accepts #[fn `test #[param x tobject] uint8 (bindY uint8 (.isShared x))]
#guard !accepts #[unary (bindY tobject (.fvar x #[]))]
#guard !accepts #[ident, unary (bindY tobject (.fap `plain #[]))]
#guard !accepts #[ident, unary (bindY tobject (.pap `plain #[.fvar x]))]
#guard accepts #[ident, unary (bindY tobject (.pap `plain #[]))]
#guard !boxedABI (leaf `fake._boxed #[param x object true] object)
#guard !boxedABI (leaf `fake._boxed #[param x LCNF.ImpureType.void] object)
#guard accepts #[unary (bindY tobject (.ctor spill #[.fvar x]))]
#guard layoutFits .bits32 .leanC { spill with usize := 128 }
#guard !layoutFits .bits64 .leanC { spill with usize := 128 }
#guard !layoutFits .bits32 .leanC { spill with cidx := 244 }
#guard layoutFits .bits32 .leanC { spill with cidx := 244, size := 0 }

private def obj : Constructor .bits32 := ⟨0,#[.erased],#[some 8],Array.replicate 4 none⟩
private def cell : HeapCell .bits32 := { object := .ctor obj }
private def ptr (l : Nat) : Value .bits32 := .object (.heap l)
private def frozen := cell.retain maxExactRC
#guard !(cell.retain (maxExactRC - 1)).frozen && frozen.frozen && !frozen.exclusive
#guard !frozen.persistent && frozen.retain 1 == frozen
#guard (release #[frozen] (ptr 0)).toOption == some #[frozen]
#guard (release #[cell] .erased).isOk && !(release #[cell] .erased false).isOk
#guard !(release #[cell] .erased true (some 0)).isOk
#guard !(release #[cell] (ptr 0) true (some 0)).isOk
#guard (release #[cell, {object := .ctor {obj with objectFields := #[ptr 0]}}]
         (ptr 1) true (some 1)).toOption.any (·.all fun c => !c.live)
#guard !(obj.read 2 0 .uint32).isOk && !(obj.write 1 0 (.uint8 5)).isOk
#guard !(obj.write 2 3 (.uint16 5)).isOk
#guard (do
  let c ← obj.write 2 0 (.uint32 0x12345678)
  let d ← c.write 2 1 (.uint8 0xab)
  return (← d.read 2 0 .uint32) == .uint32 0x1234ab78 && d.usizeFields == #[some 8]
  : Exec Bool).toOption == some true
#guard !(unbox #[{object := .boxed (.uint32 5)}] (ptr 0) .float32).isOk
#guard (literal (a := .bits32) #[] (.usize 4294967297)).toOption.any (·.2 == .scalar (.usize 1))
#guard (literal (a := .bits64) #[] (.usize 4294967297)).toOption.any
  (·.2 == .scalar (.usize 4294967297))

/-- A limit on the test driver only. A timeout fails all outcome tests. -/
private def run {a : WordSize} (m : Module) (oracle : ExternalOracle a)
    (policy : ExclusivityPolicy a := stickyRcPolicy a) : Nat → State a → Option (Outcome a)
  | 0, _ => none
  | n+1, st => match step m policy oracle st with
    | .inl o => some o
    | .inr s => run m oracle policy n s

private def deny {a : WordSize} : ExternalOracle a := fun _ _ _ => .refuse "unexpected"
private def sample (k : Code) (c : HeapCell .bits32 := cell) : State .bits32 :=
  { control := .code { env := [(x,ptr 0)] } k, rt.heap := #[c] }
private def emptyModule := Module.ofProgram ⟨#[]⟩
private def wrong (s : State .bits32) : Bool :=
  match step emptyModule (stickyRcPolicy _) deny s with
  | .inl (.goesWrong _) => true
  | _ => false

#guard wrong (sample (.unreach tobject))
#guard wrong (sample (.cases ⟨`T,tobject,x,#[.ctorAlt {spill with cidx := 1} (.return x)]⟩))
#guard wrong (sample (.del x (.return x)) frozen)
#guard wrong (sample (.del x (.return x)) {cell with persistent := true, rc := 0})
#guard wrong (sample (.del x (.return x)) {cell with rc := 2})
#guard wrong (sample (.oset x 0 .erased (.return x)) {cell with rc := 2})
#guard (match step emptyModule (stickyRcPolicy _) deny (sample (.del x (.return x))) with
  | .inr s => s.rt.heap[0]?.any (fun c => !c.live)
  | _ => false)

private def sharedResult (p : ExclusivityPolicy .bits32) (c := cell) :=
  match run emptyModule deny p 4 (sample (bindY uint8 (.isShared x)) c) with
  | some (.terminates _ _ (.scalar (.uint8 b))) => some b
  | _ => none
#guard sharedResult (stickyRcPolicy _) == some 0
#guard sharedResult (alwaysShared _) == some 1
#guard sharedResult (stickyRcPolicy _) frozen == some 1

private def boxed (a : WordSize) : Bool :=
  let m := Module.ofProgram ⟨#[fn `box #[param x uint32] tobject (bindY tobject (.box uint32 x))]⟩
  match run m deny (stickyRcPolicy a) 6 (start m `box #[.scalar (.uint32 8)]) with
  | some (.terminates _ _ (.scalar (.uint32 8))) => a == .bits32
  | some (.terminates _ _ (.tagged 8)) => a == .bits64
  | _ => false
#guard boxed .bits32 && boxed .bits64

private def tagged (n : UInt8) : Value .bits32 :=
  .object (.tagged n.toNat (Nat.le_trans (Nat.le_of_lt n.toNat_lt) (by decide)))

-- One real call, including return through a saved bind and a lexical jump.
private def calls := Module.ofProgram ⟨#[ident, unary <|
  .jp ⟨j,`j,#[],tobject,.return x⟩
    (.let ⟨y,`y,tobject,.fap `plain #[.fvar x]⟩ (.jmp j #[]))]⟩
#guard accepts calls.program.decls
#guard (match run calls deny (stickyRcPolicy _) 12 (start calls `test #[tagged 6]) with
  | some (.terminates #[] 0 (.tagged 6)) => true
  | _ => false)

private def first := fn `first #[param x tobject,param y tobject] tobject (.return x)
private def closures := Module.ofProgram ⟨#[first,ident]⟩
private def partialCall (rc : Nat) (fixed : Array (Value .bits32)) (args : Array (Value .bits32)) :=
  applyClosure closures { control := .apply (ptr 1) args
                          rt.heap := #[cell, { object := .closure `first 2 fixed, rc }] } (ptr 1) args
#guard (partialCall 1 #[ptr 0] #[.erased]).toOption.any fun st =>
  st.rt.heap[0]?.any (·.rc == 1) && st.rt.heap[1]?.any (!·.live)
#guard (partialCall 2 #[ptr 0] #[.erased]).toOption.any fun st =>
  st.rt.heap[0]?.any (·.rc == 2) && st.rt.heap[1]?.any (·.rc == 1)
#guard (partialCall 1 #[] #[ptr 0]).toOption.any fun st =>
  st.rt.heap[2]?.any (·.object == .closure `first 2 #[ptr 0])
#guard (partialCall 1 #[ptr 0] #[.erased,ptr 0]).toOption.any fun st =>
  (st.roots closures {}).owned == [0,0]
-- first plain erased 9 returns plain and resumes by applying it to 9.
private def over : State .bits32 :=
  { control := .apply (ptr 1) #[.erased,tagged 9]
    rt.heap := #[{object := .closure `plain 1 #[]}, {object := .closure `first 2 #[ptr 0]}] }
#guard (match run closures deny (stickyRcPolicy _) 12 over with
  | some (.terminates #[] 0 (.tagged 9)) => true
  | _ => false)

private def effect := leaf `effect #[param x object] object
private def visible := Module.ofProgram ⟨#[effect]⟩
private def hidden := Module.ofProgram visible.program (fun _ => { publicIO := false })
private def mutate : ExternalOracle .bits32 := fun _ h w =>
  .ok (ptr 0) (h.setIfInBounds 0 { object := .string "after" }) (w+1)
private def before : State .bits32 :=
  start visible `effect #[ptr 0] {heap := #[{object := .string "before"}]}
#guard (match run visible mutate (stickyRcPolicy _) 4 before with
  | some (.terminates #[⟨`effect,#[.string "before"],.string "after",1,none⟩] 1 (.string "after")) => true
  | _ => false)
#guard (match run visible deny (stickyRcPolicy _) 4 before with
  | some (.definedFail #[] 0 (.externalRefusal `effect "unexpected")) => true
  | _ => false)
#guard (match run hidden (fun _ h w => .ok (ptr 0) h w) (stickyRcPolicy _) 4 before with
  | some (.terminates tr 0 _) =>
    tr.size == 1 && (publicTrace hidden tr).isEmpty && (publicTrace visible tr).size == 1
  | _ => false)
#guard (match run hidden mutate (stickyRcPolicy _) 4 before with
  | some (.goesWrong #[]) => true
  | _ => false)

private def constant := fn `constant #[] object (bindY object (.lit (.str "static")))
private def constantCall (kind : DeclInitClass) : Bool := Id.run do
  let m := Module.ofProgram ⟨#[constant]⟩ (fun _ => { initClass := kind })
  let mut st : State .bits32 := start m `constant #[]
  for _ in [:5] do
    let .inr next := step m (stickyRcPolicy _) deny st | return false
    st := next
  return st.rt.heap[0]?.any (·.persistent) && st.rt.globals.contains (`constant,ptr 0)
#guard constantCall .closedLazy && constantCall .simpleGround
-- A later call reads the global and leaves the heap alone.
#guard [DeclInitClass.closedLazy,.simpleGround].all fun kind =>
  let m := Module.ofProgram ⟨#[constant]⟩ (fun _ => { initClass := kind })
  let rt : Runtime .bits32 := { heap := #[{cell with persistent := true}], globals := [(`constant,ptr 0)] }
  match step m (stickyRcPolicy _) deny { control := .call `constant #[], rt } with
  | .inr st => (st.control matches .ret (.object (.heap 0)) _) && st.frames.isEmpty && st.rt.heap.size == 1
  | .inl _ => false

private def initModule := Module.ofProgram
  ⟨#[stub [], leaf `load #[param x LCNF.ImpureType.erased] object,
     leaf `imported #[param x LCNF.ImpureType.erased] object,
     leaf `effect #[param x LCNF.ImpureType.erased] object]⟩
  (fun n => match n with
    | `imported => { initClass := .moduleInit, publicIO := true }
    | `effect => { initClass := .initEffect, publicIO := true }
    | `constant => { initClass := .ioInit, initializer? := some `load }
    | _ => { publicIO := true })
  [`imported,`effect,`constant]

#guard checkModule .bits32 initModule
#guard !checkModule .bits32 { initModule with initOrder := [`imported,`effect] }
#guard !checkModule .bits32 { initModule with
  metaOf := fun n => { initModule.metaOf n with initializer? := none } }

private def boot (fail : Bool) : ExternalOracle .bits32 := fun q h w => Id.run do
  if fail && q.name == `effect then return .panic "during init"
  let (h,v) := if q.name == `load then alloc h (.string "from IO") else (h,.erased)
  let (h,r) := alloc h (.ctor ⟨0,#[v],#[],#[]⟩)
  return .ok r h (w+1)
#guard (match run initModule (boot false) (stickyRcPolicy _) 16 (start initModule `constant #[]) with
  | some (.terminates tr 3 (.string "from IO")) => tr.map (·.name) == #[`imported,`effect,`load]
  | _ => false)
#guard (match run initModule (boot true) (stickyRcPolicy _) 16 (start initModule `constant #[]) with
  | some (.definedFail tr 1 (.panic "during init")) => tr.map (·.name) == #[`imported]
  | _ => false)
-- The program can call an `@[init]` function again after startup, but not the
-- initializer of a module.
#guard (match run initModule (boot false) (stickyRcPolicy _) 16 (start initModule `effect #[.erased]) with
  | some (.terminates tr 4 _) => tr.map (·.name) == #[`imported,`effect,`load,`effect]
  | _ => false)
#guard (match run initModule (boot false) (stickyRcPolicy _) 16 (start initModule `imported #[.erased]) with
  | some (.goesWrong tr) => tr.map (·.name) == #[`imported,`effect,`load]
  | _ => false)

-- ExplicitRC marks every nullary fap persistent. Duplicating its result
-- and dropping the pair must leave the permanent string intact.
private def pair : LCNF.CtorInfo := ⟨`Pair,0,2,0,0⟩
private def z : FVarId := ⟨`z⟩
private def dup := fn `dup #[param x tobject] object <|
  .let ⟨y,`y,object,.fap `constant #[]⟩ <| .inc y 2 false true <|
  .let ⟨z,`z,object,.ctor pair #[.fvar y,.fvar y]⟩ (.return z)
private def twice := unary <| .let ⟨y,`y,object,.fap `dup #[.erased]⟩ <|
  .dec y 1 false false none (.return x)
private def globals : ImpureProgram := ⟨#[constant,dup,twice]⟩
private def eager := Module.ofProgram globals (fun n =>
  if n == `constant then {initClass := .closedLazy, eager := true} else {}) [`constant]

#guard !accepts #[fn `bad #[param x object] object <| .inc x 1 false true <|
  bindY object (.ctor pair #[.fvar x,.fvar x])]
#guard !accepts #[unary (.dec x 1 true true none (.return x))]
#guard !checkModule .bits32 (Module.ofProgram globals)
#guard !checkModule .bits32 {eager with initOrder := []}
#guard !checkModule .bits32 {eager with initOrder := [`constant,`constant]}
#guard !checkModule .bits32 {eager with metaOf := fun n => {eager.metaOf n with boxedABI := false}}
#guard checkModule .bits32 eager
#guard (match run eager deny (stickyRcPolicy .bits32) 30 (start eager `test #[.erased]) with
  | some (.terminates #[] 0 .erased) => true
  | _ => false)
#guard (match step (Module.ofProgram globals) (stickyRcPolicy .bits32) deny
    {control := .call `constant #[]} with | .inl (.goesWrong #[]) => true | _ => false)

-- Narrowing never grants permission to discard a heap share, including at
-- a direct export return where there is no caller's let to check the result.
#guard (bindParams [] #[param x LCNF.ImpureType.void] #[tagged 7]).toOption ==
  some [(x,.erased)]
#guard !(bindParams [] #[param x LCNF.ImpureType.erased] #[ptr 0]).isOk
#guard !(bindParams [] #[param x object] #[tagged 3]).isOk
private def narrow := Module.ofProgram ⟨#[fn `narrow #[param x tobject] object (.return x)]⟩
#guard checkModule .bits32 narrow
#guard (match run narrow deny (stickyRcPolicy _) 5 (start narrow `narrow #[tagged 1]) with
  | some (.goesWrong #[]) => true
  | _ => false)

-- Captured panicCore takes the erased type, a borrowed default and an
-- owned message. Even a fatal oracle cannot turn this built-in into an abort.
private def reporter := Module.ofProgram ⟨#[
  leaf `panicCore #[param x LCNF.ImpureType.erased, param y tobject true, param z object] tobject,
  fn `report #[param x object] tobject <|
    .let ⟨z,`z,tobject,.lit (.nat 42)⟩ <|
      bindY tobject (.fap `panicCore #[.erased,.fvar z,.fvar x])]⟩
  (fun _ => { publicIO := false })
#guard checkModule .bits32 reporter
#guard (match run reporter (fun _ _ _ => .panic "fatal") (stickyRcPolicy .bits32) 12
    (start reporter `report #[ptr 0] {heap := #[{object := .string "recover"}]}) with
  | some (.terminates tr 0 (.tagged 42)) =>
    match publicTrace reporter tr with
    | #[⟨`panicCore,#[.erased,.tagged 42,.string "recover"],.tagged 42,0,none⟩] => true
    | _ => false
  | _ => false)

-- The reuse continuation is shared by two paths. Only the test's zero
-- branch may expose the original object as a definite heap operand.
private def expanded (fast : Arg) (useDefault := false) (otherJoin := false) : Decl :=
  let flag : FVarId := ⟨`flag⟩
  let token : FVarId := ⟨`token⟩
  let b : FVarId := ⟨`b⟩
  let branch := fun (d : FVarId) (k₀ k₁ : Code) =>
    LCNF.Code.cases (.mk `Bool uint8 d #[
      .ctorAlt ⟨`Bool.false,0,0,0,0⟩ k₀,
      if useDefault then .default k₁ else .ctorAlt ⟨`Bool.true,1,0,0,0⟩ k₁])
  let other : FVarId := ⟨`other⟩
  let next : Code := if otherJoin then .jmp other #[.erased,.fvar b] else .return b
  let k := branch b (.dec token 1 false false (some 1) next) next
  let body : Code := .jp ⟨j,`j,#[param token tobject,param b uint8],uint8,k⟩ <|
      .let ⟨flag,`flag,uint8,.isShared x⟩ <|
        branch flag (.jmp j #[fast,.fvar flag])
          (.dec x 1 false false none (.jmp j #[.erased,.fvar flag]))
  fn `expanded #[param x object] uint8 <| if otherJoin then
    .jp ⟨other,`other,#[param y tobject,param z uint8],uint8,.return z⟩ body
    else body
#guard accepts #[expanded (.fvar x)]
#guard accepts #[expanded (.fvar x) true true]
#guard !accepts #[expanded .erased]
private def checkedReset (d : Decl) :=
  (checkTier1Ownership .bits32 (Module.ofProgram ⟨#[d]⟩) `expanded).isOk
#guard checkedReset (expanded (.fvar x))
#guard checkedReset (expanded (.fvar x) true true)
#guard !checkedReset (expanded .erased)

private def runExpanded (p : ExclusivityPolicy .bits32) :=
  let m := Module.ofProgram ⟨#[expanded (.fvar x)]⟩
  match run m deny p 14 (start m `expanded #[ptr 0] {heap := #[cell]}) with
  | some (.terminates _ _ (.scalar (.uint8 b))) => some b
  | _ => none
#guard runExpanded (stickyRcPolicy _) == some 0
#guard runExpanded (alwaysShared _) == some 1

-- Sibling writes leave the unchanged word and high bytes intact.
private def update : State .bits32 :=
  let code : Code := .oset x 0 (.fvar j) <| .setTag x 4 <|
    .sset x 2 0 y uint8 (.return x)
  let c := { obj with scalarBytes := #[some 1,some 2,some 3,some 4] }
  { control := .code {env := [(x,ptr 0),(y,.scalar (.uint8 9)),(j,tagged 5)]} code
    rt.heap := #[{object := .ctor c}] }
#guard (match run emptyModule deny (stickyRcPolicy _) 6 update with
  | some (.terminates _ _ (.ctor 4 [.tagged 5] words bytes)) =>
    words == #[some 8] && bytes == #[some 9,some 2,some 3,some 4]
  | _ => false)

-- Capture the compiler's real signature as well as testing a synthetic
-- one. Never run the host panic while checking the modeled return value.
def reportDefault (msg : String) : Nat := panicCore msg

private def auditReport : CoreM Unit := do
  let entry := ``reportDefault
  let art ← withoutModifyingEnv <| Fir.Compiler.Lcnf.compileEntry entry #[]
  let m := Module.ofProgram art.program
  unless checkModule .bits32 m do throwError "unexpected panicCore capture"
  let st := start m entry #[ptr 0] {heap := #[{object := .string "reported"}]}
  match run m deny (stickyRcPolicy _) 16 st with
  | some (.terminates #[⟨`panicCore,#[.erased,.tagged 0,.string "reported"],.tagged 0,0,none⟩]
      0 (.tagged 0)) => pure ()
  | _ => throwError "captured panicCore failed to report and resume"

-- An explicitly private operation may still report a recoverable panic.
#guard (match run hidden (fun _ h w => .ok (ptr 0) h w (some "index out of bounds"))
    (stickyRcPolicy _) 4 before with
  | some (.terminates tr 0 _) =>
    (publicTrace hidden tr).map (·.report?) == #[some "index out of bounds"]
  | _ => false)

private def quiet (_ : Nat) : Event .bits32 := ⟨`effect, #[], .erased, 7, none⟩
example : publicBehavior hidden 7 (.reacts quiet : Outcome .bits32) = .silentDiverges #[] 7 := by
  have tail : PrivateTail hidden quiet 0 := by intro i _; rfl
  have fin : ¬ InfinitelyPublic hidden quiet := by
    intro inf
    obtain ⟨i,le,e⟩ := inf 0
    rw [tail i le] at e; contradiction
  obtain ⟨n,_,first,h⟩ := publicBehavior_silent (R := ObservableValue .bits32) (X := Empty) 7 fin
  have : n = 0 := Nat.eq_zero_of_le_zero (first 0 tail)
  subst n; exact h

def getS (xs : Array String) (i : Nat) : String := xs[i]!

/-- Run the compiler's own borrow followed by inc. The negative control
models a host that mistakenly gives the caller a second owned share. -/
private def auditBorrow : CoreM Unit := do
  let entry := ``getS
  let art ← withoutModifyingEnv <| Fir.Compiler.Lcnf.compileEntry entry #[]
  let m := Module.ofProgram art.program fun f =>
    if (art.program.findDecl? f).any (·.params.isEmpty) then {initClass := .closedLazy} else {}
  unless checkModule .bits32 m && (m.metaOf `Array.get!InternalBorrowed).resultMode == .borrowed do
    throwError "unexpected borrowed read capture"
  let oldMode := { m with metaOf := fun n => {m.metaOf n with resultMode := .owned} }
  if checkModule .bits32 oldMode then throwError "accepted an owned borrowed-read signature"
  let heap : Heap .bits32 := #[{object := .string "a"}, {object := .array #[ptr 0]}]
  let privateRead := {m with metaOf := fun n => {m.metaOf n with publicIO := false}}
  let outOfBounds : ExternalOracle .bits32 := fun q h w =>
    match q.name, q.args.toList with
    | `Array.get!InternalBorrowed, [.erased,inst,_,_] =>
      .ok inst h w (some "index out of bounds")
    | _, _ => .refuse "unexpected"
  match run privateRead outOfBounds (stickyRcPolicy _) 40
      (start privateRead entry #[ptr 1,tagged 1] {heap}) with
  | some (.terminates tr 0 (.string "")) =>
    unless (publicTrace privateRead tr).map (·.report?) == #[some "index out of bounds"] do
      throwError "lost panic report from private array read"
  | _ => throwError "expected the captured Inhabited default after the report"
  for owned in [false,true] do
    let oracle : ExternalOracle .bits32 := fun q h w =>
      if q.name == `Array.get!InternalBorrowed && q.resultMode == .borrowed then
        .ok (ptr 0) (if owned then h.modify 0 (·.retain 1) else h) w
      else .refuse "unexpected"
    let mut st := start m entry #[ptr 1, tagged 0] {heap}
    let mut sawLoan := false
    let mut done := false
    for _ in [:40] do
      match step m (stickyRcPolicy _) oracle st with
      | .inr next =>
        if let .ret (.object (.heap 0)) .borrowed := next.control then
          let roots := next.roots m {}
          sawLoan := roots.borrowed.contains 0 && !roots.owned.contains 0
        st := next
      | .inl (.terminates _ _ (.string "a")) =>
        let expected := if owned then 3 else 2
        done := sawLoan && st.rt.heap[0]?.any (fun c => c.live && c.rc == expected) &&
          st.rt.heap[1]?.any (fun c => c.live && c.rc == 1)
        break
      | .inl _ => break
    unless done do throwError "incorrect result accounting in getS (owned={owned})"

-- A borrowed string has one ambient owner. ExplicitRC's inc acquires
-- another share. Construct the complete step judgment at this cut.
private def lend := sample (.inc x 1 true false (.return x)) {object := .string "a"}
private def acquired := sample (.return x) {object := .string "a", rc := 2}

example : step emptyModule (stickyRcPolicy _) deny lend = .inr acquired ∧
    HeapWF emptyModule acquired.rt {owned := [0,0]} := by
  let o : OpenSlots := fun _ _ => false
  let before : Roots := {owned := [0], borrowed := [0]}
  let after : Roots := {owned := [0,0]}
  have act : step emptyModule (stickyRcPolicy _) deny lend = .inr acquired := rfl
  have wf : emptyModule.WF .bits32 := checkModule_sound (by
    simp [checkModule,checkTypedImpureProgram,emptyModule,Module.ofProgram])
  have adm : ExternalOracle.Admissible emptyModule (deny (a := .bits32)) := by
    constructor
    · intro _ _ _ _ _ _ _ _ _ _ e; cases e
    · intro _ _ _ _ _ _ _ _; rfl
  have pre : Ownership emptyModule lend.rt before o := by
    have emp : Maintained emptyModule (#[] : Heap .bits32) o (fun _ => 0) := by
      refine ⟨?_,⟨fun _ => 0,?_⟩⟩
      · simp [Account,Paid,slotCount]
      · simp [Ordered]
    have old : Maintained emptyModule lend.rt.heap o before.shares := by
      have paid := Maintained.alloc (obj := HeapObject.string "a") (r := fun _ => 0)
        (by simpa [HeapObject.fields] using emp) (by trivial) (by intro j; rfl)
      have eq : before.shares = pay (fun _ => 0) (ptr 0) := by
        funext i; cases i <;> simp [before,Roots.shares,pay,ptr,Value.loc?]
      rw [eq]; exact paid
    apply old.ownership
    · exact ⟨fun _ mem => .inl mem,by simp [o]⟩
    · simp [Globals,lend,sample]
  have legal : StepUse emptyModule lend acquired o o before after := by
    refine ⟨⟨o,o,before.shares,after.shares,.refl,?_,.refl⟩,?_⟩
    · refine ⟨rfl,?_⟩
      intro v get
      have eq : Except.ok (ε := Fault) (ptr 0) = .ok v := get
      cases eq
      funext i; cases i <;> simp [before,after,Roots.shares,pay,ptr,Value.loc?]
    · exact ⟨by simp [acquired,sample,State.roots,savedRoots,after],by simp [o]⟩
  exact ⟨act,step_preserves wf adm pre legal act⟩

-- The mapO fast path moves the sole field out of the newest cell.
-- A saturated closure call allocates nothing and leaves that slot open.
private def mapModule : Module := {program := ⟨#[ident]⟩, metaOf := fun _ => {boxedABI := true}}
private def optionCell : HeapCell .bits32 := {object := .ctor ⟨1,#[ptr 1],#[],#[]⟩}
private def mapHeap : Heap .bits32 :=
  #[{object := .closure `plain 1 #[]},{object := .string "h"},optionCell]
private def mapApply : State .bits32 :=
  {control := .apply (ptr 0) #[ptr 1],rt.heap := mapHeap}
private def mapCall : State .bits32 :=
  {control := .call `plain #[ptr 1],rt.heap := mapHeap.modify 0 ({· with live := false, rc := 0})}
private def moved : OpenSlots := fun i j => i == 2 && j == 0
private def pending : Roots := {owned := [2]}

private theorem mapRights {rt : Runtime .bits32} {rs : Roots}
    (last : rt.heap[2]? = some optionCell) (noIn : slotCount rt.heap moved 2 = 0)
    (count : rs.owned.count 2 = 1) (loans : rs.borrowed = []) :
    Permissions rt.heap moved rs := by
  refine ⟨by simp [loans],fun i j op => ?_⟩
  simp [moved] at op
  obtain ⟨rfl,rfl⟩ := op
  refine ⟨count,noIn,by simp [loans],fun c eq => ?_⟩
  rw [last] at eq; cases eq; exact ⟨rfl,rfl,_,rfl,.inl (by decide)⟩

private theorem mapABI : boxedABI ident = true := by
  simp [boxedABI,ident,fn,param]; rfl

private theorem mapFind : mapModule.program.findDecl? `plain = some ident := by
  simp [mapModule,Program.findDecl?,ident,fn]

private theorem mapRoots : mapCall.roots mapModule pending = {owned := [1,2]} := by
  simp [mapCall,State.roots,savedRoots,Roots.arguments,mapFind,ident,fn,param]; rfl

private theorem mapPre : Ownership mapModule mapApply.rt (mapApply.roots mapModule pending) moved := by
  have paid : Account mapModule mapHeap moved ({owned := [1,0,2]} : Roots).shares := by
    intro i
    match i with
    | 0 => exact ⟨⟨ident,mapFind,mapABI,rfl,rfl,by decide,[],rfl⟩,.inr (.inr
        ⟨rfl,rfl,by decide,by decide,rfl⟩)⟩
    | 1 => exact ⟨trivial,.inr (.inr ⟨rfl,rfl,by decide,by decide,rfl⟩)⟩
    | 2 =>
      have layout : ObjectWF mapModule optionCell.object := by
        refine ⟨by decide,by decide,by decide,by decide,?_⟩
        simp; rfl
      exact ⟨layout,.inr (.inr ⟨rfl,rfl,by decide,by decide,rfl⟩)⟩
    | n+3 =>
      simp [mapHeap,Paid,Roots.shares,slotCount,List.range_succ,outgoing,
        HeapObject.fields,moved,optionCell]
  have forest : Forest mapHeap moved := by
    refine ⟨fun _ => 0,fun i c j v l old _ field cl _ => ?_⟩
    match i with
    | 0 | 1 => cases old; simp [mapHeap,HeapObject.fields] at field
    | 2 =>
      cases old
      cases j <;> first | contradiction | simp [optionCell,HeapObject.fields] at field
    | n+3 => simp [mapHeap] at old
  exact paid.ownership forest (mapRights (rt := mapApply.rt) rfl rfl rfl rfl) (by simp [mapApply,Globals])

#guard checkModule .bits32 mapModule
example :
    step mapModule (stickyRcPolicy _) deny mapApply = .inr mapCall ∧
    StepUse mapModule mapApply mapCall moved moved pending pending ∧
    (mapModule.WF .bits32 →
      Ownership mapModule mapCall.rt (mapCall.roots mapModule pending) moved) := by
  have act : step mapModule (stickyRcPolicy _) deny mapApply = .inr mapCall := by
    simp [step,advance,mapApply,applyClosure,mapHeap,ptr,Value.loc?,live,need,ensure,
      mapFind,mapABI,Except.bind,bind,pure,Except.pure] <;> rfl
  have adm : ExternalOracle.Admissible mapModule (deny (a := .bits32)) := by
    constructor
    · intro _ _ _ _ _ _ _ _ _ _ e; cases e
    · intro _ _ _ _ _ _ _ _; rfl
  have legal : StepUse mapModule mapApply mapCall moved moved pending pending := by
    refine ⟨⟨moved,moved,_,_,.refl,?_,.refl⟩,
      mapRights (rt := mapCall.rt) rfl rfl (by rw [mapRoots]; rfl) (by rw [mapRoots])⟩
    refine ⟨rfl,pending.shares,?_,?_,?_⟩
    · change ({owned := [1,0,2]} : Roots).shares = pay (give pending.shares [ptr 1]) (ptr 0)
      funext i; match i with
      | 0 | 1 => rfl
      | i+2 => simp [Roots.shares,pay,give,hits,ptr,Value.loc?,pending]
    · intro i ne
      have : i = 2 := by
        apply Classical.byContradiction
        intro neq; exact ne (by simp [Closed,moved,neq])
      subst i; decide
    · rw [mapRoots]; change ({owned := [1,2]} : Roots).shares = give pending.shares [ptr 1]
      funext i; simp [give,hits,ptr,Value.loc?,Roots.shares,pending,List.count_cons,Nat.add_comm]
  exact ⟨act,legal,fun wf => step_ownership wf adm mapPre legal act⟩

-- Capture the actual compiler path in addition to the small proof above.
def mapO (f : String → String) (x : Option String) : Option String :=
  match x with | some a => some (f a) | none => none
@[noinline] def mapId (s : String) : String := s
def mapEntry (x : Option String) : Option String := mapO mapId x

private def auditMap : CoreM Unit := do
  let art ← withoutModifyingEnv <| Fir.Compiler.Lcnf.compileEntry ``mapEntry #[]
  let m := Module.ofProgram art.program fun f =>
    if (art.program.findDecl? f).any (·.params.isEmpty) then {initClass := .closedLazy} else {}
  unless checkModule .bits32 m do throwError "unexpected mapO signature"
  let heap := mapHeap.setIfInBounds 0 {object := .closure (``mapId ++ `_boxed) 1 #[]}
  let mut st := start m ``mapO #[ptr 0,ptr 2] {heap}
  let mut seen := false
  for _ in [:60] do
    match step m (stickyRcPolicy _) deny st with
    | .inr next =>
      if let .apply (.object (.heap 0)) #[.object (.heap 1)] := st.control then
        seen := st.rt.heap == heap && next.rt.heap.size == 3 &&
          next.rt.heap[2]? == some optionCell && next.rt.heap[1]?.any (·.rc == 1)
      st := next
    | .inl (.terminates #[] 0 (.ctor 1 [.string "h"] _ _)) =>
      if seen && st.rt.heap.size == 3 && st.rt.heap[0]?.any (!·.live) &&
          st.rt.heap[1]?.any (·.rc == 1) && st.rt.heap[2]? == some optionCell then return
      break
    | .inl _ => break
  throwError "expected in-place mapO over the newest option"

private def ownedBounds (name : Name) (args : Array (Value .bits32)) : Request .bits32 :=
  ⟨name,#[],.tobject,args,false,⟨[]⟩,.owned⟩
private def oneArray : Heap .bits32 := #[{object := .array #[tagged 0]}]
#guard (ownedBounds `Array.get!Internal #[.erased,tagged 7,ptr 0,tagged 1]).boundsPanic oneArray
#guard (ownedBounds `Array.set! #[.erased,ptr 0,tagged 1,tagged 2]).boundsPanic oneArray
#guard !(ownedBounds `Array.set! #[.erased,ptr 0,tagged 0,tagged 2]).boundsPanic oneArray
example {m : Module} {rt : Runtime .bits32} {caller o v h w} {q : Request .bits32}
    (out : q.boundsPanic rt.heap) : ¬ LeafPost m rt caller q o v h w none :=
  fun post => by have e := post.bounds out; cases e


-- Check the actual artifacts used by the two cross-lane controls, then
-- independently check the compiler output at the same entry names.
open Fir.Compiler.VerticalSliceBits32 Fir.Compiler.ControlReusePreservedScalar in
run_cmd Lean.Elab.Command.liftCoreM do
  for (e,p) in [(sliceEntryName,sliceProgram),(reuseEntryName,reuseProgram)] do
    let art ← withoutModifyingEnv <| Fir.Compiler.Lcnf.compileEntry e #[]
    for a in [WordSize.bits32,.bits64] do
      for (label,code) in [("captured",p),("fresh",art.program)] do
        if let .error reason := checkTier1Ownership a (Module.ofProgram code) e then
          throwError "{label} {e} at {repr a} failed ownership checking with {reason}"

namespace Records
structure Cfg where
  name : String
  path : String
  n : Nat

def cfgSet (c : Cfg) (s : String) : Cfg := {c with name := s}

run_cmd Lean.Elab.Command.liftCoreM do
  let art ← withoutModifyingEnv <| Fir.Compiler.Lcnf.compileEntry ``cfgSet #[]
  for a in [WordSize.bits32,.bits64] do
    if let .error reason := checkTier1Ownership a (Module.ofProgram art.program) ``cfgSet then
      throwError "record update at {repr a} failed ownership checking with {reason}"
def cfgSize (c : Cfg) := c.name.length + c.n
def allEmpty : List String → Bool | [] => true | x :: xs => x.isEmpty && allEmpty xs
def total : List Nat → Nat | [] => 0 | x :: xs => x + total xs

inductive Tree where
  | leaf
  | node (l : Tree) (v : UInt32) (r : Tree)

def Tree.sum : Tree → UInt32 | .leaf => 0 | .node l v r => l.sum + v + r.sum
def Tree.depth : Tree → Nat | .leaf => 0 | .node l _ _ => l.depth + 1

run_cmd Lean.Elab.Command.liftCoreM do
  for e in [``cfgSize,``allEmpty,``total,``Tree.sum,``Tree.depth] do
    let art ← withoutModifyingEnv <| Fir.Compiler.Lcnf.compileEntry e #[]
    for a in [WordSize.bits32,.bits64] do
      if let .error reason := checkTier1Ownership a (Module.ofProgram art.program) e then
        throwError "field traversal {e} at {repr a} failed ownership checking with {reason}"

end Records

namespace Narrowing
@[noinline] def touch (s : String) := s.push 'a'
def fstOnly (p : String × String) : String := p.1
def fstPush (p : String × String) := touch p.1
def orElse (s : Option String) (d : String) := match s with | some s => s | none => d
def headD (xs : List String) (d : String) := match xs with | x :: _ => x | [] => d

run_cmd Lean.Elab.Command.liftCoreM do
  for e in [``fstOnly,``fstPush,``orElse,``headD] do
    let art ← withoutModifyingEnv <| Fir.Compiler.Lcnf.compileEntry e #[]
    for a in [WordSize.bits32,.bits64] do
      let m := Module.ofProgram art.program
      unless (checkTier1Ownership a m e).isOk && !(checkOwnership a m e).isOk do
        throwError "wrong representation verdict for {e} at {repr a}"

private def edge (ty : Expr) (jump : Bool) :=
  let k : Code := if jump then .jp ⟨j,`j,#[param y ty],ty,.return y⟩ (.jmp j #[.fvar x])
    else bindY ty (.fap `consume #[.fvar x])
  Module.ofProgram ⟨#[fn `narrow #[param x tobject] ty k,fn `consume #[param z ty] ty (.return z)]⟩
private def checkEdge (m : Module) (v : Value .bits32) (bad : Bool) :=
  (checkTier1Ownership .bits32 m `narrow).isOk && !(checkOwnership .bits32 m `narrow).isOk &&
  match run m deny (stickyRcPolicy _) 12
      (start m `narrow #[v] {heap := #[{object := .string "heap"}]}) with
  | some (.goesWrong #[]) => bad
  | some (.terminates ..) => !bad
  | _ => false
#guard checkEdge narrow (tagged 3) true
#guard checkEdge (edge object true) (tagged 3) true
#guard checkEdge (edge object false) (tagged 3) true
#guard checkEdge (edge object true) (ptr 0) false
#guard checkEdge (edge object false) (ptr 0) false
#guard checkEdge (edge LCNF.ImpureType.tagged false) (ptr 0) true
#guard checkEdge (edge LCNF.ImpureType.tagged true) (tagged 3) false
end Narrowing

namespace TransferTests
private def moduleFor (body : Code) :=
  Module.ofProgram ⟨#[fn `exchange #[param x object,param y object] tobject body]⟩
private def w : FVarId := ⟨`w⟩
private def box (k : Code) : Code :=
  .let ⟨z,`z,object,.ctor spill #[.fvar x]⟩ (.let ⟨w,`w,object,.oproj 0 z⟩ k)
private def swap := moduleFor (box
  (.oset z 0 (.fvar y) (.dec z 1 false false (some 1) (.return w))))
private def detach := moduleFor (box (.del z (.dec y 1 false false none (.return w))))
private def shape : Runtime .bits32 :=
  {heap := #[{object := .string "old"},{object := .string "new"}]}
private def original (m : Module) :=
  match run m deny (stickyRcPolicy .bits32) 12 (start m `exchange #[ptr 0,ptr 1] shape) with
  | some (.terminates #[] 0 (.string "old")) => true
  | _ => false
#guard (checkTier1Ownership .bits32 swap `exchange).isOk && original swap
#guard (checkTier1Ownership .bits64 detach `exchange).isOk
#guard (checkTier1Ownership .bits32 detach `exchange).isOk && original detach
#guard !(checkTier1Ownership .bits32 (moduleFor (box
  (.oset z 0 (.fvar z) (.return w)))) `exchange).isOk
#guard !(checkTier1Ownership .bits32 (moduleFor (box
  (.oset z 1 (.fvar y) (.return w)))) `exchange).isOk
#guard !(checkTier1Ownership .bits32
  (moduleFor (.del x (.return y))) `exchange).isOk
#guard !(checkTier1Ownership .bits32 (moduleFor
  (.let ⟨z,`z,object,.ctor pair #[.fvar x,.fvar y]⟩
    (.let ⟨w,`w,object,.oproj 0 z⟩ (.del z (.return w))))) `exchange).isOk

private def emptyRow := Module.ofProgram ⟨#[fn `emptyRow #[param x uint8] uint8
  (.let ⟨y,`y,object,.ctor {spill with size := 0, ssize := 1} #[]⟩
    (.sset y 0 0 x uint8 (.setTag y 1 (.del y (.return x)))))]⟩
#guard (checkTier1Ownership .bits32 emptyRow `emptyRow).isOk
#guard (match run emptyRow deny (stickyRcPolicy .bits32) 10
  (start emptyRow `emptyRow #[.scalar (.uint8 7)]) with
  | some (.terminates #[] 0 (.scalar (.uint8 7))) => true
  | _ => false)

private def query := Module.ofProgram ⟨#[fn `query #[param x object true] uint8 (bindY uint8 (.isShared x))]⟩
#guard (checkTier1Ownership .bits32 query `query).isOk
private def owner := Module.ofProgram ⟨#[constant,fn `data #[param x tobject true] object
  (.let ⟨y,`y,object,.fap `constant #[]⟩ (.inc y 2 false true
    (bindYPair y)))]⟩ fun f => if f == `constant then {initClass := .closedLazy} else {}
where
  bindYPair (v : FVarId) : Code :=
    .let ⟨z,`z,object,.ctor pair #[.fvar v,.fvar v]⟩ (.return z)
#guard (checkTier1Ownership .bits32 owner `data).isOk
end TransferTests

namespace Flow
private def wrap (k : Code) := Module.ofProgram ⟨#[unary k]⟩
private def send := wrap (.jp ⟨j,`j,#[param y tobject],tobject,.return y⟩ (.jmp j #[.fvar x]))
private def missing := wrap (.jp ⟨j,`j,#[],tobject,.return x⟩
  (.let ⟨y,`y,object,.ctor spill #[.fvar x]⟩ (.jmp j #[])))
private def choose (alts : Array (LCNF.Alt .impure)) :=
  Module.ofProgram ⟨#[fn `test #[param x uint8] uint8 (.cases ⟨`Bool,uint8,x,alts⟩)]⟩
#guard (checkOwnership .bits32 send `test).isOk
#guard (checkTier1Ownership .bits32 send `test).isOk
#guard !(checkTier1Ownership .bits32 missing `test).isOk
#guard (checkOwnership .bits32 (choose #[.default (.return x)]) `test).isOk
#guard !(checkOwnership .bits32 (choose #[]) `test).isOk
#guard (checkTier1Ownership .bits32 (choose #[]) `test).isOk
#guard !(checkOwnership .bits32 (wrap (.unreach tobject)) `test).isOk
#guard (checkTier1Ownership .bits32 (wrap (.unreach tobject)) `test).isOk
#guard !(checkTier1Ownership .bits32 (wrap (.cases ⟨`T,tobject,x,
  #[.default (.dec x 1 true false none (.return x))]⟩)) `test).isOk
-- Two jumps to the same body but different residual captures. A cached
-- proof of the first return cannot justify the second return after dec.
private def stale := Module.ofProgram ⟨#[fn `test #[param x object,param y uint8] object
  (.jp ⟨j,`j,#[],object,.return x⟩ (.cases ⟨`Bool,object,y,#[
    .ctorAlt ⟨`Bool.false,0,0,0,0⟩ (.jmp j #[]),
    .default (.dec x 1 false false none (.jmp j #[]))]⟩))]⟩
#guard checkModule .bits32 stale
#guard !(checkTier1Ownership .bits32 stale `test).isOk

-- Linear lexical join chain. A traversal without context caching visits
-- the last continuation 2^20 times.
macro "joinChain%" n:num a:ident : term => do
  let mut t ← `($a)
  for _ in [0:n.getNat] do t ← `(let $a := if $a < 7 then $a * 3 + 1 else $a - 5; $t)
  return t

def branchChain (a : UInt32) : UInt32 := joinChain% 20 a
run_cmd Lean.Elab.Command.liftCoreM do
  let art ← withoutModifyingEnv <| Fir.Compiler.Lcnf.compileEntry ``branchChain #[]
  unless (checkTier1Ownership .bits32 (Module.ofProgram art.program) ``branchChain).isOk do
    throwError "join chain rejected"
end Flow

namespace Recursion

/-! Positive and negative control programs. Only the compiler input spin
is partial. No control evaluates spin or assumes that its call returns. -/
private def name (i : Nat) := Name.num `chain i
private def decl (i : Nat) (k : Code) (b := false) := fn (name i) #[param x object b] object k
private def call (i : Nat) (k : Code) : Code :=
  .let ⟨y,`y,object,.fap (name i) #[.fvar x]⟩ k
private def one (k : Code) (b := false) := Module.ofProgram ⟨#[decl 0 k b]⟩
private def mutualCalls := Module.ofProgram ⟨#[decl 0 (call 1 (.return y)),decl 1 (call 0 (.return y))]⟩
private def verdict (m : Module) : String :=
  match checkOwnership .bits32 m (name 0) with | .ok _ => "ok" | .error why => why

#guard verdict (one (call 0 (.return y))) == "ok"
#guard verdict mutualCalls == "ok"
#guard verdict (one (call 0 (.return x))) == "return without ownership"
#guard verdict (one (.inc x 1 false false (call 0 (.return y)))) == "outstanding shares"
#guard verdict (one (.inc x 1 false false (call 0 (.dec y 1 false false none (.return x))))) == "ok"
#guard verdict (one (.inc x 1 false false (.return x)) true) == "ok"
#guard verdict (one (.inc x 2 false false (.return x)) true) == "outstanding shares"
#guard verdict (one (.inc x 1 false false (.dec x 1 false false none (.return x))) true) ==
  "return without ownership"
#guard verdict (one (.return x) true) == "return without ownership"

-- A field loan can flow through a read-only tail call. Returning it
-- directly, or forgetting an acquired share before the next call, fails.
private def descend (k : Code) := one (.let ⟨j,`field,object,.oproj 0 x⟩ k) true
private def loop : Code := .let ⟨y,`y,object,.fap (name 0) #[.fvar j]⟩ (.return y)
#guard (checkTier1Ownership .bits32 (descend loop) (name 0)).isOk
#guard !(checkTier1Ownership .bits32 (descend (.return j)) (name 0)).isOk
#guard !(checkTier1Ownership .bits32 (descend (.inc j 1 false false loop)) (name 0)).isOk

-- A second projection may intervene before the retain. Returning the
-- first field after releasing its parent requires exactly its own share.
private def delayed (field : FVarId) (count : Nat) := one
  (.let ⟨j,`first,object,.oproj 0 x⟩ (.let ⟨y,`second,object,.oproj 1 x⟩
    (.inc field count false false (.dec x 1 false false none (.return j)))))

#guard [WordSize.bits32,.bits64].all fun a =>
  (checkTier1Ownership a (delayed j 1) (name 0)).isOk &&
    checkModule a (delayed y 1) && !(checkTier1Ownership a (delayed y 1) (name 0)).isOk &&
    checkModule a (delayed j 2) && !(checkTier1Ownership a (delayed j 2) (name 0)).isOk

-- Two calls per level. Unfolding the callee at each site would take 2^200 visits.
private def chain (n : Nat) : Module := Module.ofProgram ⟨Id.run do
  let mut ds := #[decl 0 (.return x)]
  let z : FVarId := ⟨`z⟩
  for i in [0:n] do
    ds := ds.push (decl (i+1) (call i
      (.let ⟨z,`z,object,.fap (name i) #[.fvar y]⟩ (.return z))))
  return ds⟩

#guard (checkOwnership .bits32 (chain 200) (name 200)).isOk

@[noinline] partial def spin (s : String) : String := spin (s.push 'a')
def loanReuse (s : @& String) : String × Nat := let t := s.push 'a'; (t, s.length)

run_cmd Lean.Elab.Command.liftCoreM do
  for entry in [``spin,``loanReuse] do
    let art ← withoutModifyingEnv <| Fir.Compiler.Lcnf.compileEntry entry #[]
    for a in [WordSize.bits32,.bits64] do
      if let .error why := checkOwnership a (Module.ofProgram art.program) entry then
        throwError "ownership rejected {entry} at {repr a} on {why}"

end Recursion

private def rejection (a : WordSize) (p : ImpureProgram) : String := Id.run do
  if !(decide (p.decls.toList.Pairwise fun x y => x.name ≠ y.name)) then return "duplicate"
  for d in p.decls do
    if !ImpureHygiene.declHygienic d then return s!"hygiene: {d.name}"
  for d in p.decls do
    if let .error why := Check.declaration a .leanC p d then return s!"{why}: {d.name}"
  return "unclassified"

/-- Use the same empty schedule and lazy nullary metadata as the other
capture tests. The artifact supplies a program without init metadata. -/
private def ownership (a : WordSize) (p : ImpureProgram) (entry : Name) : String × String :=
  let m := Module.ofProgram p fun f =>
    if (p.findDecl? f).any (·.params.isEmpty) then {initClass := .closedLazy} else {}
  let verdict := fun tier => match checkWith tier a m entry with
    | .ok _ => "accepted"
    | .error why => why
  (verdict false,verdict true)

/- Count syntactic features throughout the statically reachable declaration
graph. Even an arm not selected by any test input contributes to the count. -/
mutual
private def features : Code → List String
  | .let d k =>
    let localFeatures := match d.value with
      | .ctor i _ => if i.isRef then ["heap constructor"] else []
      | .oproj .. | .sproj .. | .uproj .. => ["projection"]
      | .unbox .. => ["unbox"]
      | .isShared .. => ["sharing test"]
      | _ => []
    localFeatures ++ features k
  | .jp d k => "join" :: (features d.value ++ features k)
  | .cases cs => "branch" :: armFeatures cs.alts.toList
  | .inc _ _ _ p k => "RC" :: ((if p then ["persistent RC"] else []) ++ features k)
  | .dec _ _ _ p size k =>
    "RC" :: ((if p then ["persistent RC"] else []) ++
      (if size.isSome then ["sized release"] else []) ++ features k)
  | .oset (k:=k) .. | .uset (k:=k) .. | .sset (k:=k) .. | .setTag (k:=k) .. |
    .del (k:=k) .. => "destructive update" :: features k
  | _ => []
termination_by k => sizeOf k
decreasing_by
  all_goals simp_all <;> try omega
  all_goals first
    | cases d; simp_wf; simp only [LCNF.FunDecl.value]; omega
    | rcases cs with ⟨_,_,_,⟨alts⟩⟩; simp_all [LCNF.Cases.alts]; omega

private def armFeatures : List (LCNF.Alt .impure) → List String
  | [] => []
  | alt :: rest => features alt.getCode ++ armFeatures rest
termination_by xs => sizeOf xs
decreasing_by all_goals first | omega | cases alt <;> simp [LCNF.Alt.getCode] <;> omega
end

private def composition (p : ImpureProgram) (entry : Name) : List String := Id.run do
  let m := Module.ofProgram p
  let fuel := p.decls.size+1
  let mut found := []
  for f in RC.reach m fuel [entry] [entry] do
    let some d := p.findDecl? f | continue
    match d.value with
    | .extern _ => found := "import" :: found
    | .code k =>
      if f != entry then found := "multi-declaration" :: found
      let targets := RC.callees k
      if (RC.reach m fuel targets targets).contains f then found := "recursion" :: found
      if targets.any (fun g => (p.findDecl? g).any (·.params.isEmpty)) then
        found := "constant call" :: found
      found := features k ++ found
  if !found.contains "RC" && !found.contains "heap constructor" then
    found := "neither RC nor heap constructor" :: found
  return found.eraseDups

private def reportOwnership (label : String) (expected : Nat × Nat)
    (results : List (String × Nat × List String)) : CoreM Unit := do
  let total := fun (rs : List (String × Nat × List String)) => (rs.length,(rs.map (·.2.1)).sum)
  let accepted := results.filter (·.1 == "accepted")
  let report := fun (what : String) (n : Nat × Nat) =>
    IO.println s!"{label} bits32/bits64 | {what} | {n.1} | {n.2}"
  IO.println s!"{label} bits32/bits64 | result | entries | cases"
  report "accepted" (total accepted)
  report "rejected" (total (results.filter (·.1 != "accepted")))
  for why in (results.map Prod.fst).eraseDups do
    if why != "accepted" then report why (total (results.filter (·.1 == why)))
  for feature in ["branch","join","recursion","RC","persistent RC","sized release",
      "heap constructor","projection","unbox","sharing test","destructive update","import",
      "multi-declaration","constant call","neither RC nor heap constructor"] do
    report ("accepted with " ++ feature) (total (accepted.filter (·.2.2.contains feature)))
  unless total accepted == expected && total results == (443,725) do
    throwError "review ownership coverage for {label}"

-- Exercise both paths into the same reuse join in a real capture.
-- The replacement allocation adds a cell only on the shared path.
private def packedRun (a : WordSize) (m : Module) (entry : Name)
    (policy : ExclusivityPolicy a) (cells : Nat) : Bool := Id.run do
  let mut st := start m entry #[.scalar (.uint32 4294967295)]
  for _ in [:60] do
    match step m policy deny st with
    | .inr next => st := next
    | .inl (.terminates #[] 0 (.scalar (.uint32 y))) =>
      return y == 4294967295 && st.rt.heap.size == cells && st.rt.heap.all (!·.live)
    | .inl _ => return false
  return false

/-- Check both positions independently. The unrelated entry cannot pull in
the implementation transitively and hide a dropped dependency. -/
private def auditImplementedBy : CoreM Unit := do
  let alias := ``Fir.Validation.Corpus.Source.record
  let impl := ``Fir.Validation.Corpus.NativeEffects.recordImpl
  let other := ``Fir.Validation.Corpus.Source.idUInt64
  for (entry,deps,expected) in [(alias,#[],impl), (other,#[alias],other),
      (alias,#[impl,alias],impl)] do
    let art ← withoutModifyingEnv <| Fir.Compiler.Lcnf.compileEntry entry deps
    unless art.entry == expected && art.program.contains expected &&
        (art.program.decls.filter (·.name == impl)).size == 1 do
      throwError "incomplete implemented_by capture at {entry}"

/-- Audit each distinct capture once, isolating compiler state across entries. -/
def audit : CoreM Unit := do
  auditImplementedBy
  auditReport
  auditBorrow
  auditMap
  let cases := Fir.Validation.Corpus.cases
  let mut seen : List (Name × Array Name) := []
  let mut pass32 := 0
  let mut pass64 := 0
  let mut strict := []
  let mut results := []
  for c in cases do
    let key := (c.entry,c.dependencies)
    if seen.contains key then continue
    seen := key :: seen
    let art ← withoutModifyingEnv <| Fir.Compiler.Lcnf.compileEntry c.entry c.dependencies
    let env ← getEnv
    unless art.program.contains c.entry && c.dependencies.all (fun n =>
        art.program.contains n || (Lean.Compiler.getImplementedBy? env n).any art.program.contains) do
      throwError "incomplete capture at {c.id}"
    if c.entry == ``Fir.Validation.Corpus.Source.packedPreserve then
      let m := Module.ofProgram art.program
      for a in [WordSize.bits32,.bits64] do
        unless (checkTier1Ownership a m c.entry).isOk &&
            packedRun a m c.entry (stickyRcPolicy a) 1 && packedRun a m c.entry (alwaysShared a) 2 do
          throwError "expanded reset did not preserve the scalar field at {repr a}"
    let own32 := ownership .bits32 art.program c.entry
    let own64 := ownership .bits64 art.program c.entry
    unless own32 == own64 do
      throwError "ownership differs at {c.id}: bits32 {own32}, bits64 {own64}"
    -- Ownership is a property of the entry. All argument cases sharing the
    -- same capture receive its classification, independently of their data.
    let count := (cases.filter fun q => (q.entry,q.dependencies) == key).size
    let tags := composition art.program c.entry
    strict := (own32.1,count,tags) :: strict
    results := (own32.2,count,tags) :: results
    let ok32 := checkTypedImpureProgram .bits32 .leanC art.program
    let ok64 := checkTypedImpureProgram .bits64 .leanC art.program
    if ok32 then pass32 := pass32 + 1
    if ok64 then pass64 := pass64 + 1
    if !ok32 || !ok64 then
      let why := fun a ok => if ok then "ok" else rejection a art.program
      IO.println s!"REJECT {c.id} | {why .bits32 ok32} | {why .bits64 ok64}"
  IO.println s!"Final Impure LCNF ({seen.length} entries, {cases.size} cases): bits32 {pass32}, bits64 {pass64}"
  reportOwnership "Strict" (326,560) strict.reverse
  reportOwnership "Tier 1" (394,640) results.reverse
  unless seen.length == 443 && (seen.map Prod.fst).eraseDups.length == 443 &&
      pass32 == seen.length && pass64 == seen.length do
    throwError "review capture set and checker coverage"

end Fir.LeanIR.Spec.Tests
run_cmd Lean.Elab.Command.liftCoreM Fir.LeanIR.Spec.Tests.audit
