module

public import Fir.LeanIR.Spec.Model
import Fir.LeanIR.CoreBodies

/-!
# Structural check of a captured program

A type system for the finite `ImpureType`: every variable is in scope, calls are
saturated, layouts fit the object header, and scalar types agree. `Module.WF`
collects what the theorems need, and `checkModule` decides it.

The check does not make a run safe. Impure types do not say which constructor or
which kind of object a value is, and they do not track ownership. The second is
the task of `checkOwnership`.
-/

@[expose] public section
namespace Fir.LeanIR.Spec

open Lean Lean.Compiler

namespace Check

abbrev Result := Except String Unit
structure Context where
  arch : WordSize
  limits : ObjectLayoutLimits
  program : ImpureProgram
  result : ImpureType
  vars : List (FVarId × ImpureType) := []
  /-- Each lexical join independently records whether jumps need a reset witness. -/
  joins : List (FVarId × (Array Param × Bool)) := []
  persistent : List FVarId := []
  /-- A flag, and the object that `isShared` tested to compute it. -/
  tested : List (FVarId × FVarId) := []
  /-- A variable, and its tag in the current branch. -/
  known : List (FVarId × Nat) := []
  /-- The flag and the object of an expanded reset, inside its join point. -/
  tokens : List (FVarId × FVarId) := []

def requireThat (b : Bool) (reason : String) : Result :=
  if b then .ok () else .error reason

/-- What follows a requirement that holds. -/
theorem after_require {β : Type} {c : Bool} {msg : String} {k : Unit → Except String β} {b : β}
    (ok : (requireThat c msg >>= k) = .ok b) : k () = .ok b := by
  cases c with
  | true => exact ok
  | false => cases ok

def classify (e : Expr) : Except String ImpureType :=
  match ImpureType.ofExpr? e with | some t => .ok t | none => .error "unclassified type"

def Context.addParams (g : Context) (ps : Array Param) : Except String Context := do
  let vars ← ps.foldlM (init := g.vars) fun vs p => do
    return (p.fvarId, ← classify p.type) :: vs
  return { g with vars }

def Context.get (g : Context) (x : FVarId) : Except String ImpureType :=
  match g.vars.lookup x with | some t => .ok t | none => .error "unbound variable"

def Context.arg (g : Context) : Arg → Except String ImpureType
  | .erased => .ok .erased
  | .fvar x => g.get x

/-- C passes the same word here. On each such edge, the parameter binder
or declaration return must check the actual representation dynamically. -/
def narrows (actual expected : ImpureType) : Bool :=
  actual == .tobject && (expected == .object || expected == .tagged)

/-- Dropping a physical argument does not allow losing an owned heap share.
The machine checks immediacy before canonicalizing an erased or void slot. -/
def fits (actual expected : ImpureType) : Bool :=
  actual.refines expected || narrows actual expected ||
    (actual.isObjectField && (expected == .erased || expected == .void))

def Context.args (g : Context) (ps : Array Param) (xs : Array Arg) : Result := do
  requireThat (xs.size == ps.size) "arity"
  for x in xs, p in ps do
    let actual ← g.arg x
    let expected ← classify p.type
    requireThat (fits actual expected) s!"argument type {repr actual} → {repr expected}"

def Context.objects (g : Context) (xs : Array Arg) : Result := do
  for x in xs do requireThat (← g.arg x).isObjectField "unboxed field"

def mayHeap (ty : ImpureType) : Bool := ty == .object || ty == .tobject

def Context.heap (g : Context) (x : FVarId) : Result := do
  requireThat (mayHeap (← g.get x)) "heap operand"

/-- Narrow only from the actual instruction, never from the expected type. -/
def produced (a : WordSize) (v : LCNF.LetValue .impure) (fallback : ImpureType) : ImpureType :=
  match v with
  | .lit (.nat n) => if n ≤ a.maxTaggedPayload then .tagged else .object
  | .box e _ =>
    match ImpureType.ofExpr? e with
    | some (.scalar t) => if t.boxIsTagged a then .tagged else .object
    | _ => fallback
  | .ctor i _ => ImpureType.ofCtor i
  | .pap .. => .object
  | _ => fallback

def callResult (a : WordSize) (d : Decl) : Except String ImpureType := do
  let t ← classify d.type
  if t == .tobject && d.params.isEmpty then
    if let .code (.let x (.return id)) := d.value then
      if x.fvarId == id then return produced a x.value t
  return t

/-- Only an erased value or a direct call can give a variable the erased or void type.
Lean drops any other instruction whose result is irrelevant. -/
def mayErase : LCNF.LetValue .impure → Bool
  | .erased | .fap .. => true
  | _ => false

def letDecl (g : Context) (ty : ImpureType) (v : LCNF.LetValue .impure) : Result := do
  requireThat (mayErase v || !(ty == .erased || ty == .void)) "erased result"
  let expect := fun actual => requireThat (fits actual ty) s!"let result {repr actual} → {repr ty}"
  match v with
  | .reset .. | .reuse .. => throw "raw reset/reuse"
  | .lit (.nat n) => expect (if n ≤ g.arch.maxTaggedPayload then .tagged else .object)
  | .lit l => expect (ImpureType.ofLiteral l)
  | .erased => requireThat (ty == .tagged || fits .erased ty) "erasure"
  | .ctor info xs =>
    requireThat (layoutFits g.arch g.limits info && xs.size == info.size) "constructor layout"
    g.objects xs
    expect (ImpureType.ofCtor info)
  | .oproj _ x => g.heap x; requireThat ty.isObjectField "object projection"
  | .uproj _ x => g.heap x; expect (.scalar .usize)
  | .sproj _ _ x =>
    g.heap x
    requireThat (ty.isScalar && ty != .scalar .usize) "scalar projection"
  | .box e x =>
    let t ← classify e
    let .scalar st := t | throw "box annotation"
    requireThat ((← g.get x) == t) "box operand"
    expect (if st.boxIsTagged g.arch then .tagged else .object)
  | .unbox x =>
    requireThat ((← g.get x).isObjectLike && ty.isScalar) "unbox"
  | .isShared x =>
    requireThat ((← g.get x) == .object) "isShared needs definite heap"
    expect (.scalar .uint8)
  | .fap f xs =>
    let some d := g.program.findDecl? f | throw "unknown fap"
    g.args d.params xs
    expect (← callResult g.arch d)
  | .pap f xs =>
    let some d := g.program.findDecl? f | throw "unknown pap"
    requireThat (boxedABI d && xs.size < d.params.size) "pap signature"
    g.args (d.params.extract 0 xs.size) xs
    expect .object
  | .fvar x xs =>
    requireThat (!xs.isEmpty && ty.isObjectField) "indirect application"
    g.heap x
    g.objects xs

def normalized (g : Context) (alts : List (LCNF.Alt .impure)) : Bool :=
  go [] alts
where
  go (seen : List Nat) : List (LCNF.Alt .impure) → Bool
    | [] => true
    | .default _ :: rest => rest.isEmpty
    | .ctorAlt info _ :: rest =>
      !seen.contains info.cidx && layoutFits g.arch g.limits info && go (info.cidx :: seen) rest

def resetParams (ps : Array Param) : Bool :=
  match ps.toList with
  | [x,b] => ImpureType.ofExpr? x.type == some .tobject &&
      ImpureType.ofExpr? b.type == some (.scalar .uint8)
  | _ => false

def Context.jump (g : Context) (ps : Array Param) (reset : Bool) (xs : Array Arg) : Result := do
  g.args ps xs
  if reset then
    let [v, .fvar b] := xs.toList | throw "reset flag"
    let some orig := g.tested.lookup b | throw "reset test"
    match g.known.lookup b, v with
    | some 0, .fvar x => requireThat (x == orig) "reset owner"
    | some 1, .erased => pure ()
    | _, _ => throw "uncorrelated reset jump"

def Context.branch (g : Context) (x : FVarId) (idx : Nat) (isRef : Bool) : Context :=
  let vars := if g.vars.lookup x == some .tobject && isRef then (x,.object) :: g.vars
              else g.vars
  let vars := match g.tokens.lookup x, idx with
    | some owner, 0 => (owner,.object) :: vars
    | _, _ => vars
  { g with vars, known := (x,idx) :: g.known }

mutual
def code (g : Context) : Code → Result
  | .let d k => do
    let t ← classify d.type
    letDecl g t d.value
    let tested := match d.value with
      | .isShared x => (d.fvarId,x) :: g.tested
      | _ => g.tested
    -- A successful projection witnesses the base (not the projected value)
    -- as a heap reference on every path reaching the continuation.
    let vars := match d.value with
      | .oproj _ x | .uproj _ x | .sproj _ _ x => (x,.object) :: g.vars
      | _ => g.vars
    let persistent := if d.value.isPersistent then d.fvarId :: g.persistent else g.persistent
    code { g with vars := (d.fvarId,produced g.arch d.value t) :: vars, tested, persistent } k
  | .jp d k => do
    requireThat ((← classify d.type) == g.result) "join result"
    let body ← g.addParams d.params
    -- `ExpandResetReuse` passes an object and its `isShared` flag to a join point.
    -- The object is a heap reference there only when the flag is 0. If the body
    -- needs this, check it again with the relation, which each jump must supply.
    let reset ← match code body d.value with
      | .ok () => pure false
      | .error first => do
        unless resetParams d.params do throw first
        let [x,b] := d.params.toList | throw first
        let refined := { body with tokens := (b.fvarId,x.fvarId) :: body.tokens }
        match code refined d.value with
        | .ok () => pure true
        | .error _ => throw first
    code { g with joins := (d.fvarId,d.params,reset) :: g.joins } k
  | .jmp j xs => do
    let some (ps,reset) := g.joins.lookup j | throw "out of scope join"
    g.jump ps reset xs
  | .cases cs => do
    requireThat ((← classify cs.resultType) == g.result &&
      (← g.get cs.discr).isValidCasesDiscr && normalized g cs.alts.toList) "cases"
    alternatives g cs.discr none cs.alts.toList
  | .return x => do requireThat (fits (← g.get x) g.result) "return type"
  | .unreach t => do requireThat ((← classify t) == g.result) "unreach type"
  | .oset x _ y k => do
    g.heap x
    requireThat (← g.arg y).isObjectField "oset field"
    code g k
  | .uset x _ y k => do
    g.heap x
    requireThat ((← g.get y) == .scalar .usize) "uset field"
    code g k
  | .sset x _ _ y e k => do
    g.heap x
    let t ← classify e
    requireThat (t.isScalar && t != .scalar .usize && t == (← g.get y)) "sset field"
    code g k
  | .setTag x tag k => do
    g.heap x
    requireThat (tag ≤ g.limits.maxHeapCtorTag) "setTag"
    code g k
  | .del x k => do
    requireThat (← g.get x).isObjectField "del"
    code g k
  | .inc x n check persistent k => do
    requireThat (!persistent || g.persistent.contains x) "unjustified persistent inc"
    let t ← g.get x
    requireThat (n > 0 && t.isObjectField && (check || mayHeap t)) "inc"
    code g k
  | .dec x n check persistent count k => do
    requireThat (!persistent || g.persistent.contains x) "unjustified persistent dec"
    let t ← g.get x
    requireThat (n == 1 && t.isObjectField && (check || mayHeap t)) "dec"
    if let some m := count then
      requireThat (t == .object && m ≤ g.limits.maxObjectFields) "known dec needs definite heap"
    code g k
termination_by c => sizeOf c
decreasing_by
  all_goals simp_all <;> try omega
  all_goals first
    | cases d; simp_wf; simp only [CoreBodies.funDecl_value_mk]; omega
    | rcases cs with ⟨_,_,_,⟨alts⟩⟩; simp_all [CoreBodies.cases_alts_mk]; omega

def alternatives (g : Context) (x : FVarId) (fallback : Option Nat) :
    List (LCNF.Alt .impure) → Result
  | [] => .ok ()
  | .ctorAlt i b :: rest => do
    code (g.branch x i.cidx i.isRef) b
    -- Only a proven isShared flag is binary. On a trailing default the
    -- complementary tag is then known, even after reset expansion.
    let binary := (g.tested.lookup x).isSome || (g.tokens.lookup x).isSome
    let alt := if binary && i.cidx ≤ 1 then some (1 - i.cidx) else fallback
    alternatives g x alt rest
  | .default b :: rest => do
    let ctx := match fallback with | some n => g.branch x n false | none => g
    code ctx b
    alternatives g x fallback rest
termination_by xs => sizeOf xs
decreasing_by all_goals simp_all <;> omega
end

/-- Imported Lean signatures and initialization slots are not C calls.
An actual nullary external would emit a call through a data symbol. -/
def globalStub (attr : ExternAttrData) : Bool :=
  attr.entries matches [] | [.opaque]

def declaration (a : WordSize) (limits : ObjectLayoutLimits) (p : ImpureProgram)
    (d : Decl) : Result := do
  let result ← classify d.type
  let g ← Context.addParams { arch := a, limits, program := p, result } d.params
  match d.value with
  | .extern attr => requireThat (!d.params.isEmpty || globalStub attr) "nullary external"
  | .code body => code g body

end Check

/-- A successful declaration exposes the classified return type, parameter
environment and the checked body at that environment. No second traversal
of the code is needed to recover which typing rule justified it. -/
def TypedDecl (a : WordSize) (limits : ObjectLayoutLimits) (p : ImpureProgram)
    (d : Decl) : Prop :=
  ∃ t g, ImpureType.ofExpr? d.type = some t ∧
    Check.Context.addParams { arch := a, limits, program := p, result := t } d.params = .ok g ∧
    match d.value with
    | .extern attr => 0 < d.params.size ∨ Check.globalStub attr = true
    | .code k => Check.code g k = .ok ()

theorem Check.declaration_sound {a lim p d}
    (ok : (Check.declaration a lim p d).isOk = true) : TypedDecl a lim p d := by
  unfold Check.declaration Check.classify at ok
  cases et : ImpureType.ofExpr? d.type with
  | none => rw [et] at ok; contradiction
  | some t =>
    rw [et] at ok
    cases eg : Check.Context.addParams { arch := a, limits := lim, program := p, result := t }
        d.params with
    | error _ => simp [bind, Except.bind, eg, Except.isOk, Except.toBool] at ok
    | ok g =>
      refine ⟨t, g, et, eg, ?_⟩
      cases eb : d.value with
      | extern attr =>
        simp [bind, Except.bind, eg, eb, Check.requireThat, Except.isOk, Array.isEmpty] at ok ⊢
        split at ok <;> try contradiction
        rename_i h
        exact h.imp_left (fun ne => Nat.pos_of_ne_zero (fun h => by simp_all))
      | code k =>
        simp [bind, Except.bind, eg, eb] at ok ⊢
        cases ek : Check.code g k with
        | ok u => cases u; rfl
        | error _ => rw [ek] at ok; contradiction

/-- Structural acceptance. This deliberately does not assert dynamic safety. -/
structure TypedImpureProgram (arch : WordSize) (p : ImpureProgram)
    (limits : ObjectLayoutLimits := .leanC) : Prop where
  names : p.NamesUnique
  hygiene : p.ImpureHygienic
  declarations : ∀ d ∈ p.decls, TypedDecl arch limits p d

def checkTypedImpureProgram (arch : WordSize) (limits : ObjectLayoutLimits)
    (p : ImpureProgram) : Bool :=
  decide (p.decls.toList.Pairwise fun x y => x.name ≠ y.name) &&
    p.decls.all ImpureHygiene.declHygienic &&
    p.decls.all fun d => (Check.declaration arch limits p d).isOk

theorem checkTypedImpureProgram_sound {arch limits p}
    (ok : checkTypedImpureProgram arch limits p = true) :
    TypedImpureProgram arch p limits := by
  unfold checkTypedImpureProgram at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨hn, hh⟩, hd⟩ := ok
  refine ⟨(by unfold Program.NamesUnique; exact of_decide_eq_true hn), hh, fun d mem => ?_⟩
  exact Check.declaration_sound (Array.all_eq_true_iff_forall_mem.mp hd d mem)

def DeclMeta.scheduled (md : DeclMeta) : Bool :=
  match md.initClass with
  | .closedLazy => md.eager
  | .ioInit | .initEffect | .moduleInit => true
  | .simpleGround | .regular => false

/-- The capture boundary owns the classification and the import order.
A nullary reference denotes permanent data. Initializer functions themselves
are callable only by the schedule when they have no parameters. -/
def Module.validDecl (m : Module) (d : Decl) : Bool := Id.run do
  let md := m.metaOf d.name
  if md.resultMode != resultModeFor d.name then return false
  if md.resultMode == .borrowed && !(d.value matches .extern _) then return false
  if md.boxedABI != boxedABI d || (md.eager && md.initClass != .closedLazy) then return false
  if md.initializer?.isSome != (md.initClass == .ioInit) then return false
  let scheduled := m.initOrder.contains d.name
  match md.initClass with
  | .regular => return !d.params.isEmpty && !scheduled
  | .simpleGround | .closedLazy => return d.params.isEmpty && scheduled == md.scheduled
  | .ioInit =>
    let some f := md.initializer? | return false
    let some init := m.program.findDecl? f | return false
    return d.params.isEmpty && scheduled && initSignature init &&
      ((m.metaOf f).initClass == .regular || (m.metaOf f).initClass == .initEffect)
  | .initEffect | .moduleInit =>
    -- A named IO initializer runs at its global's position, never twice.
    let forGlobal := m.initOrder.any fun n => (m.metaOf n).initializer? == some d.name
    return initSignature d && (if forGlobal then md.initClass == .initEffect && !scheduled
                               else scheduled)

/-- The structural premise of the execution theorems: the program is typed, and
its metadata and initialization order are consistent with it. -/
structure Module.WF (m : Module) (a : WordSize) : Prop where
  typed : TypedImpureProgram a m.program
  metadata : ∀ d ∈ m.program.decls, m.validDecl d = true
  unique : m.initOrder.Nodup
  present : ∀ n ∈ m.initOrder, m.program.contains n = true

def checkModule (a : WordSize) (m : Module) : Bool :=
  checkTypedImpureProgram a .leanC m.program &&
    m.program.decls.all m.validDecl && decide m.initOrder.Nodup &&
    m.initOrder.all m.program.contains

theorem checkModule_sound {a m} (ok : checkModule a m = true) : m.WF a := by
  simp only [checkModule, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem,
    decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨ht, hm⟩, hn⟩, hp⟩ := ok
  exact ⟨checkTypedImpureProgram_sound ht, hm, hn, hp⟩

/-- A checked module without an initialization order has no `@[init]` function of
type `IO Unit`. -/
theorem checkModule_not_initEffect {a m f d} (ok : checkModule a m = true)
    (empty : m.initOrder = []) (found : m.program.findDecl? f = some d) :
    (m.metaOf f).initClass ≠ .initEffect := by
  intro kind
  have name : d.name = f := by simpa using Array.find?_some found
  have valid := (checkModule_sound ok).metadata d (Array.mem_of_find?_eq_some found)
  subst name
  simp [Module.validDecl, kind, empty, Id.run] at valid

end Fir.LeanIR.Spec
