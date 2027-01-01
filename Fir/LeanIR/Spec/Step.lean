module

public import Fir.LeanIR.Spec.PrimitiveTypes

/-!
# The transition function

`step` maps each state to the next one, or to the outcome of the run. It is total
and deterministic. Calls and returns are transitions of their own, so there is no
fuel. Walks over the heap have a depth bound, which is never reached in a heap
without cycles.

A run goes wrong when `advance` returns `Fault.invalid`. That covers C's undefined
behavior and every condition of this machine that C does not check; see `Guard`.
In some of these cases the C code is defined:

- `unreach` aborts, and a `cases` with two or more arms and no match takes the last
  one. Only an unsound proof leads there.
- `del` on an immediate value does nothing.
- Applying an erased function returns it; see `applyClosure`.
- `cases` and `unbox` read an erased value as 0.
- An argument for a void parameter is dropped, even if it is a heap object.
- `inc` by 0 does nothing, and `dec` on a shared object ignores the field count.

The references are to `EmitC.lean` in Lean v4.37.1.

| Final Impure LCNF | Transition | Lines |
| --- | --- | --- |
| `ctor`, `lit` | immediate value, or a new cell | 575–588, 697–711 |
| `oproj`, `uproj`, `sproj` | object field, word field, scalar bytes | 613–623 |
| `box`, `unbox` | immediate value or cell, by type and word size | 685–691 |
| `fap` | saturated call; without arguments, the value of a constant | 625–663 |
| `pap`, `fvar` | new closure; application, with excess arguments kept | 665–683 |
| `isShared` | the answer of the exclusivity policy | 693–695 |
| `inc`, `dec` | counts that freeze at the maximum; no effect if `persistent` | 791–796, 817–835 |
| `del`, `setTag`, `oset`, `uset`, `sset` | free or update an exclusive cell | 797–811, 837–855 |
| `cases`, `unreach` | the arm of the tag | 857–891, 905–906 |
| `jp`, `jmp`, `return` | join point with its environment; return to the frame | 784, 893–916 |
| initialization | constants and effects in order, before the entry | 988–1007, 1014–1058 |

`ExpandResetReuse` removes `reset` and `reuse` before this phase, so both are
invalid here. Lean emits simple ground constants as static data. The machine
evaluates such a constant at its first use, with the same value.
-/

@[expose] public section
namespace Fir.LeanIR.Spec
open Lean Lean.Compiler

variable {a : WordSize}

/-- `invalid` is undefined behavior: the run goes wrong and no theorem applies.
`failure` is a defined end, such as a refused external call. -/
inductive Fault where
  | invalid
  | failure (why : Fir.Compiler.DefinedFailure)
  deriving Repr

abbrev Exec := Except Fault

/-- Why a condition is there. The label is documentation: `ensure` ignores it, and
both kinds are undefined behavior. -/
inductive Guard where
  /-- The C code would access memory that it must not access. -/
  | cUB
  /-- FIR requires more than the C code does, at least in some of the cases. -/
  | fir

def ensure (_ : Guard) (condition : Bool) : Exec Unit :=
  if condition then .ok () else .error .invalid

def need {α : Type} : Option α → Exec α
  | some x => .ok x
  | none => .error .invalid

def live (h : Heap a) (l : Location) : Exec (HeapCell a) := do
  let c ← need h[l]?
  ensure .cUB c.live
  return c

def tag (n : Nat) : Exec (Value a) :=
  if b : n ≤ a.maxTaggedPayload then .ok (.object (.tagged n b)) else .error .invalid

def alloc (h : Heap a) (obj : HeapObject a) : Heap a × Value a :=
  (h.push { object := obj }, .object (.heap h.size))

def retains (h : Heap a) (v : Value a) (n : Nat := 1) (check : Bool := true) :
    Exec (Heap a) := do
  ensure .fir (n > 0)
  match v with
  | .scalar _ => throw .invalid
  | .erased | .object (.tagged ..) => ensure .cUB check; return h
  | .object (.heap l) => return h.setIfInBounds l ((← live h l).retain n)

/-- Drop one share, and the shares of the fields when it was the last. The first
argument bounds the depth. In a heap without cycles, `h.size` is enough
(`Maintained.release_progress`). -/
def releaseAt : Nat → Heap a → Value a → Exec (Heap a)
  | _, _, .scalar _ => .error .invalid
  | _, h, .erased | _, h, .object (.tagged ..) => .ok h
  | 0, _, .object (.heap _) => .error .invalid
  | depth+1, h, .object (.heap l) => do
    let c ← live h l
    if c.persistent || c.frozen then return h
    ensure .fir (c.rc > 0)
    if c.rc > 1 then return h.setIfInBounds l { c with rc := c.rc - 1 }
    let h := h.setIfInBounds l { c with live := false, rc := 0 }
    c.object.fields.foldlM (releaseAt depth) h

def release (h : Heap a) (v : Value a) (check : Bool := true)
    (known : Option Nat := none) : Exec (Heap a) := do
  if let some n := known then
    let .ctor c := (← live h (← need v.loc?)).object | throw .invalid
    ensure .fir (n == c.objectFields.size)
  else if !check then ensure .cUB v.loc?.isSome
  releaseAt h.size h v

/-- `lean_mark_persistent`: mark everything that the value reaches. -/
def persistAt : Nat → Heap a → Value a → Exec (Heap a)
  | _, h, .erased | _, h, .scalar _ | _, h, .object (.tagged ..) => .ok h
  | 0, _, .object (.heap _) => .error .invalid
  | depth+1, h, .object (.heap l) => do
    let c ← live h l
    if c.persistent then return h
    let h := h.setIfInBounds l { c with persistent := true, rc := 0, frozen := false }
    c.object.fields.foldlM (persistAt depth) h

/-- Read a value with all its contents. -/
def observeAt : Nat → Heap a → Value a → Exec (ObservableValue a)
  | _, _, .erased => .ok .erased
  | _, _, .scalar s => .ok (.scalar s)
  | _, _, .object (.tagged n _) => .ok (.tagged n)
  | 0, _, .object (.heap _) => .error .invalid
  | depth+1, h, .object (.heap l) => do
    match (← live h l).object with
    | .ctor c => return .ctor c.tag (← c.objectFields.toList.mapM (observeAt depth h)) c.usizeFields c.scalarBytes
    | .array xs => return .array (← xs.toList.mapM (observeAt depth h))
    | .boxed s => return .scalar s
    | .closure f .. => return .closure f
    | .string s => return .string s
    | .natural n => return .natural n
    | .integer i => return .integer i
    | .byteArray b => return .byteArray b
    | .opaque n => return .opaque n

def observe (h : Heap a) (v : Value a) := observeAt h.size h v

/-- Every object that the value reaches is live, up to this depth. It follows closure
captures, which `observeAt` does not show. As there, a cycle gives `false`. -/
def deepLive : Nat → Heap a → Value a → Bool
  | _, _, .erased | _, _, .scalar _ | _, _, .object (.tagged ..) => true
  | 0, _, .object (.heap _) => false
  | depth+1, h, .object (.heap l) => match h[l]? with
    | some c => c.live && c.object.fields.toList.all (deepLive depth h)
    | none => false

/-- Give back every argument that the call takes over, one after the other. -/
def payArgs : List (Param × Value a) → Heap a → Exec (Heap a)
  | [], h => .ok h
  | (p,v) :: rest, h => match v.loc? with
    | none => payArgs rest h
    | some _ => if p.borrow then payArgs rest h else match release h v with
      | .ok k => payArgs rest k
      | .error e => .error e

/-- There are enough references for all that the call takes over, and what the caller
lends survives without them. A call that takes the same object twice needs two
references, and one that takes and borrows it needs one more than it takes. A
primitive may release its arguments early, so less would let it read freed memory. -/
def Request.argsPaid (req : Request a) (h : Heap a) : Bool :=
  match payArgs (req.params.toList.zip req.args.toList) h with
  | .ok k => (req.params.toList.zip req.args.toList).all fun (p,v) =>
      !p.borrow || deepLive k.size k v
  | .error _ => false

/-- The arguments of an external call reach only live objects, and the lent ones stay
so while the call gives back what it takes over. -/
def Request.argsLive (req : Request a) (h : Heap a) : Bool :=
  req.args.toList.all (deepLive h.size h) && req.argsPaid h

/-- The value has a representation of the type. -/
def Value.matchesType (v : Value a) (t : ImpureType) : Bool :=
  match v with
  | .object (.heap _) => t == .object || t == .tobject
  | .object (.tagged ..) => t == .tagged || t == .tobject
  | .erased => (t.isObjectField && t != .object) || t == .void
  | .scalar s => t == .scalar s.type

def Scope.get (s : Scope a) (x : FVarId) := need (s.env.lookup x)
def Scope.arg (s : Scope a) : Arg → Exec (Value a)
  | .erased => .ok .erased
  | .fvar x => s.get x

/-- Bind a value to a variable of the type. `Check.fits` lets a `tobject` flow into
an `object`, so the representation is checked here. An erased or void variable
holds no reference: C omits a void argument, and nobody would release it. -/
def checkedValue (v : Value a) (t : ImpureType) : Exec (Value a) := do
  if t == .erased || t == .void then
    ensure .fir (v.loc?.isNone && v.matchesType .tobject)
    return .erased
  ensure .fir (v.matchesType t)
  return v

def bindParams (base : Env a) (ps : Array Param) (vs : Array (Value a)) : Exec (Env a) := do
  ensure .fir (ps.size == vs.size)
  let mut env := base
  for p in ps, v in vs do
    let t ← need (ImpureType.ofExpr? p.type)
    env := (p.fvarId, ← checkedValue v t) :: env
  return env

def ctorAt (h : Heap a) (v : Value a) : Exec (Constructor a) := do
  let .ctor c := (← live h (← need v.loc?)).object | throw .invalid
  return c

def modifyCtor (h : Heap a) (v : Value a) (f : Constructor a → Exec (Constructor a)) :
    Exec (Heap a) := do
  let l ← need v.loc?
  let c ← live h l
  ensure .fir c.exclusive
  let .ctor obj := c.object | throw .invalid
  return h.setIfInBounds l { c with object := .ctor (← f obj) }

def Constructor.usizeIndex (c : Constructor a) (i : Nat) : Exec Nat := do
  ensure .cUB (c.objectFields.size ≤ i && i < c.objectFields.size + c.usizeFields.size)
  return i - c.objectFields.size

def Constructor.width (c : Constructor a) (slot off : Nat) (ty : ScalarType) : Exec Nat := do
  let n := ty.byteWidth a
  ensure .fir (ty != .usize && slot == c.objectFields.size + c.usizeFields.size &&
    off + n ≤ c.scalarBytes.size)
  return n

def Constructor.read (c : Constructor a) (slot off : Nat) (ty : ScalarType) :
    Exec (ScalarValue a) := do
  let n ← c.width slot off ty
  let mut bits := 0
  for i in [:n] do
    let b ← need (← need c.scalarBytes[off+i]?)
    bits := bits + b.toNat * 256^i
  return .ofBits bits ty

def Constructor.write (c : Constructor a) (slot off : Nat) (v : ScalarValue a) :
    Exec (Constructor a) := do
  let n ← c.width slot off v.type
  let mut bytes := c.scalarBytes
  for i in [:n] do
    bytes := bytes.setIfInBounds (off+i) (some (v.bits / 256^i).toUInt8)
  return { c with scalarBytes := bytes }

def literal (h : Heap a) (l : LCNF.LitValue) : Exec (Heap a × Value a) := do
  match l with
  | .nat n =>
    if n ≤ a.maxTaggedPayload then return (h, ← tag n)
    return alloc h (.natural n)
  | .str s => return alloc h (.string s)
  | .uint8 v => return (h, .scalar (.uint8 v))
  | .uint16 v => return (h, .scalar (.uint16 v))
  | .uint32 v => return (h, .scalar (.uint32 v))
  | .uint64 v => return (h, .scalar (.uint64 v))
  | .usize v => return (h, .scalar (.usize (BitVec.ofNat _ v.toNat)))

def unbox (h : Heap a) (v : Value a) (ty : ScalarType) : Exec (ScalarValue a) := do
  match v with
  | .object (.tagged p _) =>
    ensure .fir (ty.boxIsTagged a && p < 256 ^ ty.byteWidth a)
    return .ofBits p ty
  | .object (.heap l) =>
    let .boxed s := (← live h l).object | throw .invalid
    ensure .fir (s.type == ty)
    return s
  | _ => throw .invalid

def discriminator (h : Heap a) : Value a → Exec Nat
  | .object (.tagged n _) => .ok n
  | .object (.heap l) => do return (← ctorAt h (.object (.heap l))).tag
  | .scalar (.uint8 n) => .ok n.toNat
  | .scalar (.uint16 n) => .ok n.toNat
  | .scalar (.uint32 n) => .ok n.toNat
  | _ => .error .invalid

/-- The state in which an exported function is called. -/
def start (m : Module) (entry : Name) (args : Array (Value a)) (rt : Runtime a := {}) :
    State a := { control := .initialize m.initOrder entry args, rt }

def continueLet (st : State a) (s : Scope a) (x : FVarId) (t : ImpureType)
    (k : Code) (v : Value a) : Exec (State a) := do
  let v ← checkedValue v t
  return { st with control := .code { s with env := (x,v) :: s.env } k }

def evalLet (m : Module) (policy : ExclusivityPolicy a)
    (st : State a) (s : Scope a) (d : LCNF.LetDecl .impure) (k : Code) :
    Exec (State a) := do
  let t ← need (ImpureType.ofExpr? d.type)
  let h := st.rt.heap
  let suspend := fun ctrl => { st with control := ctrl, frames := .bind s d.fvarId t k :: st.frames }
  let (h,v) ← match d.value with
    | .fap f xs => return suspend (.call f (← xs.mapM s.arg))
    | .fvar x xs => return suspend (.apply (← s.get x) (← xs.mapM s.arg))
    | .pap f xs => do
      let decl ← need (m.program.findDecl? f)
      ensure .fir ((m.metaOf f).boxedABI && boxedABI decl && xs.size < decl.params.size)
      let args ← xs.mapM s.arg
      let _ ← bindParams [] (decl.params.extract 0 xs.size) args
      pure (alloc h (.closure f decl.params.size args))
    | .lit l => literal h l
    | .erased => pure (h, .erased)
    | .ctor i xs => do
      ensure .fir (layoutFits a .leanC i && xs.size == i.size)
      if i.isRef then
        pure (alloc h (.ctor ⟨i.cidx, ← xs.mapM s.arg, Array.replicate i.usize none,
          Array.replicate i.ssize none⟩))
      else pure (h, ← tag i.cidx)
    | .oproj i x => do pure (h, ← need (← ctorAt h (← s.get x)).objectFields[i]?)
    | .uproj i x => do
      let c ← ctorAt h (← s.get x)
      let i ← c.usizeIndex i
      pure (h, .scalar (.usize (← need (← need c.usizeFields[i]?))))
    | .sproj i off x => do
      let .scalar ty := t | throw .invalid
      pure (h, .scalar (← (← ctorAt h (← s.get x)).read i off ty))
    | .box e x => do
      let .scalar v ← s.get x | throw .invalid
      ensure .fir (ImpureType.ofExpr? e == some (.scalar v.type))
      if v.type.boxIsTagged a then pure (h, ← tag v.bits)
      else pure (alloc h (.boxed v))
    | .unbox x => do
      let .scalar ty := t | throw .invalid
      pure (h, .scalar (← unbox h (← s.get x) ty))
    | .isShared x => do
      let c ← live h (← need (← s.get x).loc?)
      pure (h, .scalar (.uint8 (if policy.choose c then 0 else 1)))
    | .reset .. | .reuse .. => throw .invalid
  continueLet { st with rt.heap := h } s d.fvarId t k v

def runCode (m : Module) (policy : ExclusivityPolicy a)
    (st : State a) (s : Scope a) (body : Code) : Exec (State a) := do
  let h := st.rt.heap
  let next := fun k heap => { st with rt.heap := heap, control := .code s k }
  match body with
  | .let d k => evalLet m policy st s d k
  | .jp d k =>
    let binder : Join a := ⟨d, s.env, s.joins⟩
    return { st with control := .code { s with joins := (d.fvarId,binder) :: s.joins } k }
  | .jmp j args =>
    let jc ← need (s.joins.lookup j)
    let env ← bindParams jc.env jc.decl.params (← args.mapM s.arg)
    return { st with control := .code ⟨env, jc.joins, s.result⟩ jc.decl.value }
  | .return x =>
    let v ← s.get x
    let v ← match s.result with
      | some t => checkedValue v t
      | none => pure v
    return { st with control := .ret v }
  | .unreach _ => throw .invalid
  | .cases cs =>
    let discr ← s.get cs.discr
    let n ← discriminator h discr
    let alt ← need (cs.alts.find? fun
      | .ctorAlt i _ => i.cidx == n
      | .default _ => true)
    -- A constructor with fields is a cell, and one without fields is immediate.
    -- In C, reading a field of an immediate value would be a wild read.
    if let .ctorAlt info _ := alt then
      ensure .fir (discr.loc?.isSome == info.isRef)
    return next alt.getCode h
  | .inc x n check persistent k =>
    if persistent then return next k h
    return next k (← retains h (← s.get x) n check)
  | .dec x n check persistent count k =>
    ensure .fir (n == 1)
    if persistent then return next k h
    return next k (← release h (← s.get x) check count)
  | .del x k =>
    let v ← s.get x
    if let .erased := v then return next k h
    let l ← need v.loc?
    let c ← live h l
    let .ctor _ := c.object | throw .invalid
    ensure .fir c.exclusive
    return next k (h.setIfInBounds l { c with rc := 0, live := false })
  | .oset x i y k =>
    let v ← s.arg y
    if let .scalar _ := v then throw .invalid
    let heap ← modifyCtor h (← s.get x) fun c => do
      ensure .cUB (i < c.objectFields.size)
      return { c with objectFields := c.objectFields.setIfInBounds i v }
    return next k heap
  | .uset x i y k =>
    let .scalar (.usize v) ← s.get y | throw .invalid
    let heap ← modifyCtor h (← s.get x) fun c => do
      let idx ← c.usizeIndex i
      return { c with usizeFields := c.usizeFields.setIfInBounds idx (some v) }
    return next k heap
  | .sset x i off y ty k =>
    let .scalar v ← s.get y | throw .invalid
    ensure .fir (ImpureType.ofExpr? ty == some (.scalar v.type))
    return next k (← modifyCtor h (← s.get x) (·.write i off v))
  | .setTag x n k =>
    ensure .fir (n ≤ ObjectLayoutLimits.leanC.maxHeapCtorTag)
    return next k (← modifyCtor h (← s.get x) fun c => .ok { c with tag := n })

/-- Apply a closure and consume it. The last reference hands its captured shares to
the callee. A shared closure keeps them, so the callee gets new ones.

Known difference: Lean can apply an erased function, and `lean_apply` then returns
it unchanged. Here such a run goes wrong
(`bugs/FIR-BUG-impure-none-erased-value-applied.md`). -/
def applyClosure (m : Module) (st : State a) (v : Value a) (args : Array (Value a)) :
    Exec (State a) := do
  let loc ← need v.loc?
  let c ← live st.rt.heap loc
  let .closure f arity fixed := c.object | throw .invalid
  let d ← need (m.program.findDecl? f)
  ensure .fir (!args.isEmpty && (m.metaOf f).boxedABI && boxedABI d &&
    d.params.size == arity && fixed.size < arity)
  let all := fixed ++ args
  let _ ← bindParams [] (d.params.extract 0 all.size) (all.extract 0 arity)
  let h ← if c.exclusive then
      pure (st.rt.heap.setIfInBounds loc { c with live := false, rc := 0 })
    else do
      let h ← fixed.foldlM (fun h x => retains h x) st.rt.heap
      release h v
  if all.size < arity then
    let (heap, w) := alloc h (.closure f arity all)
    return { st with control := .ret w, rt.heap := heap }
  let frames := if arity < all.size then .apply (all.extract arity all.size) :: st.frames
    else st.frames
  return { st with control := .call f (all.extract 0 arity), frames, rt.heap := h }

/-- Init.Prelude.panicCore returns the borrowed Inhabited default. The
message is consumed and remains visible in the pre-call event snapshot. -/
def reportPanic (req : Request a) (rt : Runtime a) : Exec (Reply a) := do
  let [.erased, value, msg] := req.args.toList | throw .invalid
  let [_, inst, text] := req.params.toList | throw .invalid
  ensure .fir (inst.borrow && !text.borrow)
  let .string _ := (← live rt.heap (← need msg.loc?)).object | throw .invalid
  let h ← retains rt.heap value
  return .ok value (← release h msg) rt.world

/-- The source trace is complete. Comparison may hide explicitly classified
private primitives. A missing declaration or panic report stays visible. -/
def isPublic (m : Module) (e : Event a) : Bool :=
  e.report?.isSome ||
    match m.program.findDecl? e.name with
    | some d => match d.value with
      | .extern attr => isPanicCore e.name attr || (m.metaOf e.name).publicIO
      | _ => true
    | none => true

def publicTrace (m : Module) (events : Array (Event a)) := events.filter (isPublic m)

/-- The oracle sees logical arguments, including the erasure metadata. Filtering
physical arguments for an external C call is the job of its ABI adapter. -/
def ask (oracle : ExternalOracle a) (req : Request a) (rt : Runtime a) :
    Exec (Runtime a × Value a) := do
  let reply ← if isPanicCore req.name req.attr then reportPanic req rt
              else pure (oracle req rt.heap rt.world)
  match reply with
  | .refuse reason => throw (.failure (.externalRefusal req.name reason))
  | .panic msg => throw (.failure (.panic msg))
  | .ok v h w report =>
    let v ← checkedValue v req.result
    ensure .fir (rt.heap.size ≤ h.size)
    if !req.publicIO then ensure .fir (w == rt.world)
    let event := Event.mk req.name (← req.args.mapM (observe rt.heap)) (← observe h v) w report
    return ({ rt with heap := h, world := w, trace := rt.trace.push event }, v)

/-- Lean's typing excludes a primitive on arguments of other types, and its reference
counts exclude released objects and missing references. The run is undefined there and
the machine does not ask the host. -/
def external (oracle : ExternalOracle a) (req : Request a) (rt : Runtime a) :
    Exec (Runtime a × Value a) := do
  ensure .fir (req.typed rt.heap && req.argsLive rt.heap)
  ask oracle req rt

def invoke (m : Module) (oracle : ExternalOracle a) (st : State a)
    (f : Name) (args : Array (Value a)) : Exec (State a) := do
  let d ← need (m.program.findDecl? f)
  let env ← bindParams [] d.params args
  let md := m.metaOf f
  let result ← need (ImpureType.ofExpr? d.type)
  let loading := match st.frames with
    | .init n kind .. :: _ =>
      if kind == .ioInit then (m.metaOf n).initializer? == some f else n == f
    | _ => false
  let mut frames := st.frames
  match md.initClass with
  -- Lean stores ground data once and shares it. Here the first use evaluates
  -- the body and later uses read the global. A ground constant is never eager.
  | .simpleGround =>
    ensure .fir args.isEmpty
    if let some v := st.rt.globals.lookup f then return { st with control := .ret v }
    frames := .cache f :: frames
  | .closedLazy | .ioInit =>
    ensure .fir args.isEmpty
    if let some v := st.rt.globals.lookup f then return { st with control := .ret v }
    if md.initClass == .ioInit then throw .invalid
    ensure .fir (!md.eager || loading)
    frames := .cache f :: frames
  | .regular => ensure .fir (!args.isEmpty)
  -- Lean runs an `@[init]` function of type `IO Unit` at startup. The program can
  -- also call it like any other function.
  | .initEffect => ensure .fir (loading || !args.isEmpty)
  | .moduleInit => ensure .fir loading
  match d.value with
  | .code body => return { st with control := .code { env, result := some result } body, frames }
  | .extern attr =>
    let args ← d.params.mapM fun p => need (env.lookup p.fvarId)
    let req := Request.mk f d.params result args md.publicIO attr md.resultMode
    let (rt, v) ← external oracle req st.rt
    return ⟨.ret v md.resultMode, frames, rt⟩

/-- Store the value of a constant for good. Everything it reaches must be live and free
of cycles, as for a result. -/
def cache (rt : Runtime a) (name : Name) (v : Value a) : Exec (Runtime a) := do
  ensure .fir (deepLive rt.heap.size rt.heap v)
  let h ← persistAt rt.heap.size rt.heap v
  return { rt with heap := h, globals := (name,v) :: rt.globals }

/-- Import ordering and which globals are eager come from the module.
Initializer functions take at most an erased world argument. -/
def initNext (m : Module) (st : State a) (names : List Name) (entry : Name)
    (args : Array (Value a)) : Exec (State a) := do
  let n :: rest := names | return { st with control := .call entry args }
  let md := m.metaOf n
  let fn ← match md.initClass with
    | .ioInit => need md.initializer?
    | .initEffect | .moduleInit | .simpleGround | .closedLazy => pure n
    | .regular => throw .invalid
  let d ← need (m.program.findDecl? fn)
  ensure .fir (initSignature d)
  let frames := Frame.init n md.initClass rest entry args :: st.frames
  return { st with control := .call fn (Array.replicate d.params.size .erased), frames }

/-- IO initializers use Lean's one-field ok/error constructor. An error
aborts the schedule before the entry can observe a partial initialization. -/
def finishInit (m : Module) (rt : Runtime a) (name : Name)
    (kind : DeclInitClass) (v : Value a) : Exec (Runtime a) := do
  match kind with
  | .closedLazy | .simpleGround => return rt
  | .regular => throw .invalid
  | .ioInit | .initEffect | .moduleInit =>
    let obj ← ctorAt rt.heap v
    ensure .fir (obj.objectFields.size == 1 && obj.tag ≤ 1)
    if obj.tag == 1 then throw (.failure (.externalRefusal name "initialization failed"))
    let mut rt := rt
    if kind == .ioInit then
      let d ← need (m.program.findDecl? name)
      let val ← need obj.objectFields[0]?
      let t ← need (ImpureType.ofExpr? d.type)
      let val ← match t with
        | .scalar ty => do pure (Value.scalar (← unbox rt.heap val ty))
        | _ => pure val
      ensure .fir (val.matchesType t)
      rt ← cache rt name val
    return { rt with heap := ← release rt.heap v }

abbrev Transition (a : WordSize) := Sum (Outcome a) (State a)

def advance (m : Module) (policy : ExclusivityPolicy a) (oracle : ExternalOracle a)
    (st : State a) : Exec (Transition a) := do
  match st.control with
  | .initialize ns e xs => return .inr (← initNext m st ns e xs)
  | .call f xs => return .inr (← invoke m oracle st f xs)
  | .apply v xs => return .inr (← applyClosure m st v xs)
  | .code s k => return .inr (← runCode m policy st s k)
  | .ret v _ =>
    let frame :: frames := st.frames
      | ensure .fir (deepLive st.rt.heap.size st.rt.heap v)
        return .inl (.terminates st.rt.trace st.rt.world (← observe st.rt.heap v))
    let parent := { st with frames }
    match frame with
    | .bind s x t k => return .inr (← continueLet parent s x t k v)
    | .apply xs => return .inr { parent with control := .apply v xs }
    | .cache f => return .inr { parent with rt := ← cache st.rt f v }
    | .init n kind ns e xs =>
      return .inr ⟨.initialize ns e xs, frames, ← finishInit m st.rt n kind v⟩

/-- No fuel, invented exhaustion or terminal case for divergence. Infinite
executions are paths in this transition system. -/
def step (m : Module) (policy : ExclusivityPolicy a) (oracle : ExternalOracle a)
    (st : State a) : Transition a :=
  match advance m policy oracle st with
  | .ok result => result
  | .error .invalid => .inl (.goesWrong st.rt.trace)
  | .error (.failure why) => .inl (.definedFail st.rt.trace st.rt.world why)

end Fir.LeanIR.Spec
