module

public import FirTalos.HostedBindings
public import FirTalos.HostedOperands
public import Fir.Wasm.Concrete.SpecHeapRead
public import Fir.Wasm.Concrete.SpecHeapOwned

/-!
# Read-only operations on a single Wasm32 object

A local load pushes the argument, a resolved import reads the object,
and a local write consumes the result. The continuation keeps the same
heap, address map, trace and stack, including when the input and output
share a variable name.
-/

@[expose] public section

namespace FirTalos.HostedSteps

variable {spell : Lean.Name → String}

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open Fir.Compiler.Primitives (MemRel)
open FirTalos.HostedOperands

variable {reuse : Hosting} {E R : Type} {isAtomic : Wasm.Instruction → Bool}
  {trace : Wasm.Store Host → Array E} {world : Wasm.Store Host → Nat}
  {terminal : Wasm.Store Host → List Wasm.Value → Behavior E R ExhaustionWitness}
  {classify : Nat → Wasm.Store Host → Behavior E R ExhaustionWitness}
  {mod : Spec.Module} {sc : Spec.Scope .bits32} {tail : Spec.Code}
  {oracle : Spec.ExternalOracle .bits32} {policy : Spec.ExclusivityPolicy .bits32}
  {st next : Spec.State .bits32} {decl : LCNF.LetDecl .impure}
  {ctx : Fir.Wasm.Context} {code : List Fir.Wasm.Instruction}
  {source : Fir.Wasm.Module} {target : AdaptedModule}
  {hosts : FirTalos.Concrete.ResolvedHosts} {labels : LabelContext} {fn : Fir.Wasm.Function}
  {program : Wasm.Program} {initial : Wasm.Store Host} {x : FVarId}
  {ls : Wasm.Locals} {m : AddrMap} {tables : ClosureTables} {need : FVarId → Prop}

private theorem split_read {op : RuntimeOp} {y : FVarId}
    (emitted : instructions source fn labels
      [.localGet x, .call (.runtime op), .localSet y] = .ok program) :
    ∃ pre post, instructions source fn labels [.localGet x] = .ok pre ∧
      instructions source fn labels [.call (.runtime op), .localSet y] = .ok post ∧
      program = pre ++ post := by
  change instructions source fn labels
    ([.localGet x] ++ [.call (.runtime op), .localSet y]) = .ok program at emitted
  rw [instructions_append] at emitted
  cases a : instructions source fn labels [.localGet x] <;>
    cases b : instructions source fn labels [.call (.runtime op), .localSet y] <;>
    simp [a, b, bind, Except.bind, pure, Except.pure] at emitted
  exact ⟨_, _, rfl, rfl, emitted.symm⟩

private theorem one_load {locals : FVarId → Option ConcreteValue} {a : Word32}
    (lookup : locals x = some (.word32 a)) :
    TraceRel (Loads locals) #[.localGet x] ([a].map ConcreteValue.word32).toArray := by
  refine ⟨rfl, ?_⟩
  intro i lt _
  have : i = 0 := by simpa using lt
  subst i
  exact .localGet lookup

/-- A successful read changes only the destination local and clears the
host failure flag. It keeps the original runtime, heap and address map
for any cursor, including a full heap. -/
def ReadAfter (st : Spec.State .bits32) (sc : Spec.Scope .bits32)
    (x : FVarId) (tail : Spec.Code) (m : AddrMap) (need : FVarId → Prop)
    (fn : Fir.Wasm.Function) (initial : Wasm.Store Host) (ls : Wasm.Locals)
    (rest : Wasm.Program) (frames : List StructuredWasmFrame)
    (next : Spec.State .bits32) (after : StructuredWasmState Host) : Prop :=
  ∃ v out,
    next = {st with control := .code (Spec.boundScope sc x v) tail} ∧
    after.control = .running out rest ∧ after.frames = frames ∧ out.values = ls.values ∧
    after.store = clearFailure initial ∧
    Nonempty (LocalImage m (Spec.boundScope sc x v) (fun y => y = x ∨ need y) fn out)

/-- Read-only steps also preserve the allocation invariant when a later
step needs it. -/
theorem ReadAfter.binding {rest : Wasm.Program} {frames : List StructuredWasmFrame}
    {after : StructuredWasmState Host}
    (read : ReadAfter st sc x tail m need fn initial ls rest frames next after)
    (rel : HeapRel tables st.rt.heap initial.host.runtime.heap m)
    (budget : WithinCharge initial.host.runtime.heap st.rt.heap) :
    BindingAfter tables st sc x tail m need fn initial ls rest frames next after := by
  obtain ⟨v, out, rfl, pc, saved, values, store, image⟩ := read
  refine ⟨v, out, m, rfl, pc, saved, values, .inr ?_, .refl _, ?_, ?_, image⟩
  · rw [store]; rfl
  · rw [store]; exact rel
  · rw [store]; exact budget

/-- Three actual instructions, starting at the first operand read.
The caller proves the host invocation against the current memory. -/
theorem read_segment {op : RuntimeOp} {a : Word32} {c : ConcreteValue}
    {v : Spec.Value .bits32} {hf : Wasm.HostFn Host}
    (image : LocalImage m sc need fn ls)
    (lookup : image.locals x = some (.word32 a))
    (state : next = {st with control := .code (Spec.boundScope sc decl.fvarId v) tail})
    (related : SpecValueRel m c v)
    (emitted : instructions source fn labels
      [.localGet x, .call (.runtime op), .localSet decl.fvarId] = .ok program)
    (selected : FirTalos.Concrete.hostFnIn? reuse op = some hf)
    (input : op.signature.params.size = 1) (output : op.signature.results.size = 1)
    (invoke : hf.invoke initial [.i32 (UInt32.ofNat a.value)] =
      .Return [physicalOfLane c.toLaneValue] (clearFailure initial))
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse source = .ok hosts)
    (constAtomic : ∀ v, isAtomic (.const v) = true)
    (getAtomic : ∀ i, isAtomic (.localGet i) = true)
    (setAtomic : ∀ i, isAtomic (.localSet i) = true)
    (law : TraceStepLaw
      (targetStepWithTerminal isAtomic trace terminal classify target.wasmModule hosts.env)
      (fun s => trace s.store) (fun s => world s.store))
    (rest : Wasm.Program) (frames : List StructuredWasmFrame) (time : Nat) :
    let machine := structuredTargetTraceMachineWithTerminal isAtomic trace world
      terminal classify target.wasmModule hosts.env law
    ∃ advance : SegmentAdvance (target := machine)
      (ReadAfter st sc decl.fvarId tail m need fn initial ls rest frames)
      next time ⟨initial, .running ls (program ++ rest), frames⟩,
        advance.segment.last = time + 3 := by
  obtain ⟨pre, post, l, r, rfl⟩ := split_read emitted
  have mapping : Word32LocalMap image.locals (fn.params.toList ++ fn.locals.toList) ls :=
    fun {_ _} get => image.physical get
  obtain ⟨_, load⟩ := load_segment isAtomic trace terminal classify (one_load lookup) l
    constAtomic getAtomic target.wasmModule hosts.env initial ls mapping (post ++ rest) frames
  obtain ⟨idx, out, found, write, pars, locals, stack, _, run⟩ :=
    call_set (args := [.i32 (UInt32.ofNat a.value)]) isAtomic trace terminal classify
      adapted resolved r selected input output invoke
      ls image.shape setAtomic rest frames
  let before : StructuredWasmState Host :=
    ⟨initial, .running ls ((pre ++ post) ++ rest), frames⟩
  let after : StructuredWasmState Host := ⟨clearFailure initial, .running out rest, frames⟩
  have linked : ReadAfter st sc decl.fvarId tail m need fn initial ls rest frames
      next after := by
    subst next
    exact ⟨v, out, rfl, rfl, rfl, stack, rfl,
      ⟨image.assign found (.refl _) related write pars locals⟩⟩
  have loaded := load before 0 (by simp [before, List.append_assoc])
  exact ⟨advanceOfTime law (by decide : 0 < 3) (run before 1 loaded) linked time, rfl⟩

variable {i : Nat} {v : Spec.Value .bits32} {obj : Spec.Constructor .bits32}

private theorem LocalImage.receiver
    (image : LocalImage m sc need fn ls)
    (used : need x) (get : sc.get x = .ok v)
    (ctor : Spec.ctorAt st.rt.heap v = .ok obj) :
    ∃ a, image.locals x = some (.word32 a) ∧ SpecValueRel m (.word32 a) v := by
  obtain ⟨_, _, rfl, _⟩ := spec_ctorAt_iff.mp ctor
  obtain ⟨c, found, val⟩ := image.reads used get
  cases val with
  | heap l a mapped heap => exact ⟨_, found, .heap _ _ mapped heap⟩

private theorem projection_compiled
    (rhs : decl.value = .oproj i x)
    (compiled : compileLetValue ctx decl = .ok code) :
    ∃ kind, code = [.localGet x, .call (.runtime (.objectProj i kind))] := by
  unfold compileLetValue at compiled
  rw [rhs] at compiled
  cases dest : letValueKind decl with
  | error => simp [dest, bind, Except.bind] at compiled
  | ok k =>
    cases src : findLocalKind? ctx.localKinds x with
    | none => simp [dest, getLocal, src, bind, Except.bind] at compiled
    | some a =>
      simp only [dest, getLocal, src, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at compiled
      exact ⟨k, compiled.symm⟩

private theorem step_projection
    (rhs : decl.value = .oproj i x)
    (observable : ∀ ty, ImpureType.ofExpr? decl.type = some ty → ty ≠ .erased ∧ ty ≠ .void)
    (ctrl : st.control = .code sc (.let decl tail))
    (step : Spec.step mod policy oracle st = .inr next) :
    ∃ v obj w, sc.get x = .ok v ∧ Spec.ctorAt st.rt.heap v = .ok obj ∧
      obj.objectFields[i]? = some w ∧
      next = {st with control := .code (Spec.boundScope sc decl.fvarId w) tail} := by
  have eval := evalLet_of_step ctrl step
  unfold Spec.evalLet at eval
  obtain ⟨t, ty, eval⟩ := Spec.bind_ok eval
  obtain ⟨kept, live⟩ := observable t (Spec.need_ok ty)
  dsimp only at eval
  rw [rhs] at eval
  dsimp only at eval
  obtain ⟨v, get, eval⟩ := Spec.bind_ok eval
  obtain ⟨obj, ctor, eval⟩ := Spec.bind_ok eval
  obtain ⟨w, field, eval⟩ := Spec.bind_ok eval
  have survives : (t == .erased || t == .void) = false := by
    cases t <;> first | contradiction | rfl
  simp only [pure_bind, Spec.continueLet, Spec.checkedValue, survives,
    Bool.false_eq_true, ↓reduceIte] at eval
  obtain ⟨_, ok, eval⟩ := Spec.bind_ok eval
  obtain ⟨_, _, ok⟩ := Spec.bind_ok ok
  cases ok
  cases eval
  exact ⟨v, obj, w, get, ctor, Spec.need_ok field, rfl⟩

/-- An object field is loaded without changing ownership of the parent.
The destination condition is the same one checked by the field and
traversal rules before creating a projected loan. -/
theorem object_projection_segment
    (rhs : decl.value = .oproj i x)
    (observable : ∀ ty, ImpureType.ofExpr? decl.type = some ty → ty ≠ .erased ∧ ty ≠ .void)
    (ctrl : st.control = .code sc (.let decl tail))
    (step : Spec.step mod policy oracle st = .inr next)
    (compiled : compileLetValue ctx decl = .ok code)
    (emitted : instructions source fn labels (code ++ [.localSet decl.fvarId]) = .ok program)
    (used : need x)
    (rel : MemRel reuse tables st.rt.heap initial.host.runtime.heap m)
    (image : LocalImage m sc need fn ls)
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse source = .ok hosts)
    (constAtomic : ∀ v, isAtomic (.const v) = true)
    (getAtomic : ∀ i, isAtomic (.localGet i) = true)
    (setAtomic : ∀ i, isAtomic (.localSet i) = true)
    (law : TraceStepLaw
      (targetStepWithTerminal isAtomic trace terminal classify target.wasmModule hosts.env)
      (fun s => trace s.store) (fun s => world s.store))
    (rest : Wasm.Program) (frames : List StructuredWasmFrame) (time : Nat) :
    let machine := structuredTargetTraceMachineWithTerminal isAtomic trace world
      terminal classify target.wasmModule hosts.env law
    ∃ advance : SegmentAdvance (target := machine)
      (ReadAfter st sc decl.fvarId tail m need fn initial ls rest frames)
      next time ⟨initial, .running ls (program ++ rest), frames⟩,
        advance.segment.last = time + 3 := by
  obtain ⟨v, obj, w, get, ctor, field, state⟩ := step_projection rhs observable ctrl step
  obtain ⟨a, lookup, arg⟩ := image.receiver used get ctor
  obtain ⟨b, read, _, val⟩ := rel.heap.oproj arg ctor field
  obtain ⟨kind, rfl⟩ := projection_compiled rhs compiled
  have selected : FirTalos.Concrete.hostFn? (.objectProj i kind) = some (objectProjFn i) := rfl
  have invoke : (objectProjFn i).invoke initial [.i32 (UInt32.ofNat a.value)] =
      .Return [.i32 (UInt32.ofNat b.value)] (clearFailure initial) := by
    simp only [objectProjFn, objectProjStep, clearFailure, Word32.ofUInt32_ofNat_value, read]
  exact read_segment (op := .objectProj i kind) image lookup state val
    emitted ((FirTalos.Concrete.hostFnIn?_plain rfl reuse).trans (congrArg _ selected)) rfl rfl ((Hosting.wrap_objectProj rel arg ctor field).trans invoke) adapted resolved constAtomic getAtomic setAtomic law
    rest frames time

private theorem usize_compiled
    (rhs : decl.value = .uproj i x)
    (compiled : compileLetValue ctx decl = .ok code) :
    code = [.localGet x, .call (.runtime (.usizeProj i))] := by
  unfold compileLetValue at compiled
  rw [rhs] at compiled
  cases dest : letValueKind decl with
  | error => simp [dest, bind, Except.bind] at compiled
  | ok k =>
    cases src : findLocalKind? ctx.localKinds x with
    | none => simp [dest, getLocal, src, bind, Except.bind] at compiled
    | some a =>
      simp only [dest, getLocal, src, bind, Except.bind] at compiled
      split at compiled
      · cases compiled
        rfl
      · contradiction

private theorem checked_scalar {t : ImpureType} {s : Spec.ScalarValue .bits32}
    (ok : Spec.checkedValue (.scalar s) t = .ok v) : v = .scalar s := by
  unfold Spec.checkedValue at ok
  split at ok
  · obtain ⟨_, guard, _⟩ := Spec.bind_ok ok
    have field := (Bool.and_eq_true_iff.mp (Spec.ensure_ok guard)).2
    exact False.elim (not_scalar field s rfl)
  · obtain ⟨_, _, ret⟩ := Spec.bind_ok ok
    cases ret
    rfl

private theorem step_usize
    (rhs : decl.value = .uproj i x)
    (ctrl : st.control = .code sc (.let decl tail))
    (step : Spec.step mod policy oracle st = .inr next) :
    ∃ v obj index w, sc.get x = .ok v ∧ Spec.ctorAt st.rt.heap v = .ok obj ∧
      obj.usizeIndex i = .ok index ∧ obj.usizeFields[index]? = some (some w) ∧
      next = {st with
        control := .code (Spec.boundScope sc decl.fvarId (.scalar (.usize w))) tail} := by
  have eval := evalLet_of_step ctrl step
  unfold Spec.evalLet at eval
  obtain ⟨t, _, eval⟩ := Spec.bind_ok eval
  dsimp only at eval
  rw [rhs] at eval
  dsimp only at eval
  obtain ⟨v, get, eval⟩ := Spec.bind_ok eval
  obtain ⟨obj, ctor, eval⟩ := Spec.bind_ok eval
  obtain ⟨idx, slot, eval⟩ := Spec.bind_ok eval
  obtain ⟨value, field, eval⟩ := Spec.bind_ok eval
  obtain ⟨w, read, eval⟩ := Spec.bind_ok eval
  simp only [pure_bind, Spec.continueLet] at eval
  obtain ⟨_, check, result⟩ := Spec.bind_ok eval
  cases result
  obtain rfl := checked_scalar check
  exact ⟨v, obj, idx, w, get, ctor, slot,
    (Spec.need_ok field).trans (congrArg some (Spec.need_ok read)), rfl⟩

/-- The logical usize slot is translated by the constructor's checked layout.
The concrete load returns its unchanged 32-bit payload. -/
theorem usize_projection_segment
    (rhs : decl.value = .uproj i x)
    (ctrl : st.control = .code sc (.let decl tail))
    (step : Spec.step mod policy oracle st = .inr next)
    (compiled : compileLetValue ctx decl = .ok code)
    (emitted : instructions source fn labels (code ++ [.localSet decl.fvarId]) = .ok program)
    (used : need x)
    (rel : MemRel reuse tables st.rt.heap initial.host.runtime.heap m)
    (image : LocalImage m sc need fn ls)
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse source = .ok hosts)
    (constAtomic : ∀ v, isAtomic (.const v) = true)
    (getAtomic : ∀ i, isAtomic (.localGet i) = true)
    (setAtomic : ∀ i, isAtomic (.localSet i) = true)
    (law : TraceStepLaw
      (targetStepWithTerminal isAtomic trace terminal classify target.wasmModule hosts.env)
      (fun s => trace s.store) (fun s => world s.store))
    (rest : Wasm.Program) (frames : List StructuredWasmFrame) (time : Nat) :
    let machine := structuredTargetTraceMachineWithTerminal isAtomic trace world
      terminal classify target.wasmModule hosts.env law
    ∃ advance : SegmentAdvance (target := machine)
      (ReadAfter st sc decl.fvarId tail m need fn initial ls rest frames)
      next time ⟨initial, .running ls (program ++ rest), frames⟩,
        advance.segment.last = time + 3 := by
  obtain ⟨v, obj, j, w, get, ctor, slot, field, state⟩ := step_usize rhs ctrl step
  obtain ⟨a, lookup, arg⟩ := image.receiver used get ctor
  obtain ⟨read, val⟩ := rel.heap.uproj arg ctor slot field
  obtain rfl := usize_compiled rhs compiled
  have selected : FirTalos.Concrete.hostFn? (.usizeProj i) = some (usizeProjFn i) := rfl
  have invoke : (usizeProjFn i).invoke initial [.i32 (UInt32.ofNat a.value)] =
      .Return [physicalOfLane (ConcreteValue.word32
        (Word32.ofUInt32 (UInt32.ofBitVec w))).toLaneValue] (clearFailure initial) := by
    simp only [usizeProjFn, usizeProjStep, clearFailure, Word32.ofUInt32_ofNat_value, read,
      physicalOfLane, ConcreteValue.toLaneValue, Word32.ofUInt32_value, UInt32.ofNat_toNat]
  exact read_segment (op := .usizeProj i) image lookup state val
    emitted ((FirTalos.Concrete.hostFnIn?_plain rfl reuse).trans (congrArg _ selected)) rfl rfl ((Hosting.wrap_usizeProj rel arg ctor slot field).trans invoke) adapted resolved constAtomic getAtomic setAtomic law
    rest frames time

variable {off : Nat} {ty : ScalarType}

private theorem scalar_abi {e : Expr}
    (shape : ImpureType.ofExpr? e = some (.scalar ty)) :
    checkedAbiKind e = .ok (scalarKind ty).abiKind := by
  have known {e : Expr} {kind : AbiKind} (h : abiKind? e = .ok (some kind)) :
      checkedAbiKind e = .ok kind := by
    unfold checkedAbiKind Fir.Wasm.abiKind
    rw [h]; rfl
  unfold ImpureType.ofExpr? at shape
  split at shape <;> cases shape <;> first
    | exact known abiKind?_uint8 | exact known abiKind?_uint16 | exact known abiKind?_uint32
    | exact known abiKind?_uint64 | exact known abiKind?_usize | exact known abiKind?_float32
    | exact known abiKind?_float

private theorem scalar_compiled
    (rhs : decl.value = .sproj i off x)
    (shape : ImpureType.ofExpr? decl.type = some (.scalar ty))
    (compiled : compileLetValue ctx decl = .ok code) :
    code = [.localGet x, .call (.runtime (.scalarProj i off (scalarKind ty).abiKind))] := by
  unfold compileLetValue at compiled
  rw [rhs] at compiled
  have dest : letValueKind decl = .ok (scalarKind ty).abiKind := by
    unfold letValueKind
    rw [rhs]
    exact scalar_abi shape
  cases src : findLocalKind? ctx.localKinds x with
  | none => simp [dest, getLocal, src, bind, Except.bind] at compiled
  | some a =>
    simp only [dest, getLocal, src, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at compiled
    exact compiled.symm

private theorem step_scalar
    (rhs : decl.value = .sproj i off x)
    (ctrl : st.control = .code sc (.let decl tail))
    (step : Spec.step mod policy oracle st = .inr next) :
    ∃ v obj t w, ImpureType.ofExpr? decl.type = some (.scalar t) ∧
      sc.get x = .ok v ∧ Spec.ctorAt st.rt.heap v = .ok obj ∧
      obj.read i off t = .ok w ∧
      next = {st with control := .code (Spec.boundScope sc decl.fvarId (.scalar w)) tail} := by
  have eval := evalLet_of_step ctrl step
  unfold Spec.evalLet at eval
  obtain ⟨t, shape, eval⟩ := Spec.bind_ok eval
  dsimp only at eval
  rw [rhs] at eval
  dsimp only at eval
  cases t <;> try contradiction
  rename_i t
  dsimp only at eval
  obtain ⟨v, get, eval⟩ := Spec.bind_ok eval
  obtain ⟨obj, ctor, eval⟩ := Spec.bind_ok eval
  obtain ⟨w, read, eval⟩ := Spec.bind_ok eval
  simp only [pure_bind, Spec.continueLet] at eval
  obtain ⟨_, check, result⟩ := Spec.bind_ok eval
  cases result
  obtain rfl := checked_scalar check
  exact ⟨v, obj, t, w, Spec.need_ok shape, get, ctor, read, rfl⟩

private theorem scalar_invoke {a : Word32} {c : ConcreteValue}
    (read : readScalarField initial.host.runtime.heap a i off ty = .ok c) :
    (scalarProjFn i off (scalarKind ty).abiKind).invoke initial [.i32 (UInt32.ofNat a.value)] =
      .Return [physicalOfLane c.toLaneValue] (clearFailure initial) := by
  cases ty <;> simp only [readScalarField, Except.map] at read
  all_goals
    first
    | contradiction
    | split at read <;> cases read
      simp only [scalarProjFn, scalarProjStep, clearFailure, Word32.ofUInt32_ofNat_value,
        scalarKind, BoxedScalarKind.abiKind, *]
      rfl

/-- Successful scalar field projections preserve the bits and lane of the
checked read, including IEEE float payloads. -/
theorem scalar_projection_segment
    (rhs : decl.value = .sproj i off x)
    (ctrl : st.control = .code sc (.let decl tail))
    (step : Spec.step mod policy oracle st = .inr next)
    (compiled : compileLetValue ctx decl = .ok code)
    (emitted : instructions source fn labels (code ++ [.localSet decl.fvarId]) = .ok program)
    (used : need x)
    (rel : MemRel reuse tables st.rt.heap initial.host.runtime.heap m)
    (image : LocalImage m sc need fn ls)
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse source = .ok hosts)
    (constAtomic : ∀ v, isAtomic (.const v) = true)
    (getAtomic : ∀ i, isAtomic (.localGet i) = true)
    (setAtomic : ∀ i, isAtomic (.localSet i) = true)
    (law : TraceStepLaw
      (targetStepWithTerminal isAtomic trace terminal classify target.wasmModule hosts.env)
      (fun s => trace s.store) (fun s => world s.store))
    (rest : Wasm.Program) (frames : List StructuredWasmFrame) (time : Nat) :
    let machine := structuredTargetTraceMachineWithTerminal isAtomic trace world
      terminal classify target.wasmModule hosts.env law
    ∃ advance : SegmentAdvance (target := machine)
      (ReadAfter st sc decl.fvarId tail m need fn initial ls rest frames)
      next time ⟨initial, .running ls (program ++ rest), frames⟩,
        advance.segment.last = time + 3 := by
  obtain ⟨v, obj, t, w, shape, get, ctor, field, state⟩ := step_scalar rhs ctrl step
  obtain ⟨a, lookup, arg⟩ := image.receiver used get ctor
  obtain ⟨c, read, val⟩ := rel.heap.sproj arg ctor field
  obtain rfl := scalar_compiled rhs shape compiled
  have selected : FirTalos.Concrete.hostFn? (.scalarProj i off (scalarKind t).abiKind) =
      some (scalarProjFn i off (scalarKind t).abiKind) := by
    cases t <;> first | rfl | contradiction
  exact read_segment (op := .scalarProj i off (scalarKind t).abiKind) image
    lookup state val emitted ((FirTalos.Concrete.hostFnIn?_plain rfl reuse).trans (congrArg _ selected)) rfl rfl ((Hosting.wrap_scalarProj rel arg ctor field).trans (scalar_invoke read)) adapted resolved
    constAtomic getAtomic setAtomic law rest frames time

private theorem unbox_compiled
    (rhs : decl.value = .unbox x)
    (shape : ImpureType.ofExpr? decl.type = some (.scalar ty))
    (compiled : compileLetValue ctx decl = .ok code) :
    code = [.localGet x, .call (.runtime (.unbox (scalarKind ty).abiKind))] := by
  unfold compileLetValue at compiled
  rw [rhs] at compiled
  have dest : letValueKind decl = .ok (scalarKind ty).abiKind := by
    unfold letValueKind
    rw [rhs]
    exact scalar_abi shape
  cases src : findLocalKind? ctx.localKinds x with
  | none => simp [dest, getLocal, src, bind, Except.bind] at compiled
  | some a =>
    simp only [dest, getLocal, src, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at compiled
    exact compiled.symm

private theorem step_unbox
    (rhs : decl.value = .unbox x)
    (ctrl : st.control = .code sc (.let decl tail))
    (step : Spec.step mod policy oracle st = .inr next) :
    ∃ v t w, ImpureType.ofExpr? decl.type = some (.scalar t) ∧
      sc.get x = .ok v ∧ Spec.unbox st.rt.heap v t = .ok w ∧
      next = {st with control := .code (Spec.boundScope sc decl.fvarId (.scalar w)) tail} := by
  have eval := evalLet_of_step ctrl step
  unfold Spec.evalLet at eval
  obtain ⟨t, shape, eval⟩ := Spec.bind_ok eval
  dsimp only at eval
  rw [rhs] at eval
  dsimp only at eval
  cases t <;> try contradiction
  rename_i t
  dsimp only at eval
  obtain ⟨v, get, eval⟩ := Spec.bind_ok eval
  obtain ⟨w, read, eval⟩ := Spec.bind_ok eval
  simp only [pure_bind, Spec.continueLet] at eval
  obtain ⟨_, check, result⟩ := Spec.bind_ok eval
  cases result
  obtain rfl := checked_scalar check
  exact ⟨v, t, w, Spec.need_ok shape, get, read, rfl⟩

private theorem LocalImage.unboxing {w : Spec.ScalarValue .bits32}
    (image : LocalImage m sc need fn ls)
    (used : need x) (get : sc.get x = .ok v)
    (read : Spec.unbox st.rt.heap v ty = .ok w) :
    ∃ a, image.locals x = some (.word32 a) ∧ SpecValueRel m (.word32 a) v := by
  obtain ⟨c, found, val⟩ := image.reads used get
  cases val with
  | tagged p bound => exact ⟨_, found, .tagged _ bound⟩
  | heap l a mapped heap => exact ⟨_, found, .heap _ _ mapped heap⟩
  | _ => contradiction

private theorem unbox_result (w : Spec.ScalarValue .bits32) :
    SpecValueRel m (ConcreteValue.ofLaneValue (boxInput w).lane) (.scalar w) := by
  cases w <;> constructor

/-- Tagged and heap-boxed scalars use the same host call sequence.
The checked source type determines the resolver entry and the result lane. -/
theorem unbox_segment
    (rhs : decl.value = .unbox x)
    (ctrl : st.control = .code sc (.let decl tail))
    (step : Spec.step mod policy oracle st = .inr next)
    (compiled : compileLetValue ctx decl = .ok code)
    (emitted : instructions source fn labels (code ++ [.localSet decl.fvarId]) = .ok program)
    (used : need x)
    (rel : MemRel reuse tables st.rt.heap initial.host.runtime.heap m)
    (image : LocalImage m sc need fn ls)
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse source = .ok hosts)
    (constAtomic : ∀ v, isAtomic (.const v) = true)
    (getAtomic : ∀ i, isAtomic (.localGet i) = true)
    (setAtomic : ∀ i, isAtomic (.localSet i) = true)
    (law : TraceStepLaw
      (targetStepWithTerminal isAtomic trace terminal classify target.wasmModule hosts.env)
      (fun s => trace s.store) (fun s => world s.store))
    (rest : Wasm.Program) (frames : List StructuredWasmFrame) (time : Nat)
    (large : reuse = .frontier ∨ FirTalos.Concrete.BoxedLarge st.rt.heap := by exact .inl rfl) :
    let machine := structuredTargetTraceMachineWithTerminal isAtomic trace world
      terminal classify target.wasmModule hosts.env law
    ∃ advance : SegmentAdvance (target := machine)
      (ReadAfter st sc decl.fvarId tail m need fn initial ls rest frames)
      next time ⟨initial, .running ls (program ++ rest), frames⟩,
        advance.segment.last = time + 3 := by
  obtain ⟨v, t, w, shape, get, ok, state⟩ := step_unbox rhs ctrl step
  obtain ⟨a, lookup, arg⟩ := image.unboxing used get ok
  have read := rel.heap.unbox arg ok
  obtain rfl := unbox_compiled rhs shape compiled
  have selected : FirTalos.Concrete.hostFn? (.unbox (scalarKind t).abiKind) =
      some (unboxFn (scalarKind t)) := by cases t <;> rfl
  have invoke : (unboxFn (scalarKind t)).invoke initial [.i32 (UInt32.ofNat a.value)] =
      .Return [physicalOfLane (ConcreteValue.ofLaneValue (boxInput w).lane).toLaneValue]
        (clearFailure initial) := by
    simp only [unboxFn, unboxStep, clearFailure, Word32.ofUInt32_ofNat_value, read]
    cases w <;> rfl
  exact read_segment (op := .unbox (scalarKind t).abiKind) image
    lookup state (unbox_result w) emitted ((FirTalos.Concrete.hostFnIn?_plain rfl reuse).trans (congrArg _ selected)) rfl rfl ((Hosting.wrap_unbox rel arg ok large).trans invoke) adapted resolved
    constAtomic getAtomic setAtomic law rest frames time

private theorem shared_compiled
    (rhs : decl.value = .isShared x)
    (compiled : compileLetValue ctx decl = .ok code) :
    code = [.localGet x, .call (.runtime .isShared)] := by
  unfold compileLetValue at compiled
  rw [rhs] at compiled
  cases dest : letValueKind decl with
  | error => simp [dest, bind, Except.bind] at compiled
  | ok k =>
    cases src : findLocalKind? ctx.localKinds x with
    | none => simp [dest, getLocal, src, bind, Except.bind] at compiled
    | some a =>
      simp only [dest, getLocal, src, bind, Except.bind] at compiled
      split at compiled
      · cases compiled
        rfl
      · contradiction

private theorem step_shared
    (rhs : decl.value = .isShared x)
    (ctrl : st.control = .code sc (.let decl tail))
    (step : Spec.step mod policy oracle st = .inr next) :
    ∃ l c, sc.get x = .ok (.object (.heap l)) ∧ Spec.live st.rt.heap l = .ok c ∧
      next = {st with
        control := .code (Spec.boundScope sc decl.fvarId
          (.scalar (.uint8 (if policy.choose c then 0 else 1)))) tail} := by
  have eval := evalLet_of_step ctrl step
  unfold Spec.evalLet at eval
  obtain ⟨t, _, eval⟩ := Spec.bind_ok eval
  dsimp only at eval
  rw [rhs] at eval
  dsimp only at eval
  obtain ⟨v, get, eval⟩ := Spec.bind_ok eval
  obtain ⟨l, loc, eval⟩ := Spec.bind_ok eval
  obtain ⟨c, live, eval⟩ := Spec.bind_ok eval
  simp only [pure_bind, Spec.continueLet] at eval
  obtain ⟨_, check, result⟩ := Spec.bind_ok eval
  cases result
  obtain rfl := checked_scalar check
  have atLoc := Spec.need_ok loc
  unfold Spec.Value.loc? at atLoc
  split at atLoc <;> cases atLoc
  exact ⟨_, _, get, live, rfl⟩

/-- The actual RC header read chooses precisely the flag returned by the
contract's sticky policy, including the saturated and persistent cases. -/
theorem isShared_segment
    (rhs : decl.value = .isShared x)
    (ctrl : st.control = .code sc (.let decl tail))
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle st = .inr next)
    (compiled : compileLetValue ctx decl = .ok code)
    (emitted : instructions source fn labels (code ++ [.localSet decl.fvarId]) = .ok program)
    (used : need x)
    (rel : MemRel reuse tables st.rt.heap initial.host.runtime.heap m)
    (image : LocalImage m sc need fn ls)
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse source = .ok hosts)
    (constAtomic : ∀ v, isAtomic (.const v) = true)
    (getAtomic : ∀ i, isAtomic (.localGet i) = true)
    (setAtomic : ∀ i, isAtomic (.localSet i) = true)
    (law : TraceStepLaw
      (targetStepWithTerminal isAtomic trace terminal classify target.wasmModule hosts.env)
      (fun s => trace s.store) (fun s => world s.store))
    (rest : Wasm.Program) (frames : List StructuredWasmFrame) (time : Nat) :
    let machine := structuredTargetTraceMachineWithTerminal isAtomic trace world
      terminal classify target.wasmModule hosts.env law
    ∃ advance : SegmentAdvance (target := machine)
      (ReadAfter st sc decl.fvarId tail m need fn initial ls rest frames)
      next time ⟨initial, .running ls (program ++ rest), frames⟩,
        advance.segment.last = time + 3 := by
  obtain ⟨l, c, get, live, state⟩ := step_shared rhs ctrl step
  obtain ⟨cv, lookup, arg⟩ := image.reads used get
  cases arg with
  | heap _ a mapped heap =>
    have read := rel.heap.isShared (.heap _ _ mapped heap) live
    obtain rfl := shared_compiled rhs compiled
    have selected : FirTalos.Concrete.hostFn? .isShared = some isSharedFn := rfl
    let flag : UInt8 := if (Spec.stickyRcPolicy .bits32).choose c then 0 else 1
    have invoke : isSharedFn.invoke initial [.i32 (UInt32.ofNat a.value)] =
        .Return [physicalOfLane (ConcreteValue.word32 (Word32.ofUInt8 flag)).toLaneValue]
          (clearFailure initial) := by
      simp only [isSharedFn, isSharedStep, clearFailure, Word32.ofUInt32_ofNat_value, read, flag]
      split <;> rfl
    exact read_segment (op := .isShared) image lookup state
      (.uint8 flag) emitted ((FirTalos.Concrete.hostFnIn?_plain rfl reuse).trans (congrArg _ selected)) rfl rfl ((Hosting.wrap_isShared rel (.heap _ _ mapped heap) live).trans invoke) adapted resolved
      constAtomic getAtomic setAtomic law rest frames time

end FirTalos.HostedSteps
