module

public import FirTalos.Binary.FloatBridge
public import FirTalos.Binary.JointFixedWidth
import all Fir.LeanIR.FloatPrimitives
import all Fir.Wasm.Emit.ResidentFloat
import all FirTalos.Binary.ExternalWordReply
import all FirTalos.Binary.ExternalWordSignatures

/-!
# Private floating-point calls in the joint table

Derive the call shape from the installed helper and actual parameter binding.
The intermediate machine uses the existing typed target. In particular it
cannot discard a surplus argument through a zip in the unguarded leaf host.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking.Joint.Floats

open Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps
open FirTalos.Binary.FloatBridge FirTalos.Binary.LinkerFloat FirTalos.Binary.ExternalWords
open private tags_eq tag_eq from FirTalos.Binary.ExternalWordSignatures
open private unaryArgs binaryArgs from FirTalos.Binary.ExternalWordReply

private theorem asFloat {s : Spec.ScalarValue .bits32} (type : s.type = .float) :
    ∃ a, s = .float a := by cases s <;> first | contradiction | exact ⟨_, rfl⟩

private theorem shape (meaning : FloatPrimitives.Meaning) {q : Spec.Request .bits32}
    {env : Spec.Env .bits32}
    (params : q.params.toList.map (fun p => (ImpureType.ofExpr? p.type).bind impureTypeToAbiKind?) =
      (ResidentFloat.floatSignature meaning).params.toList.map some)
    (result : [impureTypeToAbiKind? q.result] =
      (ResidentFloat.floatSignature meaning).results.toList.map some)
    (bound : Spec.bindParams [] q.params q.args = .ok env) :
    ∃ x y, q.args = (floatCall x y meaning).args.map Spec.Value.scalar ∧
      q.result = .scalar (floatCall x y meaning).result.type := by
  cases meaning with
  | fromWord f =>
    obtain ⟨s, args, ts⟩ := unaryArgs (q := q) (a := .uint64)
      (tags_eq (ts := [.uint64]) params) bound
    have r := tag_eq (x := some q.result) (t := .float) (List.cons.inj result).1
    cases s <;> try contradiction
    rename_i x
    exact ⟨x, 0, by simpa [floatCall] using args, Option.some.inj r⟩
  | toWord f | unary f =>
    obtain ⟨s, args, ts⟩ := unaryArgs (q := q) (a := .float)
      (tags_eq (ts := [.float]) params) bound
    obtain ⟨x, rfl⟩ := asFloat ts
    refine ⟨x, 0, by simpa [floatCall] using args, Option.some.inj ?_⟩
    exact tag_eq (x := some q.result) (List.cons.inj result).1
  | binary f | decision f =>
    obtain ⟨s, t, args, ts, tt⟩ := binaryArgs (q := q) (a := .float) (b := .float)
      (tags_eq (ts := [.float, .float]) params) bound
    obtain ⟨x, rfl⟩ := asFloat ts
    obtain ⟨y, rfl⟩ := asFloat tt
    refine ⟨x, y, by simpa [floatCall] using args, Option.some.inj ?_⟩
    exact tag_eq (x := some q.result) (List.cons.inj result).1

def Typed (m : Spec.Module) (op : FloatPrimitives.Op) : Prop :=
  ∃ d attr, m.program.findDecl? op.entry.name = some d ∧ d.value = .extern attr ∧
    Spec.isPanicCore op.entry.name attr = false ∧ DeclSignature d (ResidentFloat.helper op)

theorem answers {m : Spec.Module} {entry : Lean.Name} (p : ProgramFacts m entry)
    (op : FloatPrimitives.Op) (t : Typed m op) {q : Spec.Request .bits32}
    (name : q.name = op.entry.name) (wf : q.wellFormed m) :
    ∃ x y, q.args = (floatCall x y op.entry.meaning).args.map Spec.Value.scalar ∧
      ∀ heap world, scalarPrimitives.meaning q heap world =
        .ok (.scalar (floatCall x y op.entry.meaning).result) heap world := by
  obtain ⟨d, attr, found, _, _, sig⟩ := t
  rw [← name] at found
  obtain ⟨_, d', found', _, params, result, _, mode, env, bound⟩ := wf
  cases Option.some.inj (found.symm.trans found')
  have owned : q.resultMode = .owned := by
    rw [← mode, (Spec.checkModule_sound (accepted_start p.accepted).1).mode found, name]
    cases op <;> (simp only [Spec.resultModeFor, FloatPrimitives.Op.entry]; decide_names)
  have abi : ResidentFloat.floatSignature op.entry.meaning =
      (ResidentFloat.helper op).signature := by
    have eq := (ResidentFloat.helper_spec op).2
    unfold ResidentFloat.expectedSignature? at eq
    rw [FloatPrimitives.find_entry] at eq
    cases op <;> exact Option.some.inj (by simpa [FloatPrimitives.Op.entry] using eq)
  have tags := sig.1
  have ret := sig.2
  rw [result] at ret
  obtain ⟨x, y, input, out⟩ := shape op.entry.meaning (q := q) (by
    rw [params, abi, tags]
    simp [Function.signature, Function.comp_def]) (by rw [abi]; exact ret) bound
  exact ⟨x, y, input, fun h w => float_reply op x y q h w name input out owned⟩

private theorem lanes {am : AddrMap} {vs : Array LaneValue} {xs : Array (Spec.ScalarValue .bits32)}
    (rel : TraceRel (SpecValueRel am) (vs.map ConcreteValue.ofLaneValue) (xs.map Spec.Value.scalar)) :
    vs.toList.map physicalOfLane = xs.toList.map physical := by
  have eq : vs = xs.map (fun x => (lane x).toLaneValue) := by
    apply Array.ext (by simpa using rel.1)
    intro i hv hx
    have r := rel.2 i (by simpa using hv) (by simpa using hx)
    simp only [Array.getElem_map] at r ⊢
    generalize vs[i] = v at r ⊢
    have hi : i < xs.size := by simpa using hx
    generalize xs[i] = x at r ⊢
    cases v <;> cases r <;> rfl
  simp [eq, physical, Function.comp_def]

open FirTalos.Binary.ExternalOracleBridge

private theorem notRead (op : FloatPrimitives.Op) {n : Lean.Name} (name : n = op.entry.name) :
    isArrayRead n = false := by rw [name]; cases op <;> rfl

private theorem hostReply {m : Spec.Module} {entry : Lean.Name} (p : ProgramFacts m entry)
    (op : FloatPrimitives.Op) (t : Typed m op) {q : Spec.Request .bits32} {heap : Spec.Heap .bits32}
    {tables : ClosureTables} {mem : MemoryState} {am : AddrMap} {args : Array ConcreteValue}
    {x : Spec.ScalarValue .bits32} {w : Nat}
    (name : q.name = op.entry.name) (wf : q.wellFormed m)
    (live : LiveArgs heap q.args) (rel : MemRel true tables heap mem am)
    (vals : TraceRel (SpecValueRel am) args q.args)
    (ok : scalarPrimitives.meaning q heap w = .ok (.scalar x) heap w) :
    tableHost m q.name args mem w = .ok (lane x) mem w none := by
  have priv : (m.metaOf q.name).publicIO = false := by
    obtain ⟨d, attr, found, ext, quiet, _⟩ := t
    rw [name]; exact p.priv _ d found attr ext quiet
  simpa [tableHost, notRead op name, scalarExternalTarget, withPublicHost, priv] using
    scalar_target priv wf live rel.heap vals ok

/-- A successful call of the typed private target has the exact physical
arguments of a bound source request, including its length. -/
theorem follows {m : Spec.Module} {entry : Lean.Name} (p : ProgramFacts m entry)
    (tables : ClosureTables) (op : FloatPrimitives.Op) (t : Typed m op) (agree : FirTalos.Binary.FloatBridge.Agrees op) :
    FloatFollows (externalImplOfOracle (typedTarget m tables (tableHost m))) op.entry.name := by
  intro req rt a name _ ok
  simp only [externalImplOfOracle, ExternalOracleReply, typedTarget] at ok
  by_cases here : TypedCall m tables req.name (req.args.map ConcreteValue.ofLaneValue) rt.heap
  · rw [ite_eq_left here] at ok
    obtain ⟨q, h, am, eq, wf, _, live, _, mem, vals⟩ := here
    have nm := eq.symm.trans name
    obtain ⟨x, y, input, reply⟩ := answers p op t nm wf
    have host := hostReply p op t nm wf live mem vals (reply h rt.world)
    rw [eq, host] at ok
    cases ok
    rw [input] at vals
    refine ⟨?_, rfl, rfl⟩
    unfold floatLaneSpec
    rw [lanes vals, agree x y]
    simp [physical, returnedLane_physical]
  · rw [ite_eq_right here] at ok
    cases ok

/-- The first stage uses the four operations whose semantics agree on every
raw lane. Future stages provide additional agreement proofs on the same type. -/
theorem follows_raw {m : Spec.Module} {entry : Lean.Name} (p : ProgramFacts m entry)
    (tables : ClosureTables) (op : FloatPrimitives.Op) (t : Typed m op) (raw : Raw op) :
    FloatFollows (externalImplOfOracle (typedTarget m tables (tableHost m))) op.entry.name := by
  exact follows p tables op t (agrees_raw op raw)

def Covers (stage : FloatPrimitives.Op → Prop) (m : Spec.Module) (n : Lean.Name) : Prop :=
  ∃ op, n = op.entry.name ∧ stage op ∧ Typed m op

private theorem meaning (op : FloatPrimitives.Op) {q : Spec.Request .bits32}
    (name : q.name = op.entry.name) (h : Spec.Heap .bits32) (w : Nat) :
    tablePrimitives.meaning q h w = scalarPrimitives.meaning q h w := by
  simp only [tablePrimitives, Contract.Primitives.select, notRead op name, Bool.false_eq_true, ↓reduceIte]

theorem served (stage : FloatPrimitives.Op → Prop) :
    Served tablePrimitives tableHost (Covers stage) where
  total w p t wf _ _ _ _ := by
    obtain ⟨op, name, _, typed⟩ := t
    obtain ⟨_, _, _, reply⟩ := answers p op typed name wf
    rw [meaning op name]
    exact ⟨_, _, reply _ w⟩
  related {m entry tables q h h' s am args w v} p t wf _ live _ mem vals ok := by
    obtain ⟨op, name, _, typed⟩ := t
    obtain ⟨x, y, _, reply⟩ := answers p op typed name wf
    rw [meaning op name, reply h w] at ok
    cases ok
    exact .inr ⟨_, _, am, hostReply p op typed name wf live mem vals (reply h w),
      Nat.le_refl _, .refl _, mem, lane_rel _, Nat.le_refl _, Nat.le_add_right _ _⟩

end FirTalos.Linking.Joint.Floats
