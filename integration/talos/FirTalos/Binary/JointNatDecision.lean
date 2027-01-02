module

public import Fir.Compiler.NumberAdmission
public import FirTalos.Binary.ExternalWordHost
public import FirTalos.Binary.JointFixedWidth
public import FirTalos.Binary.JointNumberSteps
import all Fir.Wasm.Emit.ResidentBigNumeric
import all Fir.Wasm.Emit.ResidentLinker
import all FirTalos.Binary.NatDecisionContract

/-!
# The decisions of naturals and integers as an entry

`Nat.decEq`, `Nat.decLt`, `Nat.decLe` and the same three of `Int`. The host
answers a scalar and keeps the heap. The emitted helpers validate a big number
before they read it. What they check follows from the relation between the heaps
(`Free.numbers`), so the entry has no premise about the arguments of a run.

* `served`: the table answers a boolean for typed live arguments.
* `canonical`: each argument satisfies the validators, for every related heap.
* `code`: the two steps of the linker, from `JointNumberSteps.lean`.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking.Joint.Decision

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Binary FirTalos.Linking.NatDecision FirTalos.Binary.NatDecisionContract
open FirTalos.Binary.ExternalWords FirTalos.Binary.ExternalOracleBridge FirTalos.Binary.HelperStays
open FirTalos.Binary.ExternalSlots FirTalos.Binary.CompiledDecode
open Fir.Wasm.Emit.BinaryNames (prepare)
open FirTalos.Concrete (externalVoidFn externalFn)
open private callSitePolicyForStep from Fir.Wasm.Emit.ResidentLinker
open Fir.Wasm.Emit.ResidentLinker (applyStep applySteps callSiteRewritesForStep)
open private natDecisionCallSiteRewriteFor from Fir.Wasm.Emit.ResidentBigNumeric
open Fir.Wasm.Emit.ResidentBigNumeric (natAddCallSiteRewriteFor natSubCallSiteRewriteFor)
open Fir.Wasm.Emit.ResidentBigNumeric (natDecisionCallSiteBody inlineDecisionLeftLocal
  inlineDecisionRightLocal inlineDecisionResultLocal internalCallSiteRewrites)
open private array_to_two numExtName_natAdd numExtName_natSub numExtName_natDecEq numExtName_natDecLt numExtName_natDecLe
  numExtName_intDecEq numExtName_intDecLt numExtName_intDecLe from FirTalos.Binary.NatDecisionContract

/-! ## The host side -/

/-- The source declares the decision `n` with its Lean signature. -/
def Typed (m : Spec.Module) (n : Name) : Prop :=
  IsNatDecisionDecl n ∧ NatDecisionDeclaration m n

theorem not_read {n : Name} (h : IsNatDecisionDecl n) : isArrayRead n = false := by
  rcases h with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> cases k <;> decide

theorem host_same {m : Spec.Module} {n : Name} (h : IsNatDecisionDecl n) (io : (m.metaOf n).publicIO = false)
    (args : Array ConcreteValue) (s : MemoryState) (w : Nat) :
    tableHost m n args s w = scalarExternalTarget m n args s w := by
  simp [tableHost, not_read h, scalarExternalTarget, withPublicHost, io]

theorem request_private {m : Spec.Module} {entry : Name} (p : ProgramFacts m entry) {q : Spec.Request .bits32}
    (t : NatDecisionDeclaration m q.name) (wf : q.wellFormed m) : (m.metaOf q.name).publicIO = false ∧ q.publicIO = false := by
  obtain ⟨_, d, found, ext, _, _, io, _⟩ := wf
  have := p.priv _ d found _ ext (t d found _ ext).1
  exact ⟨this, io.symm.trans this⟩

/-- The answer of the table at a typed request. -/
theorem answers {m : Spec.Module} {entry : Name} (p : ProgramFacts m entry) {q : Spec.Request .bits32}
    {h : Spec.Heap .bits32} (t : Typed m q.name) (wf : q.wellFormed m) (typed : q.typed h = true)
    (live : LiveArgs h q.args) (w : Nat) :
    ∃ b : Bool, tablePrimitives.meaning q h w = .ok (.scalar (.uint8 (if b then 1 else 0))) h w ∧
      scalarPrimitives.meaning q h w = .ok (.scalar (.uint8 (if b then 1 else 0))) h w := by
  obtain ⟨b, reply⟩ := natDecision_reply_of_typed (w := w) t.2 p.accepted wf (request_private p t.2 wf).2 typed live
  refine ⟨b, ?_, reply⟩
  simp only [tablePrimitives, Contract.Primitives.select, not_read t.1, Bool.false_eq_true, ↓reduceIte]
  exact reply

theorem served : Served tablePrimitives tableHost Typed where
  total w p t wf typed live _ _ := let ⟨_, eq, _⟩ := answers p t wf typed live w; ⟨_, _, eq⟩
  related {m entry tables q h h' s am args w v} p t wf typed live _ mem vals ok := by
    obtain ⟨b, eq, reply⟩ := answers p t wf typed live w
    rw [eq] at ok
    cases ok
    refine .inr ⟨lane _, s, am, ?_, Nat.le_refl _, .refl _, mem, lane_rel _, Nat.le_refl _, Nat.le_add_right _ _⟩
    rw [host_same t.1 (request_private p t.2 wf).1]
    exact scalar_target (request_private p t.2 wf).1 wf live mem.heap vals reply

/-! ## The arguments are canonical -/

section Canonical
variable {tables : ClosureTables} {h : Spec.Heap .bits32} {s t : MemoryState} {am : AddrMap} {start : Nat}

theorem object_of_natural {x : Word32} {n : Nat} (read : readNatural s x = .ok n) :
    readObject s x = some (.natural n) := by
  have run := read
  unfold readNatural at run
  unfold readObject
  cases hdr : s.readLiveHeader x with
  | error e => simp [hdr, liftMemory, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at run; split at run <;> cases run
  | ok r =>
    have kind : r.kind = .natural := by
      by_contra other
      have no : (r.kind == .natural) = false := by
        revert other; cases r.kind <;> intro h <;> first | rfl | exact absurd rfl h
      simp [hdr, liftMemory, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, no] at run
    simp [kind, read, Except.toOption]

theorem object_of_integer {x : Word32} {i : Int} (read : readInteger s x = .ok i) :
    readObject s x = some (.integer i) := by
  have run := read
  unfold readInteger at run
  unfold readObject
  cases hdr : s.readLiveHeader x with
  | error e => simp [hdr, liftMemory, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at run; split at run <;> cases run
  | ok r =>
    have kind : r.kind = .integer := by
      by_contra other
      have no : (r.kind == .integer) = false := by
        revert other; cases r.kind <;> intro h <;> first | rfl | exact absurd rfl h
      simp [hdr, liftMemory, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, no] at run
    simp [kind, read, Except.toOption]

/-- **An object reference is canonical for both validators.** The view of the
linked memory gives the least address, and `Free` gives everything else. -/
theorem canonical (view : Mirrors start s t) (base : heapBase ≤ start) (rel : MemRel true tables h s am)
    {x : Word32} {r : Spec.ObjectRef .bits32} (val : SpecValueRel am (.word32 x) (.object r))
    (live : ∀ l, r = .heap l → Spec.LiveAt h l) :
    CanonicalNatOperand start s x ∧ CanonicalIntOperand start s x := by
  cases val with
  | tagged n bound => exact canonicalOperand_of_encodeImmediate start s n bound
  | heap l _ map heap =>
    obtain ⟨c, cell, alive⟩ := live l rfl
    have free := rel.2
    have obj := readObject_eq rel.heap map heap cell alive
    constructor
    · intro n read
      rw [object_of_natural read] at obj
      have is : c.object = .natural n := by
        split at obj
        · exact (Option.some.inj obj).symm
        · cases obj
      obtain ⟨hdr, live', _⟩ := rel.heap.at_live cell alive map
      obtain ⟨hdr, adm⟩ := natural_admission rel.heap free cell alive map is (Nat.le_trans base (view.above live'))
      exact ⟨hdr, adm, fun _ lo hi => view.own free.blocks cell alive map adm.headerRead lo hi⟩
    · intro i read
      rw [object_of_integer read] at obj
      have is : c.object = .integer i := by
        split at obj
        · exact (Option.some.inj obj).symm
        · cases obj
      obtain ⟨hdr, live', words, kind, mark, count, sign, three, extent, limbs, big, own, inside⟩ :=
        integer_admission rel.heap free cell alive map is
      exact ⟨hdr, ⟨live', words, Nat.le_trans base (view.above live'), kind, mark, count, sign, three, extent, limbs, big, own, inside⟩,
        fun _ lo hi => view.own free.blocks cell alive map live' lo hi⟩

/-- The two arguments of a typed decision are objects. -/
theorem objects {q : Spec.Request .bits32} (dec : IsNatDecisionDecl q.name) (io : q.publicIO = false)
    (typed : q.typed h = true) (two : q.args.size = 2) : ∀ v ∈ q.args, ∃ r, v = .object r := by
  obtain ⟨x, y, args⟩ := array_to_two two
  have both : (∃ T : Spec.ArgType, (T = .nat ∨ T = .int) ∧ T.admits h x = true ∧ T.admits h y = true) := by
    rcases dec with ⟨k, name⟩ | ⟨k, name⟩
    · have types : Spec.argTypes .bits32 q.name = some [.nat, .nat] := by rw [name]; cases k <;> rfl
      simp only [Spec.Request.typed, io, types, args, Bool.false_or, Bool.and_eq_true] at typed
      exact ⟨.nat, .inl rfl, by simpa using typed.1.1⟩
    · have types : Spec.argTypes .bits32 q.name = some [.int, .int] := by rw [name]; cases k <;> rfl
      simp only [Spec.Request.typed, io, types, args, Bool.false_or, Bool.and_eq_true] at typed
      exact ⟨.int, .inr rfl, by simpa using typed.1.1⟩
  have one {T : Spec.ArgType} (which : T = .nat ∨ T = .int) {v : Spec.Value .bits32} (ok : T.admits h v = true) :
      ∃ r, v = .object r := by
    cases v with
    | object r => exact ⟨r, rfl⟩
    | _ => rcases which with rfl | rfl <;> simp [Spec.ArgType.admits, Spec.ArgType.admits.kind] at ok
  obtain ⟨T, which, a, b⟩ := both
  intro v mem
  rw [args] at mem
  rcases (by simpa using mem : v = x ∨ v = y) with rfl | rfl
  · exact one which a
  · exact one which b

theorem Typed.two {m : Spec.Module} {q : Spec.Request .bits32} (t : Typed m q.name) (wf : q.wellFormed m) :
    q.args.size = 2 := by
  obtain ⟨_, d, found, ext, params, _, _, _, _, bound⟩ := wf
  have types := congrArg List.length (t.2 d found _ ext).2.2.1
  rw [← (Spec.RC.bindParams_typed bound).1, params]
  simpa using types

/-- A call that a run can make satisfies the guard of the operation proofs. -/
theorem guarded {m : Spec.Module} {entry : Name} (p : ProgramFacts m entry) {n : Name} (dec : Typed m n)
    (view : Mirrors start s t) (base : heapBase ≤ start) {args : Array ConcreteValue}
    (call : TypedCall m tables n args s) : CanonicalLiveCall m tables start n args s := by
  obtain ⟨q, h, am, rfl, wf, typed, live, _, mem, vals⟩ := call
  refine ⟨⟨q, h, am, rfl, wf, live, mem, vals⟩, fun v at_ x eq => ?_⟩
  obtain ⟨i, lt, rfl⟩ := Array.getElem_of_mem at_
  have rel := vals.2 i lt (by rw [← vals.1]; exact lt)
  have inside := Array.getElem_mem (by rw [← vals.1]; exact lt : i < q.args.size)
  obtain ⟨r, obj⟩ := objects dec.1 (request_private p dec.2 wf).2 typed (dec.two wf) _ inside
  rw [eq, obj] at rel
  exact canonical view base mem rel fun l is => live l (.root inside (by rw [obj, is]; rfl))

end Canonical

/-! ## The linker side -/

/-- The helper of each decision. -/
def Helper (n : Name) (f : FwFunction) : Prop :=
  (∃ k, n = natDecisionDecl k ∧ f = natDecisionFunction k) ∨ ∃ k, n = intDecisionDecl k ∧ f = intDecisionFunction k

theorem Helper.mem {n : Name} {f : FwFunction} (h : Helper n f) : f ∈ decisionHelpers := by
  rcases h with ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩ <;> cases k <;>
    simp [natDecisionFunction, intDecisionFunction, decisionHelpers, decisionExternalHelpers]

theorem rooted {f : FwFunction} (mem : f ∈ decisionHelpers) {m out : FwModule}
    (ok : applyStep false .bigNumeric m = .ok out) : Rooted out.functions f := by
  have has := bigNumeric_has_decisionHelpers (CompiledAbi.mapError_ok ok)
  refine ⟨has f mem, (decisionHelpers_group f mem).1, (decisionHelpers_group f mem).2.imp ?_ _,
    decisionHelpers_isHelper f mem, decisionHelpers_nonempty f mem⟩
  rintro _ ⟨g, there, rfl⟩
  obtain ⟨k, at_, same⟩ := has g there
  exact ⟨k, at_, same.name⟩

theorem code : Number.NumberCode IsNatDecisionDecl natDecisionTargetCode Helper where
  numeric := by rintro n (⟨k, rfl⟩ | ⟨k, rfl⟩) <;> cases k <;> decide_names
  final := by
    rintro n (⟨k, rfl⟩ | ⟨k, rfl⟩) <;> cases k <;>
      simp [Number.FinalCode, internalCallSiteRewrites, natDecisionTargetCode, natDecisionDecl, intDecisionDecl,
        natDecisionCallSiteRewriteFor, natAddCallSiteRewriteFor, natSubCallSiteRewriteFor,
        numExtName_natAdd, numExtName_natSub, numExtName_natDecEq, numExtName_natDecLt, numExtName_natDecLe,
        numExtName_intDecEq, numExtName_intDecLt, numExtName_intDecLe]
  has := by
    rintro n (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · have made : Helper (natDecisionDecl k) (natDecisionFunction k) := .inl ⟨k, rfl, rfl⟩
      refine ⟨_, made, ?_, rooted made.mem⟩
      rw [natDecisionTargetCode_nat]
      cases k <;> simp [natDecisionCallSiteBody, natDecisionCmp, Calls, CallsOne]
    · have made : Helper (intDecisionDecl k) (intDecisionFunction k) := .inr ⟨k, rfl, rfl⟩
      refine ⟨_, made, ?_, rooted made.mem⟩
      rw [natDecisionTargetCode_int]
      simp [Calls, CallsOne]

/-- Only the decisions of naturals have inline code with locals. -/
def scratch : CallTarget → List FVarId
  | .declaration `Nat.decEq | .declaration `Nat.decLt | .declaration `Nat.decLe =>
    [inlineDecisionLeftLocal, inlineDecisionRightLocal, inlineDecisionResultLocal]
  | _ => []

theorem scratch_nat (k : DecisionKind) : scratch (.declaration (natDecisionDecl k)) =
    [inlineDecisionLeftLocal, inlineDecisionRightLocal, inlineDecisionResultLocal] := by
  cases k <;> rfl

theorem scratch_only {t : CallTarget} {v : FVarId} (mem : v ∈ scratch t) :
    ∃ k, t = .declaration (natDecisionDecl k) := by
  unfold scratch at mem
  split at mem
  · exact ⟨.eq, rfl⟩
  · exact ⟨.lt, rfl⟩
  · exact ⟨.le, rfl⟩
  · cases mem

theorem policy_big (art : BinaryArtifact) (entries : Array Name) :
    .bigNumeric ∈ (Linker.artifactFrontPolicy art entries).steps := by
  simp [Linker.artifactFrontPolicy, ResidentLinker.closedApplicationAvailablePolicy, ResidentLinker.availableCommonSteps,
    ResidentLinker.closedApplicationFamilySteps]

theorem reserved {t : CallTarget} {v : FVarId} (mem : v ∈ scratch t) (art : BinaryArtifact) (entries : Array Name) :
    ∃ s ∈ (Linker.artifactFrontPolicy art entries).steps, ∃ r ∈ callSiteRewritesForStep s,
      r.target = t ∧ v ∈ r.locals.map (·.1) := by
  obtain ⟨k, rfl⟩ := scratch_only mem
  rw [scratch_nat] at mem
  refine ⟨.bigNumeric, policy_big art entries,
    natDecisionCallSiteRewriteFor (natDecisionDecl k) (natDecisionFunction k).name (natDecisionCmp k), ?_, rfl, ?_⟩
  · cases k <;> simp [callSiteRewritesForStep, callSitePolicyForStep, ResidentBigNumeric.callSiteRewrites,
      natDecisionDecl, natDecisionFunction, natDecisionCmp, ResidentBigNumeric.natDecEqFunction,
      ResidentBigNumeric.natDecLtFunction, ResidentBigNumeric.natDecLeFunction]
  · simpa [natDecisionCallSiteRewriteFor] using mem

theorem apart {k : DecisionKind} {f : FwFunction} (h : LocalsApart (scratch (.declaration (natDecisionDecl k))) f) :
    NatDecisionLocalsDisjoint f := by
  rw [scratch_nat] at h
  exact ⟨fun e mem => by simpa using h.1 e mem, fun e mem => by simpa using h.2 e mem⟩

/-! ## The entry -/

/-- **The six decisions are an entry.** It has no premise. In particular no
argument of a run is assumed to be canonical. -/
noncomputable def entry : HelperEntry tablePrimitives tableHost where
  covers m t := ∃ n, t = .declaration n ∧ Typed m n
  owns t := ∃ n, t = .declaration n ∧ IsNatDecisionDecl n
  owned := fun ⟨n, eq, h⟩ => ⟨n, eq, h.1⟩
  make _ t p fs := ∃ n f, t = .declaration n ∧ IsNatDecisionDecl n ∧ Helper n f ∧ p = natDecisionTargetCode n ∧ fs = [f]
  scratch := scratch
  reserved := reserved
  names := by rintro m n ⟨_, eq, h⟩; cases eq; exact h.1.not_flat
  ordinary := by rintro m n d attr ⟨_, eq, h⟩ found ext; cases eq; exact (h.2 d found attr ext).1
  free := by
    rintro _ _ _ _ ⟨n, f, _, _, made, _, rfl⟩ g mem
    cases List.mem_singleton.mp mem
    exact decisionHelpers_free _ made.mem
  falls := by rintro _ _ _ _ ⟨n, f, _, own, _, rfl, _⟩; exact natDecisionTargetCode_falls own
  served := {
    total := by rintro m entry tables q h s am w p ⟨_, eq, t⟩; cases eq; exact served.total w p t
    related := by rintro m entry tables q h h' s am args w v p ⟨_, eq, t⟩; cases eq; exact served.related p t }
  installed := code.installed
  operates := by
    intro mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts site l row imp orig at_ t
      covered fs made _ clean n T start tables j q hit V R view full cut ends env' store mode
    obtain ⟨nm, eq, typed⟩ := covered
    have key : row.key = .external nm := by
      have eq : targetOf art.source row = .declaration nm := eq
      unfold targetOf at eq
      split at eq
      · next k => cases eq; exact k
      · cases eq
    have teq : t = .declaration nm := eq
    rw [teq] at made clean
    obtain ⟨_, _, e, _, _, call, _⟩ := made
    cases e
    obtain ⟨types, kind?, hostRow, _, _, _, hostAt, fn⟩ := Concrete.resolveHostsIn_external_at site.resolved orig key
    have hostAt : hosts.env.funcs[l]? = some hostRow.function := by
      simp [FirTalos.Concrete.ResolvedHosts.env, List.getElem?_map, hostAt]
    refine mode.lift at_ hostAt ?_
    have shape : ∃ o : ExternalOperation, o.name = nm ∧
        (hostRow.function = externalVoidFn o ∨ ∃ k, hostRow.function = externalFn o k) := by
      cases kind? with
      | none => exact ⟨_, rfl, .inl fn⟩
      | some k => exact ⟨_, rfl, .inr ⟨k, fn⟩⟩
    obtain ⟨o, named, shape⟩ := shape
    have base : heapBase ≤ start := store.allocating.startBase
    refine Operation.retarget (one := canonicalLiveTarget mod tables start (scalarExternalTarget mod))
      (fun heap => heapBase ≤ heap.heapCursor) store.scalar ?_
      (fun rel => Nat.le_trans base (store.allocating.startLe rel)) at_ hostAt shape
      (fun store' low => natDecision_operation_of_code site.program.accepted site.compiled typed.2 site.program.priv
        site.bytes site.imports.same site.imports.base site.resolved call ?_ store' low hit orig at_ key typed.1)
    · intro a b rel args w
      obtain ⟨_, _, view⟩ := (store.reading.store rel).memory
      rw [named]
      by_cases here : TypedCall mod tables nm args a.host.runtime.heap
      · left
        have there := guarded site.program typed view base here
        have io : (mod.metaOf nm).publicIO = false := by
          obtain ⟨q, _, _, rfl, wf, _⟩ := here
          exact (request_private site.program typed.2 wf).1
        simp [typedTarget, here, canonicalLiveTarget, there, host_same typed.1 io]
      · exact .inr ⟨"no related typed arguments", by simp only [typedTarget, here, ↓reduceIte]⟩
    · rintro k rfl f mem call
      exact apart (clean f mem call)

/-- The table with the fixed-width family and the decisions. -/
noncomputable def withFixed : HelperEntry tablePrimitives tableHost :=
  Fixed.entry.union entry (by
    rintro _ ⟨n, rfl, supp⟩ ⟨_, eq, dec⟩
    cases eq
    have pure := supp.1
    unfold FirTalos.Binary.LinkerFixedWidth.PureFixedWidthExt at pure
    revert pure
    rcases dec with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> cases k <;> exact Bool.eq_false_iff.mp (by decide_names))

end FirTalos.Linking.Joint.Decision
