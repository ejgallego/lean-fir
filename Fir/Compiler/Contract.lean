module

public import Fir.Compiler.Target
public import Fir.Compiler.BinaryDomain
public import Fir.LeanIR.Spec.Proofs.Execution
public import Fir.LeanIR.Spec.Ownership.Check
public import Fir.Compiler.Unrefined
public import Fir.Wasm.Lower
public import Fir.Wasm.Concrete.SpecBridge
public import Fir.Wasm.Emit.TailCall
public import Fir.Wasm.Emit.CachedExport
public import Fir.Wasm.Emit.ResidentLinker
public import Fir.Wasm.Emit.ResidentPanicReport
public import Fir.Wasm.Emit.Binary
public import Fir.Wasm.Emit.BinaryNames

/-!
# Compiler correctness contracts (Tier 1 hosted Wasm32, Tier 3 public binary)

FIR's theorem starts at Final Impure LCNF and ends at Wasm32.

1. A call starts from a source runtime and a related target instance. The
   instance includes the lazy caches of constants, so the target starts from
   the same cached values as the source (`RelatedStart`).
2. A finished call ends in a target instance that represents a well-owned
   source runtime with the same contents: result, host-held objects, closure
   captures, caches (`ResultRel`). `ResultRel.legalNext` starts the next call.
3. Private primitives have one fixed meaning (`Primitives`). The host is
   arbitrary only for public I/O.
4. A target model must satisfy the laws in `TargetModel`. They exclude models
   that match no ABI, represent no heap, or never have headroom.
5. Panic reports that reach Final Impure LCNF stay visible. The theorem says
   nothing about reports that Lean dropped earlier (`SameIO`).

Not covered: threads, callbacks into Lean, `IO.Ref`, and inputs that hold
objects unknown to the module (`Known`).
-/

@[expose] public section

namespace Fir.Compiler.Contract

open Lean Fir.LeanIR Fir.Wasm.Concrete

abbrev HeapRelation := Spec.Heap .bits32 → MemoryState → AddrMap → Prop

/-! ## 1. Calls and results -/

/-- What an observer sees. A private function that panics or reads out of
bounds shows its message only, since a module without imports records no more.
Public I/O shows the whole event. -/
inductive Observed where
  | io (event : Spec.Event .bits32)
  | report (message : String)

def observed (m : Spec.Module) (e : Spec.Event .bits32) : Observed :=
  let panicCore := match (m.program.findDecl? e.name).map (·.value) with
    | some (.extern attr) => Spec.isPanicCore e.name attr
    | _ => false
  if panicCore then
    match e.args.back? with
    | some (.string message) => .report message
    | _ => .io e
  else if (m.metaOf e.name).publicIO then .io e
  else match e.report? with
    | some message => .report message
    | none => .io e

def mapEvents {E F R X : Type} (f : E → F) : Behavior E R X → Behavior F R X
  | .terminates t w r => .terminates (t.map f) w r
  | .definedFail t w e => .definedFail (t.map f) w e
  | .silentDiverges t w => .silentDiverges (t.map f) w
  | .reacts s => .reacts (f ∘ s)
  | .goesWrong t => .goesWrong (t.map f)
  | .exhausted t w e => .exhausted (t.map f) w e

/-- Elementwise relation between two lists of equal length. -/
def ListRel {α β : Type} (R : α → β → Prop) (xs : List α) (ys : List β) : Prop :=
  xs.length = ys.length ∧ ∀ (i : Nat) (h₁ : i < xs.length) (h₂ : i < ys.length), R xs[i] ys[i]

/-- `base` lists the shares the host keeps during the call. -/
structure SourceInput where
  args : Array (Spec.Value .bits32)
  base : List Spec.Location
  rt : Spec.Runtime .bits32

/-- The mutable state of an instance between calls. `caches` holds the filled
slots of lazy constants, in the order of the source globals. -/
structure InstanceState where
  mem : MemoryState
  caches : List (Name × ConcreteValue) := []

structure TargetInit where
  args : Array ConcreteValue
  hostAddrs : List Word32
  state : InstanceState
  world : Nat

/-- The final runtime itself, not an observation of it. An observation hides
reference counts and closure captures. -/
structure SourceResult where
  final : Spec.Runtime .bits32
  returned : Spec.Value .bits32
  mode : Spec.ResultMode
  base : List Spec.Location

/-- What the target semantics produces. The contract adds the host addresses. -/
structure RawTargetResult where
  final : InstanceState
  returned : ConcreteValue

structure TargetResult extends RawTargetResult where
  hostAddrs : List Word32

abbrev SourceBehavior := Behavior Observed SourceResult Empty
abbrev RawTargetBehavior := Behavior Observed RawTargetResult ExhaustionWitness
abbrev TargetBehavior := Behavior Observed TargetResult ExhaustionWitness

/-- The caller's addresses cannot change during a call. -/
def keepHost (init : TargetInit) : RawTargetBehavior → TargetBehavior
  | .terminates t w r => .terminates t w ⟨r,init.hostAddrs⟩
  | .definedFail t w f => .definedFail t w f
  | .silentDiverges t w => .silentDiverges t w
  | .reacts s => .reacts s
  | .goesWrong t => .goesWrong t
  | .exhausted t w e => .exhausted t w e

/-- Same constants cached, in the same order, with related values. -/
def CachesRel (addrMap : AddrMap) (globals : List (Name × Spec.Value .bits32))
    (caches : List (Name × ConcreteValue)) : Prop :=
  ListRel (fun g c => c.1 = g.1 ∧ SpecValueRel addrMap c.2 g.2) globals caches

/-- The same object without its fields. -/
def shape : Spec.HeapObject .bits32 → Spec.HeapObject .bits32
  | .ctor c => .ctor { c with objectFields := c.objectFields.map fun _ => .erased }
  | .closure f n xs => .closure f n (xs.map fun _ => .erased)
  | .array xs => .array (xs.map fun _ => .erased)
  | o => o

/-- Two values with the same complete contents, closure captures included.
Reference counts and sharing are ignored: `Ownership` covers the former, and
Lean programs cannot see the latter. -/
inductive Same (h k : Spec.Heap .bits32) : Spec.Value .bits32 → Spec.Value .bits32 → Prop
  | erased : Same h k .erased .erased
  | scalar (s) : Same h k (.scalar s) (.scalar s)
  | tagged (n) (p q) : Same h k (.object (.tagged n p)) (.object (.tagged n q))
  | heap {i j c d} : h[i]? = some c → k[j]? = some d → c.live = true → d.live = true →
      shape c.object = shape d.object →
      (∀ (n : Nat) (v w), c.object.fields[n]? = some v → d.object.fields[n]? = some w → Same h k v w) →
      Same h k (.object (.heap i)) (.object (.heap j))

/-- One address map relates the heap, the caches and the host's shares. -/
structure StateRel (HeapRel : HeapRelation) (addrMap : AddrMap) (rt : Spec.Runtime .bits32)
    (state : InstanceState) (base : List Spec.Location) (hostAddrs : List Word32) : Prop where
  heap : HeapRel rt.heap state.mem addrMap
  caches : CachesRel addrMap rt.globals state.caches
  host : ListRel (fun l addr => addrMap l = some addr ∧ addr.classify = .heap) base hostAddrs

def RelatedStart {backend : TargetBackend .bits32} {program : ImpureProgram}
    {entries : Array Name} {entry : Name} (HeapRel : HeapRelation)
    (_art : CompiledArtifact backend program entries entry)
    (input : SourceInput) (init : TargetInit) : Prop :=
  init.world = input.rt.world ∧ ∃ addrMap,
    StateRel HeapRel addrMap input.rt init.state input.base init.hostAddrs ∧
    TraceRel (SpecValueRel addrMap) init.args input.args

/-- Maximal runs of `Spec`, keeping the runtime at the final return. -/
def SourceBehaves (m : Spec.Module) (policy : Spec.ExclusivityPolicy .bits32)
    (oracle : Spec.ExternalOracle .bits32) (entry : Name) (input : SourceInput)
    (b : SourceBehavior) : Prop :=
  input.rt.trace = #[] ∧ ∃ raw,
    Spec.Runs m policy oracle (Spec.start m entry input.args input.rt) raw ∧
    match raw with
    | .terminates tr w obs => ∃ n v mode final,
        Spec.atTime m policy oracle (Spec.start m entry input.args input.rt) n =
          .inr ⟨.ret v mode, [], final⟩ ∧
        Spec.step m policy oracle ⟨.ret v mode, [], final⟩ = .inl (.terminates tr w obs) ∧
        b = .terminates ((Spec.publicTrace m tr).map (observed m)) w ⟨final,v,mode,input.base⟩
    | .definedFail tr w f => b = .definedFail ((Spec.publicTrace m tr).map (observed m)) w f
    | .silentDiverges tr w => b = .silentDiverges ((Spec.publicTrace m tr).map (observed m)) w
    | .reacts stream => b =
        mapEvents (observed m) (Spec.publicBehavior (R := SourceResult) (X := Empty) m input.rt.world (.reacts stream))
    | .goesWrong tr => b = .goesWrong ((Spec.publicTrace m tr).map (observed m))
    | .exhausted _ _ e => Empty.elim e

private theorem specStep_terminates_shape
    {m : Spec.Module} {policy : Spec.ExclusivityPolicy .bits32}
    {oracle : Spec.ExternalOracle .bits32} {s : Spec.State .bits32}
    {tr : Array (Spec.Event .bits32)} {w : Nat} {sObs : Spec.ObservableValue .bits32}
    (hStep : Spec.step m policy oracle s = .inl (.terminates tr w sObs)) :
    ∃ v mode, s.control = .ret v mode ∧ s.frames = [] := by
  unfold Spec.step at hStep
  cases hAdv : Spec.advance m policy oracle s with
  | error e => cases e <;> simp [hAdv] at hStep
  | ok res =>
      rw [hAdv] at hStep; subst hStep
      rcases s with ⟨ctrl, frames, rt⟩
      cases ctrl with
      | ret v mode =>
          cases frames with
          | nil => exact ⟨v, mode, rfl, rfl⟩
          | cons f _ =>
              unfold Spec.advance at hAdv
              cases f <;> simp only [Bind.bind, Except.bind, pure, Except.pure] at hAdv
              all_goals (try split at hAdv) <;> cases hAdv
      | _ =>
          unfold Spec.advance at hAdv
          simp only [Bind.bind, Except.bind, pure, Except.pure] at hAdv
          split at hAdv <;> cases hAdv

private theorem specAtTime_stopped
    {m : Spec.Module} {policy : Spec.ExclusivityPolicy .bits32}
    {oracle : Spec.ExternalOracle .bits32} {st : Spec.State .bits32}
    {n k : Nat} {b : Spec.Outcome .bits32}
    (h : Spec.atTime m policy oracle st n = .inl b) (hle : n ≤ k) :
    Spec.atTime m policy oracle st k = .inl b := by
  induction hle with | refl => exact h | step _ ih => rw [Spec.atTime, ih]

private theorem specAtTime_terminates_exists_step
    {m : Spec.Module} {policy : Spec.ExclusivityPolicy .bits32}
    {oracle : Spec.ExternalOracle .bits32} {st : Spec.State .bits32}
    {k : Nat} {tr : Array (Spec.Event .bits32)} {w : Nat} {sObs : Spec.ObservableValue .bits32}
    (hAt : Spec.atTime m policy oracle st k = .inl (.terminates tr w sObs)) :
    ∃ n s, Spec.atTime m policy oracle st n = .inr s ∧
      Spec.step m policy oracle s = .inl (.terminates tr w sObs) := by
  induction k with
  | zero => simp [Spec.atTime] at hAt
  | succ k ih =>
      unfold Spec.atTime at hAt
      cases hPrev : Spec.atTime m policy oracle st k with
      | inl _ => rw [hPrev] at hAt; cases hAt; exact ih hPrev
      | inr s => rw [hPrev] at hAt; exact ⟨k, s, hPrev, hAt⟩

/-- The source semantics is total and deterministic. -/
theorem sourceBehaves_unique (m : Spec.Module)
    (policy : Spec.ExclusivityPolicy .bits32) (oracle : Spec.ExternalOracle .bits32)
    (entry : Name) (input : SourceInput) (hEmpty : input.rt.trace = #[]) :
    ∃ b, SourceBehaves m policy oracle entry input b ∧
      ∀ c, SourceBehaves m policy oracle entry input c → b = c := by
  obtain ⟨raw, hRun⟩ := Spec.runs_total m policy oracle (Spec.start m entry input.args input.rt)
  cases raw with
  | terminates tr w sObs =>
    have ⟨k,hAt⟩ : ∃ k, Spec.atTime m policy oracle (Spec.start m entry input.args input.rt) k =
        .inl (.terminates tr w sObs) := by cases hRun with | finite h => exact ⟨_,h⟩
    obtain ⟨n, s, hAtN, hStepS⟩ := specAtTime_terminates_exists_step hAt
    obtain ⟨v, mode, hCtrl, hFrames⟩ := specStep_terminates_shape hStepS
    rcases s with ⟨ctrl, frames, final⟩
    dsimp only at hCtrl hFrames; subst hCtrl; subst hFrames
    refine ⟨_, ⟨hEmpty, _, hRun, n, v, mode, final, hAtN, hStepS, rfl⟩, ?_⟩
    rintro c ⟨_, raw', hRun', hRest⟩
    cases hRun.unique hRun'
    obtain ⟨n', v', mode', final', hAtN', hStepS', rfl⟩ := hRest
    have stop {i j s t} (hi : Spec.atTime m policy oracle (Spec.start m entry input.args input.rt) i = .inr s)
        (hs : Spec.step m policy oracle s = .inl (.terminates tr w sObs))
        (hj : Spec.atTime m policy oracle (Spec.start m entry input.args input.rt) j = .inr t) : j ≤ i := by
      apply Nat.le_of_not_lt; intro lt
      have : Spec.atTime m policy oracle (Spec.start m entry input.args input.rt) (i+1) =
          .inl (.terminates tr w sObs) := by simp only [Spec.atTime,hi,hs]
      rw [specAtTime_stopped this lt] at hj; cases hj
    cases Nat.le_antisymm (stop hAtN' hStepS' hAtN) (stop hAtN hStepS hAtN')
    rw [hAtN] at hAtN'; cases hAtN'; rfl
  | exhausted _ _ e => exact Empty.elim e
  | _ => exact ⟨_, ⟨hEmpty, _, hRun, rfl⟩, fun _ ⟨_, _, hR', hC⟩ => by cases hRun.unique hR'; exact hC.symm⟩

/-- A cached value is genuine if evaluating its constant produced it. The
earlier evaluation itself started from genuine caches. -/
inductive Genuine (m : Spec.Module) (src : Spec.ExternalOracle .bits32) :
    Spec.Heap .bits32 → Name → Spec.Value .bits32 → Prop
  | run {h n v rt roots tr w} {r : SourceResult} :
      rt.globals.lookup n = none → Spec.HeapWF m rt roots →
      (∀ g ∈ rt.globals, Genuine m src rt.heap g.1 g.2) →
      SourceBehaves m (Spec.stickyRcPolicy .bits32) src n ⟨#[],[],rt⟩ (.terminates tr w r) →
      Same r.final.heap h r.returned v → Genuine m src h n v

def GenuineCaches (m : Spec.Module) (src : Spec.ExternalOracle .bits32) (rt : Spec.Runtime .bits32) : Prop :=
  ∀ g ∈ rt.globals, Genuine m src rt.heap g.1 g.2

/-- Legal calls. `heapWF` follows, see `LegalInput.heapWF`. -/
structure LegalInput (m : Spec.Module) (entry : Name) (slots : List Name) (src : Spec.ExternalOracle .bits32)
    (HeapRel : HeapRelation) {EntryAbi : Type} (AbiMatches : EntryAbi → Spec.Module → Name → Prop)
    (abi : EntryAbi) (input : SourceInput) : Prop where
  abi : AbiMatches abi m entry
  trace : input.rt.trace = #[]
  args : Spec.EntryArgs m entry input.args input.base
  owned : Spec.Owned m (Spec.start m entry input.args input.rt) [] Spec.noSlots input.base
  caches : GenuineCaches m src input.rt
  /-- A constant without a cache slot is evaluated at every call. The export of
  a constant with a slot reads the slot (`CachedExport.route`). -/
  entrySlot : input.rt.globals.lookup entry = none ∨ entry ∈ slots
  representable : ∃ mem addrMap, HeapRel input.rt.heap mem addrMap

/-- The target ends in a representation of some runtime `rt`. It need not be
the final source heap itself: the contents are the same, the counts are exact
for the host's shares and the result, and the caches are genuine. -/
def ResultRel (m : Spec.Module) (src : Spec.ExternalOracle .bits32) (HeapRel : HeapRelation)
    (t : TargetResult) (s : SourceResult) : Prop :=
  ∃ rt v base addrMap,
    StateRel HeapRel addrMap rt t.final base t.hostAddrs ∧ SpecValueRel addrMap t.returned v ∧
    rt.world = s.final.world ∧ rt.trace = #[] ∧
    Spec.Owned m ⟨.ret v s.mode,[],rt⟩ [] Spec.noSlots base ∧ GenuineCaches m src rt ∧
    Same s.final.heap rt.heap s.returned v ∧
    ListRel (fun l k => Same s.final.heap rt.heap (.object (.heap l)) (.object (.heap k))) s.base base

variable {m : Spec.Module} {entry : Name} {H : HeapRelation} {Abi : Type}
  {M : Abi → Spec.Module → Name → Prop} {abi : Abi} {slots : List Name} {src : Spec.ExternalOracle .bits32}

theorem LegalInput.heapWF {input} (ok : LegalInput m entry slots src H M abi input) :
    Spec.HeapWF m input.rt (Spec.Roots.arguments { owned := input.base } m entry input.args) :=
  ⟨_,ok.owned.heap⟩

/-- A name with a cached value on the source side has a filled slot. -/
private theorem slotted_name {addrMap : AddrMap} {gs : List (Name × Spec.Value .bits32)}
    {cs : List (Name × ConcreteValue)} (rel : CachesRel addrMap gs cs)
    (slotted : ∀ c ∈ cs, c.1 ∈ slots) {n : Name} (hit : ¬ gs.lookup n = none) : n ∈ slots := by
  have ⟨g,hg,e⟩ : ∃ g ∈ gs, g.1 = n := by
    apply Classical.byContradiction; intro no
    apply hit; rw [List.lookup_eq_none_iff]
    intro p hp; simpa using fun h : n = p.1 => no ⟨p,hp,h.symm⟩
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hg
  have hi' : i < cs.length := rel.1 ▸ hi
  exact e ▸ (rel.2 i hi hi').1 ▸ slotted _ (List.getElem_mem hi')

/-- The host may call again on the instance it got back. It owns its earlier
shares and an owned result, and chooses arguments that these roots cover. -/
theorem ResultRel.legalNext {t : TargetResult} {s : SourceResult} (rel : ResultRel m src H t s)
    (slotted : ∀ c ∈ t.final.caches, c.1 ∈ slots) :
    ∃ rt v base addrMap, StateRel H addrMap rt t.final base t.hostAddrs ∧
      SpecValueRel addrMap t.returned v ∧
      Spec.Ownership m rt (Spec.Roots.add { owned := base } v (s.mode == .borrowed)) Spec.noSlots ∧
      ∀ (next : Name) (abi : Abi) (args : Array (Spec.Value .bits32)) (held : List Spec.Location),
        M abi m next → Spec.EntryArgs m next args held →
        Spec.Ownership m rt (Spec.Roots.arguments { owned := held } m next args) Spec.noSlots →
        LegalInput m next slots src H M abi ⟨args,held,rt⟩ := by
  obtain ⟨rt,v,base,am,st,vr,_,tr,own,gen,_,_⟩ := rel
  refine ⟨rt,v,base,am,st,vr,own.heap,fun next abi args held a e o =>
    ⟨a,tr,e,⟨rfl,o⟩,gen,?_,_,_,st.heap⟩⟩
  exact Classical.or_iff_not_imp_left.2 (slotted_name st.caches slotted)

theorem add_mono {r : Spec.Roots} {v : Spec.Value .bits32} {b l} (h : l ∈ r.owned ++ r.borrowed) :
    l ∈ (r.add v b).owned ++ (r.add v b).borrowed := by
  unfold Spec.Roots.add; split <;> (try split) <;> simp_all <;> grind

private theorem fold_mono (ps : List (Spec.Param × Spec.Value .bits32)) : ∀ {r : Spec.Roots} {l},
    l ∈ r.owned ++ r.borrowed →
    let q := ps.foldl (fun acc (p,v) => acc.add v p.borrow) r
    l ∈ q.owned ++ q.borrowed := by
  induction ps with
  | nil => exact fun h => h
  | cons p ps ih => exact fun h => ih (add_mono h)

private theorem fold_mem : ∀ (ps : List Spec.Param) (vs : List (Spec.Value .bits32)) (r : Spec.Roots) (v l),
    ps.length = vs.length → v ∈ vs → Spec.pointsTo v l →
    let q := (ps.zip vs).foldl (fun acc (p,v) => acc.add v p.borrow) r
    l ∈ q.owned ++ q.borrowed
  | [], [], _, _, _, _, h, _ => by cases h
  | p::ps, w::vs, r, v, l, len, h, pt => by
    rcases List.mem_cons.1 h with rfl | h
    · exact fold_mono (ps.zip vs) (Spec.Roots.add_live pt)
    · exact fold_mem ps vs _ v l (by simpa using len) h pt

theorem LegalInput.live {input} (ok : LegalInput m entry slots src H M abi input) :
    (∀ v ∈ input.args.toList, ∀ l, Spec.pointsTo v l → Spec.LiveAt input.rt.heap l) ∧
    ∀ l ∈ input.base, Spec.LiveAt input.rt.heap l := by
  obtain ⟨d,found,ins⟩ := ok.args.params
  obtain ⟨_,own⟩ := ok.heapWF
  have eq : Spec.Roots.arguments { owned := input.base } m entry input.args =
      (d.params.toList.zip input.args.toList).foldl (fun acc (p,v) => acc.add v p.borrow) { owned := input.base } := by
    simp only [Spec.Roots.arguments,found]
    rw [← Array.foldl_toList,Array.toList_zip]
  rw [eq] at own
  exact ⟨fun v h l pt => own.rootsLive l (fold_mem _ _ _ v l ins.length h pt),
    fun l h => own.rootsLive l (fold_mono _ (by simpa using h))⟩

private theorem value_related {m : Spec.Module} {rt : Spec.Runtime .bits32} {r o} {addrMap : AddrMap}
    (mapped : ∀ {l}, Spec.LiveAt rt.heap l → ∃ addr, addrMap l = some addr ∧ addr.classify = .heap)
    (_ : Spec.Ownership m rt r o) (v : Spec.Value .bits32)
    (live : ∀ l, Spec.pointsTo v l → Spec.LiveAt rt.heap l) : ∃ c, SpecValueRel addrMap c v := by
  cases v with
  | erased => exact ⟨_,.erased⟩
  | object q => cases q with
    | tagged p b => exact ⟨_,.tagged p b⟩
    | heap l =>
      obtain ⟨addr,e,c⟩ := mapped (live l rfl)
      exact ⟨_,.heap l addr e c⟩
  | scalar s => cases s <;> exact ⟨_,by constructor⟩

private theorem choose_list {α β : Type} {R : α → β → Prop} : (xs : List α) → (∀ x ∈ xs, ∃ y, R x y) →
    ∃ ys, ListRel R xs ys
  | [], _ => ⟨[],rfl,by simp⟩
  | x :: xs, all => by
    obtain ⟨y,hy⟩ := all x List.mem_cons_self
    obtain ⟨ys,len,hs⟩ := choose_list xs fun z hz => all z (List.mem_cons_of_mem _ hz)
    refine ⟨y::ys,by simp [len],fun i a b => ?_⟩
    cases i with
    | zero => exact hy
    | succ i => exact hs i _ _

theorem relatedStart_exists {backend : TargetBackend .bits32}
    (mapped : ∀ {h mem addrMap l}, H h mem addrMap → Spec.LiveAt h l →
      ∃ addr, addrMap l = some addr ∧ addr.classify = .heap) {entries}
    (art : CompiledArtifact backend m.program entries entry) (input : SourceInput)
    (ok : LegalInput m entry slots src H M abi input) : ∃ init, RelatedStart H art input init := by
  obtain ⟨mem,addrMap,h⟩ := ok.representable
  have own := ok.owned.heap
  have args : ∀ v ∈ input.args.toList, ∃ c, SpecValueRel addrMap c v := fun v mem =>
    value_related (mapped h) own v fun l pt => ok.live.1 v mem l pt
  obtain ⟨xs,len,hx⟩ := choose_list (R := fun v c => SpecValueRel addrMap c v) _ args
  obtain ⟨cs,hc⟩ := choose_list (R := fun (g : Name × Spec.Value .bits32) (c : Name × ConcreteValue) =>
      c.1 = g.1 ∧ SpecValueRel addrMap c.2 g.2) input.rt.globals fun g hg => by
    obtain ⟨c,hc⟩ := value_related (mapped h) own g.2 fun l pt => by
      obtain ⟨d,e,lc,_⟩ := own.global g hg l pt; exact ⟨d,e,lc⟩
    exact ⟨(g.1,c),rfl,hc⟩
  obtain ⟨bs,hb⟩ := choose_list (R := fun l addr => addrMap l = some addr ∧ addr.classify = .heap)
    input.base fun l hl => mapped h (ok.live.2 l hl)
  exact ⟨⟨xs.toArray,bs,⟨mem,cs⟩,input.rt.world⟩,rfl,addrMap,⟨h,hc,hb⟩,
    by simpa using len.symm,fun i a b => hx i (by simpa using b) (by simpa using a)⟩
/-! ## 2. Host functions and private primitives -/

/-- Bytes of an object in Wasm32, an upper bound. Arrays, byte arrays and strings
grow by doubling, so each element is charged twice. The constant for strings
also covers the 20 bytes that `USize.repr` reserves. `reservedBytes` covers a
capacity that the program asks for. -/
def objectBytes : Spec.HeapObject .bits32 → Nat
  | .ctor c => headerBytes + 4 * (c.objectFields.size + c.usizeFields.size) + c.scalarBytes.size + 8
  | .closure _ _ xs => align8 (headerBytes + captureSlotBytes * xs.size)
  | .array xs => headerBytes + 8 * xs.size + 16
  | .boxed _ | .opaque _ => headerBytes + 16
  | .string s => headerBytes + 2 * s.utf8ByteSize + 24
  | .natural n => headerBytes + Nat.log2 n / 8 + 16
  | .integer i => headerBytes + Nat.log2 i.natAbs / 8 + 16
  | .byteArray b => headerBytes + 2 * b.size + 16

/-- A descriptor with one slot per capture incurs exactly the block charged
by the closure allocator, including alignment. -/
theorem objectBytes_closure (f : Name) (arity : Nat) (xs : Array (Spec.Value .bits32))
    (kinds : Array Fir.Wasm.AbiKind) (size : kinds.size = xs.size) :
    objectBytes (.closure f arity xs) = (ClosureLayout.ofCaptures kinds).allocationBytes := by
  simp only [objectBytes, ClosureLayout.ofCaptures, size]

/-- Total allocation. Locations are never reused, so freed cells count too. -/
def heapBytes (h : Spec.Heap .bits32) : Nat := h.foldl (fun n c => n + objectBytes c.object) 0

/-- Bytes per slot of the primitives whose last argument asks for a capacity. A
byte counts twice, as in `objectBytes`: a capacity of `2^31` bytes, which the
target does not provide, then costs the whole address space. -/
def slotBytes : Name → Nat
  | ``Array.mkEmpty | ``Array.emptyWithCapacity => 4
  | ``ByteArray.emptyWithCapacity => 2
  | _ => 0

def askedCount : Spec.ObservableValue .bits32 → Nat
  | .tagged n | .natural n => n
  | _ => 0

/-- Memory that a call reserves beyond its result. The source heap does not
record it, since the result is an empty array for every capacity. -/
def reservedBytes (f : Name) (args : Array (Spec.ObservableValue .bits32)) : Nat :=
  slotBytes f * (args.back?.elim 0 askedCount)

/-- What a request reserves, for its arguments in `h`. -/
def requestBytes (h : Spec.Heap .bits32) (req : Spec.Request .bits32) : Nat :=
  match req.args.mapM (Spec.observe h) with
  | .ok xs => reservedBytes req.name xs
  | .error _ => 0

/-- What a run has reserved. The source trace records every call. -/
def traceBytes (t : Array (Spec.Event .bits32)) : Nat := t.foldl (fun n e => n + reservedBytes e.name e.args) 0

inductive TargetReply where
  | ok (result : ConcreteValue) (mem : MemoryState) (world : Nat)
      (event? : Option Observed)
  | refuse (reason : String)
  | panic (message : String)
  | exhausted (witness : ExhaustionWitness)

abbrev TargetOracle := Name → Array ConcreteValue → MemoryState → Nat → TargetReply

/-- Every object that the arguments of a request can reach is live. Calls of an
accepted program satisfy this. Other objects may still point to released ones:
a program can call out before it writes a new value into a used-up field. -/
def LiveArgs (h : Spec.Heap .bits32) (args : Array (Spec.Value .bits32)) : Prop :=
  ∀ l, Spec.Reachable h args l → Spec.LiveAt h l

/-- The two hosts agree on every request with live arguments of the right Lean
types. The machine never asks a host about another request. A successful call may instead run out
of resources on the target. `Frugal` hosts never do. `panicCore` is not a
request: `Runs` itself reports the message and continues. -/
def OracleRel (m : Spec.Module) (HeapRel : HeapRelation)
    (src : Spec.ExternalOracle .bits32) (tgt : TargetOracle) : Prop :=
  ∀ (req : Spec.Request .bits32) (h : Spec.Heap .bits32)
    (mem : MemoryState) (addrMap : AddrMap) (tArgs : Array ConcreteValue) (world : Nat),
    req.wellFormed m → req.typed h = true → LiveArgs h req.args → HeapRel h mem addrMap →
    TraceRel (SpecValueRel addrMap) tArgs req.args →
    match src req h world with
    | .refuse reason => tgt req.name tArgs mem world = .refuse reason
    | .panic msg => tgt req.name tArgs mem world = .panic msg
    | .ok resVal h' w' report? =>
        (∃ witness, tgt req.name tArgs mem world = .exhausted witness) ∨
        (∃ tRes mem' addrMap' event?,
          tgt req.name tArgs mem world = .ok tRes mem' w' event? ∧
          h.size ≤ h'.size ∧ addrMap.Extends addrMap' ∧ HeapRel h' mem' addrMap' ∧
          SpecValueRel addrMap' tRes resVal ∧
          if req.publicIO || report?.isSome then
            ∀ xs r, req.args.mapM (Spec.observe h) = .ok xs → Spec.observe h' resVal = .ok r →
              event? = some (observed m ⟨req.name,xs,r,w',report?⟩)
          else event? = none)

/-- This host runs out of memory only when the memory above the cursor cannot
hold the growth of the source heap and the capacity that the call asks for, and
allocates no more memory than that. Without the second condition a healthy host
could fill the address space. -/
def Frugal (m : Spec.Module) (HeapRel : HeapRelation) (src : Spec.ExternalOracle .bits32)
    (tgt : TargetOracle) : Prop :=
  ∀ (req : Spec.Request .bits32) h mem addrMap tArgs w, req.wellFormed m →
    req.typed h = true → LiveArgs h req.args → HeapRel h mem addrMap →
    TraceRel (SpecValueRel addrMap) tArgs req.args →
    (∀ v h' w' r, src req h w = .ok v h' w' r →
      mem.heapCursor + heapBytes h' + requestBytes h req ≤ wordModulus + heapBytes h →
      ∀ e, tgt req.name tArgs mem w ≠ .exhausted e) ∧
    ∀ v h' w' r x mem' z e, src req h w = .ok v h' w' r → tgt req.name tArgs mem w = .ok x mem' z e →
      mem'.heapCursor + heapBytes h ≤ mem.heapCursor + heapBytes h' + requestBytes h req

/-- The meaning of the private primitives: Lean's definitions, as functions of
the contents of the arguments. This is one fixed table for all programs. `pure`
compares two calls of the machine (`CallState`) and says nothing about other memories. -/
structure Primitives where
  meaning : Spec.ExternalOracle .bits32
  admissible : ∀ m, Spec.ExternalOracle.Admissible m meaning
  pure : ∀ (m : Spec.Module) (req : Spec.Request .bits32) ys {rt rt' : Spec.Runtime .bits32}
      {caller caller' : Spec.Roots} {o o' : Spec.OpenSlots},
    req.wellFormed m → { req with args := ys }.wellFormed m →
    Spec.CallState m rt caller req o → Spec.CallState m rt' caller' { req with args := ys } o' →
    TraceRel (Same rt.heap rt'.heap) req.args ys →
    match meaning req rt.heap rt.world, meaning { req with args := ys } rt'.heap rt'.world with
    | .ok v h' w' r, .ok u k' z' s => Same h' k' v u ∧ r = s ∧ w' = rt.world ∧ z' = rt'.world
    | .refuse a, .refuse b | .panic a, .panic b => a = b
    | _, _ => False

/-- The public host stays arbitrary. -/
def Interprets (m : Spec.Module) (prims : Primitives) (src : Spec.ExternalOracle .bits32) : Prop :=
  ∀ req h w, req.wellFormed m → req.publicIO = false → src req h w = prims.meaning req h w

structure Hosts (m : Spec.Module) (prims : Primitives) (HeapRel : HeapRelation)
    (src : Spec.ExternalOracle .bits32) (tgt : TargetOracle) : Prop where
  admissible : Spec.ExternalOracle.Admissible m src
  interprets : Interprets m prims src
  related : OracleRel m HeapRel src tgt

/-! ## 3. Target models and their laws -/

/-- Every target must have room for runs this small. -/
def floorBytes : Nat := 2 ^ 20
def floorDepth : Nat := 1000
def floorReportBytes : Nat := 2 ^ 16

/-- Payload of the panic report range: a 4-byte count and the message. -/
def reportBytes (m : Spec.Module) (t : Array (Spec.Event .bits32)) : Nat :=
  (Spec.publicTrace m t).foldl (fun n e => match observed m e with
    | .report s => n + 4 + s.utf8ByteSize
    | .io _ => n) 0

/-- A run that never goes wrong and stays small. A source run stops where it goes wrong, so its heap says
nothing about the memory that the compiled code uses after that point. -/
def SmallRun (m : Spec.Module) (src : Spec.ExternalOracle .bits32) (entry : Name) (input : SourceInput) : Prop :=
  (∀ n t, Spec.atTime m (Spec.stickyRcPolicy .bits32) src (Spec.start m entry input.args input.rt) n ≠ .inl (.goesWrong t)) ∧
  ∀ n s, Spec.atTime m (Spec.stickyRcPolicy .bits32) src (Spec.start m entry input.args input.rt) n = .inr s →
    heapBytes s.rt.heap + traceBytes s.rt.trace ≤ floorBytes ∧ s.frames.length ≤ floorDepth ∧
    reportBytes m s.rt.trace ≤ floorReportBytes

theorem SmallRun.heap {m : Spec.Module} {src : Spec.ExternalOracle .bits32} {entry : Name} {input : SourceInput}
    (small : SmallRun m src entry input) {n s} (at_ : Spec.atTime m (Spec.stickyRcPolicy .bits32) src
      (Spec.start m entry input.args input.rt) n = .inr s) : heapBytes s.rt.heap ≤ floorBytes :=
  Nat.le_trans (Nat.le_add_right ..) (small.2 n s at_).1

/-- Values that a closure slot of the given kind can hold. -/
def captureFits : Fir.Wasm.AbiKind → Spec.Value .bits32 → Bool
  | .object, .object (.heap _) | .tagged, .object (.tagged ..) | .tobject, .object _ | .erased, .erased => true
  | _, _ => false

/-- Objects that a module can hold. A closure refers to the module's tables of
functions and capture layouts, given here as pairs. The host can therefore not
pass a closure of a shape that the module never packs. Opaque host objects
have no layout yet. -/
def Known (closures : List (Name × Array Fir.Wasm.AbiKind)) : Spec.HeapObject .bits32 → Prop
  | .closure f arity xs => arity < UInt32.size ∧ ∃ kinds, (f,kinds) ∈ closures ∧ kinds.size = xs.size ∧
      ∀ (i : Nat) k v, kinds[i]? = some k → xs[i]? = some v → captureFits k v = true
  | .opaque _ => False
  | _ => True

/-- The meaning of artifacts. `Runs` is the trusted semantics of the target:
Talos for Tier 1, decoded Wasm for Tier 3. The laws are obligations on it.

Panic reports: `Runs` turns each record appended to the report range into an
`Observed.report`. When a message does not fit, the run ends there with
`exhausted` and `ResourceKind.other "panic report"`, although the module goes
on. A host that finds the overflow flag set has no guarantee past that point. -/
structure TargetModel (backend : TargetBackend .bits32) where
  /-- It depends on the artifact: a closure stores a number from the function
  table of its module. -/
  HeapRel : backend.Artifact → HeapRelation
  AbiMatches : backend.EntryAbi → Spec.Module → Name → Prop
  Runs : TargetOracle → backend.Artifact → backend.Export → TargetInit → RawTargetBehavior → Prop
  ValidCut : TargetOracle → backend.Artifact → backend.Export → TargetInit →
    Array Observed → Nat → ExhaustionWitness → Prop
  /-- Sees both hosts of the contract. The source host decides which runs are small, so evidence about another
  source host does not count. The exhaustion of the target host also ends a run. The tables of the artifact decide
  which hosts are related. -/
  FitsHeadroom : backend.Artifact → Spec.ExternalOracle .bits32 → TargetOracle → Spec.Module → Name → SourceInput → TargetInit → Prop
  /-- Function imports that the artifact expects from its host. -/
  imports : backend.Artifact → List Name
  /-- Constants with a cache slot in the artifact. -/
  slots : backend.Artifact → List Name
  /-- Live source cells have heap addresses. -/
  mapped : ∀ {art h mem addrMap l}, HeapRel art h mem addrMap → Spec.LiveAt h l →
    ∃ addr, addrMap l = some addr ∧ addr.classify = .heap
  /-- Closure shapes that the artifact packs: function and capture kinds. -/
  closures : backend.Artifact → List (Name × Array Fir.Wasm.AbiKind)
  /-- Every small well-formed heap is representable, for all kinds of objects
  that the artifact knows. As in `LegalInput`, no field is moved out: such a
  field may name a location that does not exist. -/
  represents : ∀ {art m rt roots}, Spec.Ownership m rt roots Spec.noSlots → heapBytes rt.heap ≤ floorBytes →
    (∀ (l : Spec.Location) c, rt.heap[l]? = some c → c.live = true → Known (closures art) c.object) →
    ∃ mem addrMap, HeapRel art rt.heap mem addrMap
  /-- A compiled export has the ABI of its declaration. -/
  abi : ∀ {m : Spec.Module} {entries entry} (art : CompiledArtifact backend m.program entries entry),
    Spec.checkModule .bits32 m → AbiMatches art.abi m entry
  total : ∀ tgt art exp init, ∃ b, Runs tgt art exp init b
  deterministic : ∀ {tgt art exp init b c}, Runs tgt art exp init b → Runs tgt art exp init c → b = c
  /-- A run fills only slots that exist. -/
  slotted : ∀ {tgt art exp init t w r}, (∀ c ∈ init.state.caches, c.1 ∈ slots art) →
    Runs tgt art exp init (.terminates t w r) → ∀ c ∈ r.final.caches, c.1 ∈ slots art
  /-- The memory states in which the laws of the host are asked (`OracleRel` and `Frugal`). Starts and
  results use `HeapRel`. A target may keep bookkeeping in its memory, and then `HeapRel` has conditions on
  the end of the memory or on free lists that a good reply does not meet. With `HeapRel` here, no host
  would satisfy the laws. In general neither relation implies the other. -/
  HostRel : backend.Artifact → HeapRelation
  /-- Small runs fit whenever the host itself does not run out. -/
  roomy : ∀ {m : Spec.Module} {entries entry} (art : CompiledArtifact backend m.program entries entry)
    {prims src tgt input}, Hosts m prims (HostRel art.artifact) src tgt → Frugal m (HostRel art.artifact) src tgt →
    LegalInput m entry (slots art.artifact) src (HeapRel art.artifact) AbiMatches art.abi input → SmallRun m src entry input →
    ∃ init, RelatedStart (HeapRel art.artifact) art input init ∧ FitsHeadroom art.artifact src tgt m entry input init

namespace TargetModel
variable {backend : TargetBackend .bits32}

def Behaves (T : TargetModel backend) (tgt : TargetOracle) (art : backend.Artifact) (exp : backend.Export)
    (init : TargetInit) (b : TargetBehavior) : Prop :=
  ∃ raw, T.Runs tgt art exp init raw ∧ b = keepHost init raw

/-- Every legal input has a target start. It follows from the laws. -/
theorem startExists (T : TargetModel backend) {m : Spec.Module} {entries entry}
    (art : CompiledArtifact backend m.program entries entry) (input : SourceInput)
    (ok : LegalInput m entry (T.slots art.artifact) src (T.HeapRel art.artifact) T.AbiMatches art.abi input) :
    ∃ init, RelatedStart (T.HeapRel art.artifact) art input init := relatedStart_exists T.mapped art input ok
end TargetModel

/-! ## 4. The statement -/

variable {backend : TargetBackend .bits32}

/-- Correctness of one compiled entry. -/
def MeetsContract {m : Spec.Module} {entries : Array Name} {entry : Name} (T : TargetModel backend)
    (art : CompiledArtifact backend m.program entries entry)
    (src : Spec.ExternalOracle .bits32) (tgt : TargetOracle) : Prop :=
  let legal := fun abi input => LegalInput m entry (T.slots art.artifact) src (T.HeapRel art.artifact) T.AbiMatches abi input
  let cut := T.ValidCut tgt art.artifact art.exportSymbol
  ArtifactRefines art Eq (ResultRel m src (T.HeapRel art.artifact)) cut legal (RelatedStart (T.HeapRel art.artifact))
    (SourceBehaves m (Spec.stickyRcPolicy .bits32) src entry) (T.Behaves tgt) ∧
  NoExhaustionWithinHeadroom art legal (RelatedStart (T.HeapRel art.artifact)) (T.FitsHeadroom art.artifact src tgt m entry) (T.Behaves tgt) ∧
  ValidCutIsReal art cut legal (RelatedStart (T.HeapRel art.artifact)) (T.Behaves tgt)

/-- The domain: the programs that the wide ownership check certifies, also those that create and apply closures.
The checker also excludes initializers.

`Unrefined.unrefined` is an interim limit of this domain. The lowering gives some object parameters the erased lane.
An application then drops the reference without releasing it, and the binary leaks the object. The compiler still
accepts such programs. This defect of the lowering is open, see
`bugs/FIR-BUG-wasm-none-refined-erased-parameter-reference.md`. The condition can go once it is repaired. -/
def Accepted (m : Spec.Module) (entry : Name) : Prop :=
  Spec.checkTier1Wide .bits32 m entry = .ok () ∧ Unrefined.unrefined m entry = true

/-- `Accepted` as one check. -/
def accepts (m : Spec.Module) (entry : Name) : Bool :=
  (Spec.checkTier1Wide .bits32 m entry).isOk && Unrefined.unrefined m entry

theorem accepted_of_accepts {m : Spec.Module} {entry : Name} (ok : accepts m entry = true) :
    Accepted m entry := by
  simp only [accepts,Bool.and_eq_true] at ok
  refine ⟨?_,ok.2⟩
  cases run : Spec.checkTier1Wide .bits32 m entry with
  | ok _ => rfl
  | error _ => rw [run] at ok; cases ok.1

/-- The check without closures is enough. -/
theorem Accepted.of_tier1 {m : Spec.Module} {entry : Name}
    (checked : Spec.checkTier1Ownership .bits32 m entry = .ok ()) (unrefined : Unrefined.unrefined m entry = true) :
    Accepted m entry :=
  ⟨Spec.checkTier1Wide_of_closures (Spec.checkTier1Closures_of_ownership checked), unrefined⟩

/-- An accepted entry has no refined parameter. -/
theorem Accepted.entry_unrefined {m : Spec.Module} {entry : Name} (accepted : Accepted m entry)
    {d : Spec.Decl} (found : m.program.findDecl? entry = some d) :
    ∀ p ∈ d.params, Fir.Wasm.erasedOnlyParameter m.program d p = false :=
  Unrefined.unrefined_param accepted.2 Unrefined.entered_entry found

/-- The compiler does not see the metadata. A function marked as public I/O
must therefore really be imported, and not computed inside the module. -/
def PublicImported (m : Spec.Module) (imports : List Name) : Prop :=
  ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr → Spec.isPanicCore d.name attr = false →
    (m.metaOf d.name).publicIO = true → d.name ∈ imports

/-- Every artifact of every accepted program is correct, for all related hosts. -/
def Correct (T : TargetModel backend) (prims : Primitives) : Prop :=
  ∀ (m : Spec.Module) (entry : Name) (entries : Array Name), Accepted m entry → entry ∈ entries →
    ∀ art : CompiledArtifact backend m.program entries entry, PublicImported m (T.imports art.artifact) →
    ∀ src tgt, Hosts m prims (T.HostRel art.artifact) src tgt → MeetsContract T art src tgt

/-- The compiler succeeds on every accepted and supported program, or refuses
with an explicit `tooLarge` error when the target format limit is exceeded. -/
def Covers (backend : TargetBackend .bits32) : Prop :=
  ∀ (m : Spec.Module) (entry : Name) (entries : Array Name),
    Accepted m entry → backend.Supported m.program entries → entry ∈ entries →
    (∃ _ : CompiledArtifact backend m.program entries entry, True) ∨
      ∃ e, backend.compile m.program entries = .error e ∧ backend.tooLarge e

/-- Private primitives are compiled into the module. -/
def SelfContained (T : TargetModel backend) : Prop :=
  ∀ (m : Spec.Module) (entries : Array Name) (entry : Name)
    (art : CompiledArtifact backend m.program entries entry),
    ∀ f ∈ T.imports art.artifact, (m.metaOf f).publicIO = true

/-! ## 5. The two pipelines -/

def lowerWithTailCalls (program : ImpureProgram) : Except String Fir.Wasm.Module := do
  let lowered ← Fir.Wasm.lower program |>.mapError reprStr
  return (← Fir.Wasm.Emit.TailCall.eliminateDirectSelfCalls lowered true).module

/-- The linker rejects a repeated export, and only code can be exported. -/
def SupportedEntries (program : ImpureProgram) (entries : Array Name) : Prop :=
  Fir.Wasm.WasmSupported program ∧ entries.toList.Nodup ∧
    ∀ e ∈ entries, ∃ d ∈ program.decls, d.name = e ∧ ∃ code, d.value = .code code

/-- Refusal returned when the position of a closure target or of a capture descriptor
does not fit the 32-bit field of a closure header. -/
def hostedTooLargeError : String :=
  "closure table position exceeds 32 bits"

/-- Tier 1. `integration/talos` supplies `adapt` (`FirTalos.adapt`), the
export lookup and the Talos model. `adapt` refuses a module with
`hostedTooLargeError` if it cannot store the positions of its closures. -/
def hostedBackend {Artifact Export Abi : Type} (adapt : Fir.Wasm.Module → Except String Artifact)
    (lookupExport : Artifact → Name → Option (Export × Abi)) : TargetBackend .bits32 where
  Artifact := Artifact
  Export := Export
  EntryAbi := Abi
  CompileError := String
  compile := fun program entries => do
    let module ← lowerWithTailCalls program
    let adapted ← adapt (← Fir.Wasm.Emit.CachedExport.route module entries)
    if entries.all (fun name => (lookupExport adapted name).isSome) then return adapted
    else throw "missing requested export in adapted Wasm32 module"
  lookupExport := lookupExport
  Supported := SupportedEntries
  tooLarge := fun e => e = hostedTooLargeError

/-- Explicit size limit (256 MiB) for closed `.wasm` binaries. -/
def maxBinaryBytes : Nat := binaryByteLimit

/-- Preserve the actual encoded length, even when it exceeds a machine word. -/
def binaryTooLargeError (n : Nat) : BinaryCompileError := .tooLarge .binaryBytes n

/-- Only native size errors can cross the binary boundary as refusals. -/
def binaryReportError : Fir.Wasm.Emit.ResidentPanicReport.Error → BinaryCompileError
  | .linker (.tooLarge k n _) => .tooLarge k n
  | e => .other (reprStr e)

/-- A compiled `.wasm` binary paired with the linked symbolic module that
encoded to it. Decoding and execution inspect only `bytes`. -/
structure BinaryArtifact where
  bytes : ByteArray
  linked : Fir.Wasm.Module
  /-- The lowered module before renaming and linking. It has the source names of the
  cache slots and closure targets, and the operations that build closures. -/
  source : Fir.Wasm.Module
  encodes : Fir.Wasm.Emit.encode linked = .ok bytes

/-- Protect source symbols before installing resident helpers. The linker
routes exported constants through their cache slots. The decoder gets the
same physical export name that this pipeline requests from the linker.
Binaries exceeding `maxBinaryBytes` (256 MiB) are refused with
`binaryTooLargeError`. -/
def compileBinaryArtifact (program : ImpureProgram) (entries : Array Name) :
    Except BinaryCompileError BinaryArtifact := do
  let source ← (lowerWithTailCalls program).mapError .other
  let module := Fir.Wasm.Emit.BinaryNames.prepare source
  let exports := entries.map Fir.Wasm.Symbol.binaryName
  let (linked,_) ← Fir.Wasm.Emit.ResidentPanicReport.link { capacity := floorReportBytes }
    (Fir.Wasm.Emit.ResidentLinker.closedApplicationAvailablePolicy module exports) module
    |>.mapError binaryReportError
  unless linked.memory.isSome do throw (.other "module without resident linear memory")
  unless linked.runtimeOperations.isEmpty do throw (.other "unlinked runtime operations")
  unless linked.imports.all (·.operation?.isNone) do throw (.other "private runtime imports")
  match hEnc : Fir.Wasm.Emit.encode linked with
  | .error e => throw (.other (reprStr e))
  | .ok bytes =>
    if bytes.size ≤ maxBinaryBytes then
      return ⟨bytes, linked, source, hEnc⟩
    else
      throw (binaryTooLargeError bytes.size)

def compileBinary (program : ImpureProgram) (entries : Array Name) : Except BinaryCompileError ByteArray :=
  (compileBinaryArtifact program entries).map (·.bytes)

theorem compileBinaryArtifact_size_le {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} (h : compileBinaryArtifact program entries = .ok art) :
    art.bytes.size ≤ maxBinaryBytes := by
  unfold compileBinaryArtifact at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h
  repeat' first
    | split at h
    | cases h
  assumption

/-- The artifact carries the lowering of its program. -/
theorem compileBinaryArtifact_source {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} (h : compileBinaryArtifact program entries = .ok art) :
    lowerWithTailCalls program = .ok art.source := by
  unfold compileBinaryArtifact at h
  cases lowered : lowerWithTailCalls program with
  | error e => simp [lowered, Except.mapError, Bind.bind, Except.bind] at h
  | ok m =>
    simp only [lowered, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at h
    repeat' first
      | split at h
      | cases h
    rfl

theorem compileBinary_eq_ok_iff {program : ImpureProgram} {entries : Array Name}
    {bytes : ByteArray} :
    compileBinary program entries = .ok bytes ↔
      ∃ art, compileBinaryArtifact program entries = .ok art ∧ art.bytes = bytes := by
  unfold compileBinary
  cases h : compileBinaryArtifact program entries with
  | error e => simp [Except.map]
  | ok art => simp [Except.map, eq_comm]

theorem compileBinary_size_le {program : ImpureProgram} {entries : Array Name}
    {bytes : ByteArray} (h : compileBinary program entries = .ok bytes) :
    bytes.size ≤ maxBinaryBytes := by
  obtain ⟨art, hArt, rfl⟩ := compileBinary_eq_ok_iff.mp h
  exact compileBinaryArtifact_size_le hArt

/-- Tier 3: `.wasm` bytes paired with their linked module. `lookupExport` is
the trusted decoder and inspects only `art.bytes`. Coverage asks only for
primitives that the linker implements, at the signatures it implements, and
allows `binaryTooLargeError` above `maxBinaryBytes`. -/
def binaryBackend {Export Abi : Type} (lookupExport : ByteArray → Name → Option (Export × Abi)) :
    TargetBackend .bits32 where
  Artifact := BinaryArtifact
  Export := Export
  EntryAbi := Abi
  CompileError := BinaryCompileError
  compile := fun program entries => do
    let art ← compileBinaryArtifact program entries
    if entries.all (fun name => (lookupExport art.bytes (Fir.Wasm.Symbol.binaryName name)).isSome) then
      return art
    else throw (.other "missing requested export in decoded .wasm binary")
  lookupExport := fun art name => lookupExport art.bytes (Fir.Wasm.Symbol.binaryName name)
  Supported := ValidatedBinary
  tooLarge := fun e => ∃ k n, e = .tooLarge k n

/-- The actual bytes produced before the final size check and export lookup. -/
def Encoded (p : ImpureProgram) (entries : Array Name) (bytes : ByteArray) : Prop :=
  ∃ lowered linked desc,
    lowerWithTailCalls p = .ok lowered ∧
    Fir.Wasm.Emit.ResidentPanicReport.link { capacity := floorReportBytes }
      (Fir.Wasm.Emit.ResidentLinker.closedApplicationAvailablePolicy
        (Fir.Wasm.Emit.BinaryNames.prepare lowered) (entries.map Fir.Wasm.Symbol.binaryName))
      (Fir.Wasm.Emit.BinaryNames.prepare lowered) = .ok (linked, desc) ∧
    linked.memory.isSome = true ∧ linked.runtimeOperations.isEmpty = true ∧
    linked.imports.all (·.operation?.isNone) = true ∧ Fir.Wasm.Emit.encode linked = .ok bytes

/-- Required alongside Covers at the decoded binary backend. -/
def BinaryHonesty {Export Abi : Type} (lookup : ByteArray → Name → Option (Export × Abi)) : Prop :=
  ∀ (m : Spec.Module) (entry : Name) (entries : Array Name),
    Accepted m entry → (binaryBackend lookup).Supported m.program entries → entry ∈ entries →
    let result := (binaryBackend lookup).compile m.program entries
    (∀ k ≠ TargetSizeLimit.binaryBytes, ∀ n,
      result = .error (.tooLarge k n) → Exceeds m.program k n) ∧
    (∀ n, result = .error (.tooLarge .binaryBytes n) ↔
      ∃ bytes, Encoded m.program entries bytes ∧ n = bytes.size ∧ maxBinaryBytes < n)

/-- Target execution for the binary backend depends only on the encoded `.wasm`
bytes and on the names of the cache slots. The bytes do not contain the names of the
constants, but a start state gives its filled caches by name, and a result names the caches
that it leaves. So two artifacts with the same bytes run alike when they also give the
same names to their slots. Nothing else of the companion `linked` and `source` modules
or of the encoding proof is used. -/
def BytesOnlyRuns {Export Abi : Type} {lookupExport : ByteArray → Name → Option (Export × Abi)}
    (T : TargetModel (binaryBackend lookupExport)) : Prop :=
  ∀ tgt (a b : BinaryArtifact) exp init beh, a.bytes = b.bytes → T.slots a = T.slots b →
    (T.Runs tgt a exp init beh ↔ T.Runs tgt b exp init beh)

/-- Tier 1 coverage allows one refusal: the answer `hostedTooLargeError` for closure tables
whose positions do not fit 32 bits. -/
theorem hostedBackend_covers_iff {Artifact Export Abi : Type}
    (adapt : Fir.Wasm.Module → Except String Artifact)
    (lookupExport : Artifact → Name → Option (Export × Abi)) :
    Covers (hostedBackend adapt lookupExport) ↔
      ∀ (m : Spec.Module) (entry : Name) (entries : Array Name),
        Accepted m entry → (hostedBackend adapt lookupExport).Supported m.program entries →
        entry ∈ entries →
        Nonempty (CompiledArtifact (hostedBackend adapt lookupExport) m.program entries entry) ∨
          (hostedBackend adapt lookupExport).compile m.program entries = .error hostedTooLargeError := by
  constructor
  · intro h m entry entries acc sup mem
    rcases h m entry entries acc sup mem with ⟨art, _⟩ | ⟨_, failed, rfl⟩
    · exact .inl ⟨art⟩
    · exact .inr failed
  · intro h m entry entries acc sup mem
    rcases h m entry entries acc sup mem with compiled | failed
    · obtain ⟨art⟩ := compiled
      exact .inl ⟨art, trivial⟩
    · exact .inr ⟨_, failed, rfl⟩

/-- Tier 1 goal. Prove it for the Talos model and the primitive table. -/
def Tier1Goal {Artifact Export Abi : Type} {adapt : Fir.Wasm.Module → Except String Artifact}
    {lookupExport : Artifact → Name → Option (Export × Abi)}
    (T : TargetModel (hostedBackend adapt lookupExport)) (prims : Primitives) : Prop :=
  Correct T prims ∧ Covers (hostedBackend adapt lookupExport)

/-- Final goal. Prove it for the decoded-Wasm model and the primitive table. -/
def CompilerV2Goal {Export Abi : Type} {lookupExport : ByteArray → Name → Option (Export × Abi)}
    (T : TargetModel (binaryBackend lookupExport)) (prims : Primitives) : Prop :=
  Correct T prims ∧ Covers (binaryBackend lookupExport) ∧ SelfContained T ∧ BytesOnlyRuns T

/-! ## 6. Composition with Lean's own compiler -/

/-- Remove the panic reports from a behavior. `world` is the world after an
event. A run that ends in panic reports only is silent from there on. -/
inductive EraseReports {E R X : Type} (isReport : E → Bool) (world : E → Nat) (initial : Nat) :
    Behavior E R X → Behavior E R X → Prop
  | terminates (t w r) : EraseReports isReport world initial (.terminates t w r)
      (.terminates (t.filter (!isReport ·)) w r)
  | definedFail (t w e) : EraseReports isReport world initial (.definedFail t w e)
      (.definedFail (t.filter (!isReport ·)) w e)
  | silent (t w) : EraseReports isReport world initial (.silentDiverges t w)
      (.silentDiverges (t.filter (!isReport ·)) w)
  | wrong (t) : EraseReports isReport world initial (.goesWrong t) (.goesWrong (t.filter (!isReport ·)))
  | exhausted (t w e) : EraseReports isReport world initial (.exhausted t w e)
      (.exhausted (t.filter (!isReport ·)) w e)
  | reacts (s : Nat → E) (f : Nat → Nat) : (∀ n, f n < f (n+1)) →
      (∀ i, isReport (s i) = false ↔ ∃ n, f n = i) →
      EraseReports isReport world initial (.reacts s) (.reacts (s ∘ f))
  | quiet (s : Nat → E) (k : Nat) : (∀ i, k ≤ i → isReport (s i) = true) →
      EraseReports isReport world initial (.reacts s)
        (.silentDiverges ((Array.ofFn fun i : Fin k => s i).filter (!isReport ·))
          (match k with | 0 => initial | k+1 => world (s k)))

/-- Equal apart from panic reports. Lean deletes an unused panicking
computation, as in `let _ := (panic! "x" : Nat); n`, before FIR sees it, and
it treats such code as pure in general. An upstream theorem can therefore not
promise its reports. The I/O, its order and the outcome agree exactly. -/
def SameIO {E R X : Type} (isReport : E → Bool) (world : E → Nat) (initial : Nat)
    (a b : Behavior E R X) : Prop :=
  ∃ c, EraseReports isReport world initial a c ∧ EraseReports isReport world initial b c

/-- Lean's own semantics, with its panic reports left open. -/
structure LeanSemantics where
  Event : Type
  Result : Type
  Exhaust : Type
  Input : Type
  Behaves : Input → Behavior Event Result Exhaust → Prop
  isReport : Event → Bool
  world : Event → Nat
  initial : Input → Nat

def LeanSemantics.IOBehaves (L : LeanSemantics) (input : L.Input)
    (b : Behavior L.Event L.Result L.Exhaust) : Prop :=
  ∃ full, L.Behaves input full ∧ SameIO L.isReport L.world (L.initial input) full b

/-- The theorem expected from the Lean → Final Impure LCNF half, for one
program. `refines` already forces the data-shape duties (covered `cases`,
correct projections, exact sizes at `del`): an LCNF run that goes wrong cannot
refine a safe Lean run. -/
structure UpstreamRefines {EntryAbi : Type} (L : LeanSemantics) (m : Spec.Module) (entry : Name) (slots : List Name)
    (src : Spec.ExternalOracle .bits32) (HeapRel : HeapRelation)
    (AbiMatches : EntryAbi → Spec.Module → Name → Prop)
    (EventRel : Observed → L.Event → Prop) (LeanResultRel : SourceResult → L.Result → Prop)
    (Legal : EntryAbi → L.Input → Prop) (Related : L.Input → SourceInput → Prop) : Prop where
  accepted : Accepted m entry
  /-- A report corresponds to a report, and an I/O event to an I/O event. -/
  reports : ∀ o e, EventRel o e → (L.isReport e = true ↔ ∃ s, o = .report s)
  midExists : ∀ abi input, Legal abi input →
    ∃ mid, Related input mid ∧ LegalInput m entry slots src HeapRel AbiMatches abi mid
  refines : ∀ abi input mid, Legal abi input → LegalInput m entry slots src HeapRel AbiMatches abi mid →
    Related input mid → ∀ b, SourceBehaves m (Spec.stickyRcPolicy .bits32) src entry mid b →
      ∃ c, L.IOBehaves input c ∧ Behavior.Refines EventRel LeanResultRel (fun _ _ _ => False) b c

/-- Lean → target, with exact I/O. The promise about panic reports is the
FIR theorem itself, from Final Impure LCNF on. -/
theorem Correct.compose {T : TargetModel backend} {prims : Primitives} (fir : Correct T prims)
    {m : Spec.Module} {entry : Name} {entries : Array Name} (hEntry : entry ∈ entries)
    (art : CompiledArtifact backend m.program entries entry)
    (pub : PublicImported m (T.imports art.artifact))
    {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle} (hosts : Hosts m prims (T.HostRel art.artifact) src tgt)
    {L : LeanSemantics} {EventRel : Observed → L.Event → Prop}
    {LeanResultRel : SourceResult → L.Result → Prop}
    {Legal : backend.EntryAbi → L.Input → Prop} {Related : L.Input → SourceInput → Prop}
    (up : UpstreamRefines L m entry (T.slots art.artifact) src (T.HeapRel art.artifact) T.AbiMatches EventRel LeanResultRel Legal Related)
    {Fits : L.Input → TargetInit → Prop}
    (hFits : ∀ input mid init, Legal art.abi input →
      LegalInput m entry (T.slots art.artifact) src (T.HeapRel art.artifact) T.AbiMatches art.abi mid → Related input mid →
      RelatedStart (T.HeapRel art.artifact) art mid init → Fits input init → T.FitsHeadroom art.artifact src tgt m entry mid init) :
    let start := RelatedStartComp
      (fun abi mid => LegalInput m entry (T.slots art.artifact) src (T.HeapRel art.artifact) T.AbiMatches abi mid) Related (RelatedStart (T.HeapRel art.artifact))
    let cut := T.ValidCut tgt art.artifact art.exportSymbol
    ArtifactRefines art (RelComp Eq EventRel) (RelComp (ResultRel m src (T.HeapRel art.artifact)) LeanResultRel)
      cut Legal start L.IOBehaves (T.Behaves tgt) ∧
    NoExhaustionWithinHeadroom art Legal start Fits (T.Behaves tgt) ∧
    ValidCutIsReal art cut Legal start (T.Behaves tgt) := by
  obtain ⟨ref,room,real⟩ := fir m entry entries up.accepted hEntry art pub src tgt hosts
  exact ⟨ref.trans (ValidCut₂ := fun _ _ _ _ => False) (up.midExists art.abi) (up.refines art.abi),
    room.trans hFits,real.trans⟩

end Fir.Compiler.Contract
