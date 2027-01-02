module

public import FirTalos.Binary.ReachSelect
public import FirTalos.Binary.ExternalWordContract

/-!
# The external declarations that a run can call

`Unrefined.call_entered` says that a run calls only names of a list that depends on the program and not on the host. So
two hosts that agree on the external declarations of this list give the same runs: `behaves_agree`. The contract also
speaks of the cached constants of the caller, and an earlier run of each constant made them. `CanEnter` therefore has the
names of the entry and those of every constant. `contract_agree` moves the whole contract from one host to the other.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking.SourceFailure

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.Binary.ExternalSlots FirTalos.Binary.BinaryModel

/-- A run of `entry`, or an earlier run of a constant, can enter this declaration. -/
def CanEnter (m : Spec.Module) (entry n : Name) : Prop :=
  n ∈ Unrefined.entered m entry ∨
    ∃ c d, m.program.findDecl? c = some d ∧ d.params = #[] ∧ n ∈ Unrefined.entered m c

variable {m : Spec.Module} {π : Spec.ExclusivityPolicy .bits32} {a b : Spec.ExternalOracle .bits32}
  {scope : Name → Prop} {entry : Name} {input : SourceInput}

/-- `scope` has every external declaration of the list of `entry`. -/
def Listed (scope : Name → Prop) (m : Spec.Module) (entry : Name) : Prop :=
  ∀ n, ExternalDecl m n → n ∈ Unrefined.entered m entry → scope n

theorem Listed.selected (listed : Listed scope m entry) (empty : m.initOrder = [])
    (o : Spec.ExternalOracle .bits32) (input : SourceInput) : Selected scope m π o entry input := by
  intro n f xs fr now q at_ sent
  obtain ⟨name, d, found, ext, _⟩ := sent
  rw [name]
  exact listed f ⟨d, found, _, ext⟩ (Unrefined.call_entered empty at_)

/-- The two hosts agree on the names of `scope`. -/
def AgreeOn (scope : Name → Prop) (a b : Spec.ExternalOracle .bits32) : Prop :=
  ∀ q, scope q.name → a q = b q

theorem AgreeOn.symm (same : AgreeOn scope a b) : AgreeOn scope b a := fun q s => (same q s).symm

theorem restrict_agrees (src : Spec.ExternalOracle .bits32) : AgreeOn scope (restrict scope src) src := by
  intro q s
  funext h w
  simp only [restrict, s, ↓reduceIte]

theorem atTime_agree (listed : Listed scope m entry) (empty : m.initOrder = []) (same : AgreeOn scope a b) (n : Nat) :
    Spec.atTime m π a (Spec.start m entry input.args input.rt) n =
      Spec.atTime m π b (Spec.start m entry input.args input.rt) n := by
  have eq : restrict scope a = restrict scope b := by
    funext q h w
    unfold restrict
    split
    · next s => rw [same q s]
    · rfl
  rw [← restrict_atTime (listed.selected empty a input), ← restrict_atTime (listed.selected empty b input), eq]

private theorem step_of_atTime {st s : Spec.State .bits32} {o : Spec.ExternalOracle .bits32} {n : Nat}
    (at_ : Spec.atTime m π o st n = .inr s) : Spec.step m π o s = Spec.atTime m π o st (n+1) := by
  rw [Spec.atTime, at_]

theorem runs_agree (listed : Listed scope m entry) (empty : m.initOrder = []) (same : AgreeOn scope a b)
    {out : Spec.Outcome .bits32} (run : Spec.Runs m π a (Spec.start m entry input.args input.rt) out) :
    Spec.Runs m π b (Spec.start m entry input.args input.rt) out := by
  have all := atTime_agree (π := π) (input := input) listed empty same
  have path {states} (p : Spec.Path m π a (Spec.start m entry input.args input.rt) states) :
      Spec.Path m π b (Spec.start m entry input.args input.rt) states := by
    refine ⟨p.start, fun n => ?_⟩
    rw [step_of_atTime ((all n).symm.trans (p.atTime_eq n)), ← all]
    exact p.atTime_eq (n+1)
  cases run with
  | finite h => exact .finite ((all _).symm.trans h)
  | silent p stays => exact .silent (path p) stays
  | reactive p emits => exact .reactive (path p) emits

theorem behaves_agree (listed : Listed scope m entry) (empty : m.initOrder = []) (same : AgreeOn scope a b)
    {out : SourceBehavior} (run : SourceBehaves m π a entry input out) : SourceBehaves m π b entry input out := by
  obtain ⟨trace, raw, runs, rest⟩ := run
  refine ⟨trace, raw, runs_agree listed empty same runs, ?_⟩
  cases raw with
  | terminates tr w obs =>
    obtain ⟨n, v, mode, final, at_, last, eq⟩ := rest
    have all := atTime_agree (π := π) (input := input) listed empty same
    refine ⟨n, v, mode, final, (all n).symm.trans at_, ?_, eq⟩
    rw [step_of_atTime ((all n).symm.trans at_), ← all, ← step_of_atTime at_]
    exact last
  | _ => exact rest

/-- Only a constant can run without arguments to its end. -/
theorem constant_of_terminates (empty : m.initOrder = []) {n : Name} {rt : Spec.Runtime .bits32}
    {base : List Spec.Location} {tr w} {r : SourceResult}
    (run : SourceBehaves m π a n ⟨#[], base, rt⟩ (.terminates tr w r)) :
    ∃ d, m.program.findDecl? n = some d ∧ d.params = #[] := by
  obtain ⟨_, raw, _, rest⟩ := run
  cases raw with
  | terminates tr' w' obs =>
    obtain ⟨k, v, mode, final, at_, _, _⟩ := rest
    have one : Spec.atTime m π a (Spec.start m n #[] rt) 1 = .inr ⟨.call n #[], [], rt⟩ := by
      simp only [Spec.atTime, Spec.step, Spec.advance, Spec.start, Spec.initNext, empty]
      rfl
    by_contra no
    have two : ∃ out, Spec.step m π a ⟨.call n #[], [], rt⟩ = .inl out := by
      unfold Spec.step Spec.advance
      cases ran : Spec.invoke m a ⟨.call n #[], [], rt⟩ n #[] with
      | error e =>
        simp only [ran, bind, Except.bind]
        cases e <;> exact ⟨_, rfl⟩
      | ok next =>
        exfalso
        unfold Spec.invoke at ran
        obtain ⟨d, found, ran⟩ := Spec.bind_ok ran
        obtain ⟨env, bound, _⟩ := Spec.bind_ok ran
        refine no ⟨d, Spec.need_ok found, ?_⟩
        unfold Spec.bindParams at bound
        obtain ⟨_, size, _⟩ := Spec.bind_ok bound
        have := Spec.ensure_ok size
        exact Array.eq_empty_of_size_eq_zero (by simpa using this)
    obtain ⟨out, stop⟩ := two
    have stays (i : Nat) : Spec.atTime m π a (Spec.start m n #[] rt) (i+2) = .inl out := by
      induction i with
      | zero => rw [Spec.atTime, one]; exact stop
      | succ i ih => rw [Spec.atTime, ih]
    match k with
    | 0 => cases at_
    | 1 => cases one.symm.trans at_
    | k+2 => cases (stays k).symm.trans at_
  | definedFail => cases rest
  | silentDiverges => cases rest
  | reacts f =>
    change _ = mapEvents (observed m) (Spec.publicBehavior (R := SourceResult) (X := Empty) m rt.world (.reacts f)) at rest
    by_cases inf : Spec.InfinitelyPublic m f
    · rw [Spec.publicBehavior_reacts _ inf] at rest; cases rest
    · obtain ⟨_, _, _, eq⟩ := Spec.publicBehavior_silent (R := SourceResult) (X := Empty) rt.world inf
      rw [eq] at rest; cases rest
  | goesWrong => cases rest
  | exhausted _ _ e => exact e.elim

/-- `scope` has every external declaration that a run of the entry or of a constant can enter. -/
def Reaches (scope : Name → Prop) (m : Spec.Module) (entry : Name) : Prop :=
  ∀ n, ExternalDecl m n → CanEnter m entry n → scope n

theorem Reaches.listed (all : Reaches scope m entry) : Listed scope m entry := fun n ext mem => all n ext (.inl mem)

theorem Reaches.constant (all : Reaches scope m entry) {c : Name} {d : Spec.Decl}
    (found : m.program.findDecl? c = some d) (none : d.params = #[]) : Listed scope m c :=
  fun n ext mem => all n ext (.inr ⟨c, d, found, none, mem⟩)

theorem genuine_agree (all : Reaches scope m entry) (empty : m.initOrder = []) (same : AgreeOn scope a b) {h n v}
    (g : Genuine m a h n v) : Genuine m b h n v := by
  induction g with
  | run miss wf _ run eq ih =>
    obtain ⟨d, found, none⟩ := constant_of_terminates empty run
    exact .run miss wf ih (behaves_agree (all.constant found none) empty same run) eq

theorem caches_agree (all : Reaches scope m entry) (empty : m.initOrder = []) (same : AgreeOn scope a b) :
    GenuineCaches m a = GenuineCaches m b := by
  funext rt
  exact propext ⟨fun gs g mem => genuine_agree all empty same (gs g mem),
    fun gs g mem => genuine_agree all empty same.symm (gs g mem)⟩

theorem small_agree (listed : Listed scope m entry) (empty : m.initOrder = []) (same : AgreeOn scope a b) :
    SmallRun m a entry input = SmallRun m b entry input := by
  unfold SmallRun
  simp only [atTime_agree (π := Spec.stickyRcPolicy .bits32) (input := input) listed empty same]

/-- **The contract is the same for two hosts that agree on what a run can call.** -/
theorem contract_agree (all : Reaches scope m entry) (empty : m.initOrder = []) (same : AgreeOn scope a b)
    {entries : Array Name} (art : CompiledArtifact typedBinaryBackend m.program entries entry) (tgt : TargetOracle) :
    MeetsContract binaryModel art a tgt = MeetsContract binaryModel art b tgt := by
  have caches := caches_agree all empty same
  have valid : LegalInput m entry (binaryModel.slots art.artifact) a (binaryModel.HeapRel art.artifact) binaryModel.AbiMatches =
      LegalInput m entry (binaryModel.slots art.artifact) b (binaryModel.HeapRel art.artifact) binaryModel.AbiMatches := by
    funext abi input
    exact propext ⟨fun ok => ⟨ok.abi, ok.trace, ok.args, ok.owned, caches ▸ ok.caches, ok.entrySlot, ok.representable⟩,
      fun ok => ⟨ok.abi, ok.trace, ok.args, ok.owned, caches ▸ ok.caches, ok.entrySlot, ok.representable⟩⟩
  have rel : ResultRel m a (binaryModel.HeapRel art.artifact) = ResultRel m b (binaryModel.HeapRel art.artifact) := by
    funext t s
    simp only [ResultRel, caches]
  have runs : SourceBehaves m (Spec.stickyRcPolicy .bits32) a entry =
      SourceBehaves m (Spec.stickyRcPolicy .bits32) b entry := by
    funext input out
    exact propext ⟨behaves_agree all.listed empty same, behaves_agree all.listed empty same.symm⟩
  have fits : binaryModel.FitsHeadroom art.artifact a tgt m entry = binaryModel.FitsHeadroom art.artifact b tgt m entry := by
    funext input init
    change binaryHeadroom a m entry input init = binaryHeadroom b m entry input init
    unfold binaryHeadroom
    rw [small_agree all.listed empty same]
  simp only [MeetsContract, valid, rel, runs, fits]

end FirTalos.Linking.SourceFailure
