import FirTalos.Binary.DecrementTagged
import FirTalos.HostedOracleBridge
import Fir.Compiler.ArrayHost
import Fir.Wasm.Emit.ResidentLinker

/-!
# The rules of the registry are sound

The five rules of the linker that refine a kind are sound (`registry_sound`) if the
host computes Lean's own functions on these five names (`Follows`), as the host for
the table of primitives does (`table_follows`).
-/

set_option autoImplicit false

namespace FirTalos.DecrementPass

open Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Emit.ResidentCallSite Fir.Wasm.Concrete FirTalos.Concrete FirTalos.HostedSteps
open Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives

/-- Successful external calls of `name` apply `run` to the contents of the arguments. -/
def Follows (E : ConcreteExternalImpl) (name : Lean.Name) (run : List Content → Option Content) : Prop :=
  ∀ {q : ConcreteExternalRequest} {rt : ConcreteRuntimeState} {a : ConcreteExternalResponse}, q.name = name →
    E.call q rt = .ok a → ∃ (types : List ImpureType) (cs : List Content) (c : Content) (v : ConcreteValue) (h : MemoryState)
      (n : Nat) (o : Option Observed),
      (types.zip (q.args.map ConcreteValue.ofLaneValue).toList).mapM (fun x => decode rt.heap x.1 x.2) = some cs ∧
      run cs = some c ∧ answer rt.heap rt.world c = .ok v h n o ∧ a.value = v.toLaneValue

/-- A host that uses a table for this name follows the table. -/
theorem table_follows {md : Spec.Module} {table : Lean.Name → List Content → Option Content} {oracle : TargetOracle}
    {name : Lean.Name} (uses : oracle name = leafHost md table name) :
    Follows (externalImplOfOracle oracle) name (table name) := by
  intro q rt a eq h
  subst eq
  simp only [externalImplOfOracle, ExternalOracleReply, uses] at h
  split at h
  · next v heap world o reply =>
    cases h
    unfold leafHost at reply
    split at reply
    · cases reply
    · next d found =>
      split at reply
      · split at reply
        · cases reply
        · next c ran =>
          split at reply
          · obtain ⟨cs, args, run⟩ := Option.bind_eq_some_iff.mp ran
            refine ⟨d.params.toList.map paramType, cs, c, v, _, _, _, ?_, run, reply, rfl⟩
            unfold contentsAt at args
            rw [← args, List.zip_map_left, List.mapM_map]
            rfl
          · cases reply
      · cases reply
  all_goals cases h

/-! ## Numbers -/

theorem read_small {s : MemoryState} {t : ImpureType} {u : UInt32} {c : Content} {n : Nat}
    (small : u = 0 ∨ u.toNat % 2 = 1) (h : decode s t (.word32 (Word32.ofUInt32 u)) = some c)
    (read : (Leaf.read c : Option Nat) = some n) : n ≤ 2147483647 ∧ n = u.toNat / 2 := by
  have word : decodeWord s (Word32.ofUInt32 u) = some c → n ≤ 2147483647 ∧ n = u.toNat / 2 := by
    intro h
    unfold decodeWord at h
    obtain rfl | odd := small
    · rw [show (Word32.ofUInt32 0).classify = .sentinel by decide] at h
      cases h
      cases read
    · have ne : (Word32.ofUInt32 u).value ≠ 0 := by simp only [Word32.ofUInt32]; omega
      have imm : (Word32.ofUInt32 u).classify = .immediate := by
        unfold Word32.classify
        rw [ite_eq_right ne, ite_eq_left (show (Word32.ofUInt32 u).value % 2 = 1 from odd)]
      simp only [imm, Word32.decodeImmediate?, ite_true, Option.bind_some] at h
      split at h
      · next bound =>
        cases h
        cases read
        exact ⟨bound, rfl⟩
      · cases h
  cases t with
  | scalar k => cases k <;> cases h <;> cases read
  | _ => exact word h

theorem read_range {s : MemoryState} {t : ImpureType} {u : UInt32} {c : Content} {x : Word}
    (small : u.toNat ≤ 2147483647) (h : decode s t (.word32 (Word32.ofUInt32 u)) = some c)
    (read : (Leaf.read c : Option Word) = some x) : x.toNat ≤ 2147483647 := by
  have word : decodeWord s (Word32.ofUInt32 u) = some c → False := by
    intro h
    unfold decodeWord at h
    split at h
    · obtain ⟨n, _, h⟩ := Option.bind_eq_some_iff.mp h
      split at h <;> cases h
      cases read
    · obtain ⟨o, _, rfl⟩ := Option.map_eq_some_iff.mp h
      cases o <;> cases read
    · cases h; cases read
    · cases h
  cases t with
  | scalar k =>
    cases k <;> cases h <;> cases read
    simp only [Word32.ofUInt32, BitVec.toNat_ofNat]
    exact Nat.le_trans (Nat.mod_le _ _) small
  | _ => exact (word h).elim

theorem fits_nat {s h : MemoryState} {w k n : Nat} {v : ConcreteValue} {o : Option Observed} (small : n ≤ 2147483647)
    (reply : answer s w (Leaf.give n) = .ok v h k o) : Shape.small.Fits (physicalOfLane v.toLaneValue) := by
  have give : (Leaf.give n : Content) = .tagged n small := dite_eq_left small
  rw [give] at reply
  cases reply
  refine ⟨_, rfl, .inr ?_⟩
  have : (UInt32.ofNat (Word32.encodeImmediate n small).value).toNat = n * 2 + 1 :=
    UInt32.toNat_ofNat_of_lt' (by simp only [Word32.encodeImmediate, UInt32.size]; omega)
  rw [this]
  omega

theorem fits_word {s h : MemoryState} {w k : Nat} {x : Word} {v : ConcreteValue} {o : Option Observed}
    (small : x.toNat ≤ 2147483647) (reply : answer s w (Leaf.give x) = .ok v h k o) :
    Shape.range.Fits (physicalOfLane v.toLaneValue) := by
  cases reply
  refine ⟨_, rfl, ?_⟩
  have : (UInt32.ofNat (Word32.ofUInt32 (UInt32.ofBitVec x)).value).toNat = x.toNat := by
    simp only [Word32.ofUInt32, UInt32.ofNat_toNat]; rfl
  rw [this]
  exact small

/-! ## Calls -/

/-- The import of a declaration, with its host function. -/
theorem declared_host {m : Fir.Wasm.Module} {spell : Lean.Name → String} {pre : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    (adapted : FirTalos.adapt m spell = .ok pre) (resolved : FirTalos.Concrete.resolveHosts m = .ok hosts)
    {name : Lean.Name} {i : Import} (found : m.imports.find? (·.declaration? == some name) = some i) {kind : AbiKind}
    (result : i.signature.results = #[kind]) {k : Nat} (index : callIndex? m (.declaration name) = some k) :
    ∃ imp op, pre.wasmModule.imports[k]? = some imp ∧ hosts.env.funcs[k]? = some (externalFn op kind) ∧
      op.name = name ∧ op.signature = i.signature ∧ imp.params.length = i.signature.params.size ∧ imp.results.length = 1 := by
  have found' : m.imports.toList.find? (·.declaration? == some name) = some i := by
    rw [← found]; cases m.imports; simp
  simp only [callIndex?, findImportTarget?, array_index (Fir.Wasm.Module.imports _)] at index
  cases e : m.imports.toList.findIdx? fun i => i.declaration? == some name with
  | none =>
    rw [List.findIdx?_eq_none_iff] at e
    have := e i (List.mem_of_find?_eq_some found')
    have yes := List.find?_some found'
    rw [this] at yes
    cases yes
  | some j =>
    rw [e] at index
    cases index
    obtain ⟨i', at_, yes, found''⟩ := first_index e
    rw [found'] at found''
    cases found''
    have key : i.key = .external name := by
      cases e : i.key <;> simp [Import.declaration?, e] at yes
      rw [yes]
    rw [Array.getElem?_toList] at at_
    obtain ⟨types, kind', h, _, results, _, at', fn⟩ := FirTalos.Concrete.resolveHosts_external_at resolved at_ key
    rw [result] at results
    cases kind' with
    | none => simp at results
    | some kind' =>
      obtain rfl : kind = kind' := by simpa using results
      refine ⟨importDecl i, _, by rw [import_at adapted, at_]; rfl, by rw [host_at at', fn], rfl, rfl, ?_, ?_⟩
      · simp [importDecl]
      · simp [importDecl, result]

/-- What a returned call of an external function says. -/
theorem external_returns {E : ConcreteExternalImpl} {op : ExternalOperation} {kind : AbiKind} {st st' : Wasm.Store Host}
    {args vs : List Wasm.Value} {run : List Content → Option Content} (same : st.host.externals = E)
    (follows : Follows E op.name run) (ret : (externalFn op kind).invoke st args = .Return vs st') :
    ∃ lanes types cs c v h n o, decodePhysicalLanes 0 op.signature.params.toList args = .ok lanes ∧
      (List.zip types (lanes.map ConcreteValue.ofLaneValue)).mapM (fun x => decode st.host.runtime.heap x.1 x.2) = some cs ∧
      run cs = some c ∧ answer st.host.runtime.heap st.host.runtime.world c = .ok v h n o ∧
      vs = [physicalOfLane v.toLaneValue] := by
  simp only [externalFn, externalStep] at ret
  split at ret
  · cases ret
  · next lanes decoded =>
    split at ret
    · cases ret
    · next rt result invoked =>
      split at ret
      · cases ret
        rw [same] at invoked
        unfold ConcreteExternalImpl.invoke at invoked
        cases called : E.call (concreteExternalRequest op kind lanes.toArray) st.host.runtime with
        | error => rw [called] at invoked; cases invoked
        | ok a =>
          rw [called] at invoked
          cases invoked
          obtain ⟨types, cs, c, v, h, n, o, x1, x2, x3, x4⟩ := follows rfl called
          exact ⟨lanes, types, cs, c, v, h, n, o, decoded, by simpa [concreteExternalRequest] using x1, x2, x3, by rw [x4]⟩
      · cases ret

theorem lane_word {u : UInt32} {kind : AbiKind} {lane : LaneValue} (h : decodePhysicalLane kind (.i32 u) = .ok lane) :
    lane = .word32 (Word32.ofUInt32 u) := by
  unfold decodePhysicalLane at h
  cases k : kind.valueType <;> rw [k] at h <;> cases h
  rfl

theorem lanes_one {k : AbiKind} {a : Wasm.Value} {lanes : List LaneValue}
    (h : decodePhysicalLanes 0 [k] [a] = .ok lanes) : ∃ x, lanes = [x] ∧ decodePhysicalLane k a = .ok x := by
  simp only [decodePhysicalLanes, bind, Except.bind, pure, Except.pure] at h
  cases e : decodePhysicalLane k a with
  | ok x => simp only [e] at h; cases h; exact ⟨x, rfl, rfl⟩
  | error f => cases f <;> simp only [e] at h <;> cases h

theorem lanes_two {k l : AbiKind} {a b : Wasm.Value} {lanes : List LaneValue}
    (h : decodePhysicalLanes 0 [k, l] [a, b] = .ok lanes) :
    ∃ x y, lanes = [x, y] ∧ decodePhysicalLane k a = .ok x ∧ decodePhysicalLane l b = .ok y := by
  simp only [decodePhysicalLanes, bind, Except.bind, pure, Except.pure] at h
  cases e : decodePhysicalLane k a with
  | ok x =>
    cases e' : decodePhysicalLane l b with
    | ok y => simp only [e, e'] at h; cases h; exact ⟨x, y, rfl, rfl, rfl⟩
    | error f => cases f <;> simp only [e, e'] at h <;> cases h
  | error f => cases f <;> simp only [e] at h <;> cases h

theorem run_one {α β : Type} [Leaf α] [Leaf β] {f : α → β} {types : List ImpureType} {x : ConcreteValue}
    {s : MemoryState} {cs : List Content} {c : Content}
    (h : (types.zip [x]).mapM (fun x => decode s x.1 x.2) = some cs) (run : fn1 f cs = some c) :
    ∃ t a n, decode s t x = some a ∧ Leaf.read a = some n ∧ c = Leaf.give (f n) := by
  cases types with
  | nil => cases h; cases run
  | cons t types =>
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨a, da, _, rfl, rfl⟩ := h
    simp only [fn1, fn1?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at run
    obtain ⟨n, read, _, rfl, rfl⟩ := run
    exact ⟨t, a, n, da, read, rfl⟩

theorem run_two {α β γ : Type} [Leaf α] [Leaf β] [Leaf γ] {f : α → β → γ} {types : List ImpureType} {x y : ConcreteValue}
    {s : MemoryState} {cs : List Content} {c : Content}
    (h : (types.zip [x, y]).mapM (fun x => decode s x.1 x.2) = some cs) (run : fn2 f cs = some c) :
    ∃ t t' a b n k, decode s t x = some a ∧ decode s t' y = some b ∧ Leaf.read a = some n ∧ Leaf.read b = some k ∧
      c = Leaf.give (f n k) := by
  cases types with
  | nil => cases h; cases run
  | cons t types =>
    cases types with
    | nil =>
      simp only [List.zip_cons_cons, List.zip_nil_left, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
        Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨a, _, _, rfl, rfl⟩ := h
      cases run
    | cons t' types =>
      simp only [List.zip_cons_cons, List.zip_nil_right, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
        Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨a, da, _, ⟨b, db, _, rfl, rfl⟩, rfl⟩ := h
      simp only [fn2, fn2?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at run
      obtain ⟨n, ra, k, rb, _, rfl, rfl⟩ := run
      exact ⟨t, t', a, b, n, k, da, db, ra, rb, rfl⟩

/-! ## The five rules -/

/-- The rules that refine a kind: target, signature, conditions. -/
inductive Rule : CallTarget → Signature → ConditionalResultRefinement → Prop
  | sub : Rule (.declaration ``Nat.sub) { params := #[.tobject, .tobject], results := #[.tobject] }
      { argumentKinds := #[some .tagged, none], kind := .tagged }
  | land : Rule (.declaration ``Nat.land) { params := #[.tobject, .tobject], results := #[.tobject] }
      { argumentKinds := #[none, some .tagged], kind := .tagged }
  | mod : Rule (.declaration ``Nat.mod) { params := #[.tobject, .tobject], results := #[.tobject] }
      { argumentKinds := #[none, none], argumentFacts := #[none, some .positiveTaggedNat], kind := .tagged }
  | ofNat : Rule (.declaration ``USize.ofNat) { params := #[.tobject], results := #[.usize] }
      { argumentKinds := #[some .tagged], kind := .usize, resultFact? := some .fitsTaggedNat }
  | toNat : Rule (.declaration ``USize.toNat) { params := #[.usize], results := #[.tobject] }
      { argumentKinds := #[none], argumentFacts := #[some .fitsTaggedNat], kind := .tagged }

/-- The host computes Lean's own functions for the targets of the rules. -/
structure Computes (E : ConcreteExternalImpl) : Prop where
  sub : Follows E ``Nat.sub (fn2 Nat.sub)
  land : Follows E ``Nat.land (fn2 Nat.land)
  mod : Follows E ``Nat.mod (fn2 Nat.mod)
  ofNat : Follows E ``USize.ofNat (fn1 fun n : Nat => (BitVec.ofNat 32 n : Word))
  toNat : Follows E ``USize.toNat (fn1 fun x : Word => x.toNat)

/-- The private names of the rules. -/
def ruleNames : List Lean.Name := [``Nat.sub, ``Nat.land, ``Nat.mod, ``USize.ofNat, ``USize.toNat]

/-- The host with the whole table of primitives computes the targets of the rules. -/
theorem table_computes (md : Spec.Module) (pub : TargetOracle)
    (own : ∀ name ∈ ruleNames, (md.metaOf name).publicIO = false) :
    Computes (externalImplOfOracle (besidePublic md (tableHost md) pub)) := by
  have uses : ∀ name ∈ ruleNames, besidePublic md (tableHost md) pub name = leafHost md scalarTable name := by
    intro name mem
    funext args s w
    have none : isArrayRead name = false := by
      simp only [ruleNames, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl <;> rfl
    simp only [besidePublic, own name mem, tableHost, none, Bool.false_eq_true, ite_false]
  exact {
    sub := table_follows (uses _ (by simp [ruleNames]))
    land := table_follows (uses _ (by simp [ruleNames]))
    mod := table_follows (uses _ (by simp [ruleNames]))
    ofNat := table_follows (uses _ (by simp [ruleNames]))
    toNat := table_follows (uses _ (by simp [ruleNames])) }

/-- The target of the rule is an import with the signature of the rule. The linker
checks this before the passes. -/
def Imported (m : Fir.Wasm.Module) (w : Rewrite) : Prop :=
  ∀ name, w.target = .declaration name → ∃ i, m.imports.find? (·.declaration? == some name) = some i ∧ i.signature = w.signature

theorem length_one {α : Type} {l : List α} (h : l.length = 1) : ∃ a, l = [a] := by
  match l, h with | [a], _ => exact ⟨a, rfl⟩

theorem length_two {α : Type} {l : List α} (h : l.length = 2) : ∃ a b, l = [a, b] := by
  match l, h with | [a, b], _ => exact ⟨a, b, rfl⟩

theorem rule_sound {m : Fir.Wasm.Module} {spell : Lean.Name → String} {pre : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    (adapted : FirTalos.adapt m spell = .ok pre) (resolved : FirTalos.Concrete.resolveHosts m = .ok hosts)
    {E : ConcreteExternalImpl} (computes : Computes E) {w : Rewrite} {r : ConditionalResultRefinement}
    (rule : Rule w.target w.signature r) (imported : Imported m w) :
    RuleSound m pre.wasmModule hosts.env (fun st => st.host.externals = E) w r := by
  obtain ⟨target, signature, body, locals, cond⟩ := w
  dsimp only at rule
  intro k index
  cases rule with
  | sub =>
    obtain ⟨i, found, sig⟩ := imported _ rfl
    obtain ⟨imp, op, a, b, name, sig', c, d⟩ := declared_host adapted resolved found (kind := .tobject) (by rw [sig]) index
    refine ⟨imp, _, a, b, by rw [c, sig]; rfl, d, fun st args vs st' inv len meets ret => ?_⟩
    obtain ⟨x, y, rfl⟩ := length_two len
    obtain ⟨u, rfl, small⟩ := (meets 0 x rfl).kind rfl
    obtain ⟨_, types, cs, c, v, h, n, o, lanes, args, run, reply, rfl⟩ := external_returns inv (name ▸ computes.sub) ret
    rw [sig', sig] at lanes
    obtain ⟨_, _, rfl, l1, l2⟩ := lanes_two lanes
    cases lane_word l1
    obtain ⟨t, t', _, _, n, k, d1, d2, r1, r2, rfl⟩ := run_two args run
    have bound := (read_small small d1 r1).1
    exact ⟨_, [], rfl, fits_nat (Nat.le_trans (Nat.sub_le n k) bound) reply⟩
  | land =>
    obtain ⟨i, found, sig⟩ := imported _ rfl
    obtain ⟨imp, op, a, b, name, sig', c, d⟩ := declared_host adapted resolved found (kind := .tobject) (by rw [sig]) index
    refine ⟨imp, _, a, b, by rw [c, sig]; rfl, d, fun st args vs st' inv len meets ret => ?_⟩
    obtain ⟨x, y, rfl⟩ := length_two len
    obtain ⟨u, rfl, small⟩ := (meets 1 y rfl).kind rfl
    obtain ⟨_, types, cs, c, v, h, n, o, lanes, args, run, reply, rfl⟩ := external_returns inv (name ▸ computes.land) ret
    rw [sig', sig] at lanes
    obtain ⟨_, _, rfl, l1, l2⟩ := lanes_two lanes
    cases lane_word l2
    obtain ⟨t, t', _, _, n, k, d1, d2, r1, r2, rfl⟩ := run_two args run
    have bound := (read_small small d2 r2).1
    exact ⟨_, [], rfl, fits_nat (Nat.le_trans Nat.and_le_right bound) reply⟩
  | mod =>
    obtain ⟨i, found, sig⟩ := imported _ rfl
    obtain ⟨imp, op, a, b, name, sig', c, d⟩ := declared_host adapted resolved found (kind := .tobject) (by rw [sig]) index
    refine ⟨imp, _, a, b, by rw [c, sig]; rfl, d, fun st args vs st' inv len meets ret => ?_⟩
    obtain ⟨x, y, rfl⟩ := length_two len
    obtain ⟨u, rfl, odd, pos⟩ := (meets 1 y rfl).positive rfl
    obtain ⟨_, types, cs, c, v, h, n, o, lanes, args, run, reply, rfl⟩ := external_returns inv (name ▸ computes.mod) ret
    rw [sig', sig] at lanes
    obtain ⟨_, _, rfl, l1, l2⟩ := lanes_two lanes
    cases lane_word l2
    obtain ⟨t, t', _, _, n, k, d1, d2, r1, r2, rfl⟩ := run_two args run
    obtain ⟨bound, half⟩ := read_small (.inr odd) d2 r2
    exact ⟨_, [], rfl, fits_nat (Nat.le_trans (Nat.le_of_lt (Nat.mod_lt n (by omega))) bound) reply⟩
  | ofNat =>
    obtain ⟨i, found, sig⟩ := imported _ rfl
    obtain ⟨imp, op, a, b, name, sig', c, d⟩ := declared_host adapted resolved found (kind := .usize) (by rw [sig]) index
    refine ⟨imp, _, a, b, by rw [c, sig]; rfl, d, fun st args vs st' inv len meets ret => ?_⟩
    obtain ⟨x, rfl⟩ := length_one len
    obtain ⟨u, rfl, small⟩ := (meets 0 x rfl).kind rfl
    obtain ⟨_, types, cs, c, v, h, n, o, lanes, args, run, reply, rfl⟩ := external_returns inv (name ▸ computes.ofNat) ret
    rw [sig', sig] at lanes
    obtain ⟨_, rfl, l1⟩ := lanes_one lanes
    cases lane_word l1
    obtain ⟨t, _, n, d1, r1, rfl⟩ := run_one args run
    have bound := (read_small small d1 r1).1
    exact ⟨_, [], rfl, fits_word (by rw [BitVec.toNat_ofNat]; exact Nat.le_trans (Nat.mod_le _ _) bound) reply⟩
  | toNat =>
    obtain ⟨i, found, sig⟩ := imported _ rfl
    obtain ⟨imp, op, a, b, name, sig', c, d⟩ := declared_host adapted resolved found (kind := .tobject) (by rw [sig]) index
    refine ⟨imp, _, a, b, by rw [c, sig]; rfl, d, fun st args vs st' inv len meets ret => ?_⟩
    obtain ⟨x, rfl⟩ := length_one len
    obtain ⟨u, rfl, small⟩ := (meets 0 x rfl).range rfl
    obtain ⟨_, types, cs, c, v, h, n, o, lanes, args, run, reply, rfl⟩ := external_returns inv (name ▸ computes.toNat) ret
    rw [sig', sig] at lanes
    obtain ⟨_, rfl, l1⟩ := lanes_one lanes
    cases lane_word l1
    obtain ⟨t, _, n, d1, r1, rfl⟩ := run_one args run
    exact ⟨_, [], rfl, fits_nat (read_range small d1 r1) reply⟩

/-! ## The registry of the linker -/

open private callSiteRewritesForStep availableCallSiteRewrites from Fir.Wasm.Emit.ResidentLinker

theorem step_rule (step : ResidentLinker.Step) : ∀ w ∈ (callSiteRewritesForStep step).toList, ∀ r,
    w.conditionalResultRefinement? = some r → Rule w.target w.signature r := by
  cases step <;> intro w mem r h
  all_goals
    repeat
      rcases List.mem_cons.mp mem with rfl | mem
      · first
        | (cases h; done)
        | (cases h; first | exact .sub | exact .land | exact .mod | exact .ofNat | exact .toNat)
    exact absurd mem List.not_mem_nil

theorem registry_rule {steps : Array ResidentLinker.Step} {m : Fir.Wasm.Module} {w : Rewrite}
    (mem : w ∈ availableCallSiteRewrites steps m) :
    (∀ r, w.conditionalResultRefinement? = some r → Rule w.target w.signature r) ∧
      ∀ name, w.target = .declaration name → ∃ i ∈ m.imports, i.declaration? = some name := by
  unfold availableCallSiteRewrites at mem
  rw [Array.mem_filter, Array.mem_flatMap] at mem
  obtain ⟨⟨step, _, mem⟩, available⟩ := mem
  refine ⟨step_rule step w (by simpa using mem), fun name e => ?_⟩
  rw [e] at available
  simpa [Array.mem_filterMap] using available

/-! ## What the linker checks -/

theorem loop_ok {α β ε : Type} (f : α → β → Except ε (ForInStep β)) (P : α → Prop)
    (body : ∀ a b s, f a b = .ok s → (∃ c, s = .yield c) ∧ P a) (l : List α)
    (b out : β) (h : forIn l b f = .ok out) : ∀ a ∈ l, P a := by
  induction l generalizing b with
  | nil => intro a mem; cases mem
  | cons x l ih =>
    rw [List.forIn_cons] at h
    cases e : f x b with
    | error => rw [e] at h; cases h
    | ok s =>
      obtain ⟨⟨c, rfl⟩, p⟩ := body x b s e
      rw [e] at h
      intro a mem
      obtain rfl | mem := List.mem_cons.mp mem
      · exact p
      · exact ih c h a mem

theorem kinds_eq {a b : Array AbiKind} (h : (a == b) = true) : a = b := by
  have : LawfulBEq AbiKind := { eq_of_beq := kind_beq, rfl := by intro a; cases a <;> rfl }
  exact eq_of_beq h

theorem signature_eq {a b : Signature} (h : (a == b) = true) : a = b := by
  obtain ⟨p, r⟩ := a
  obtain ⟨p', r'⟩ := b
  have : (p == p' && r == r') = true := h
  rw [Bool.and_eq_true] at this
  rw [kinds_eq this.1, kinds_eq this.2]

theorem validated_signature {rewrites : Array Rewrite} {m : Fir.Wasm.Module} (h : validateRewrites rewrites m = .ok ()) :
    ∀ w ∈ rewrites, m.callSignature? w.target = some w.signature := by
  intro w mem
  unfold validateRewrites at h
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · cases h
  next out ran =>
  rw [← Array.forIn_toList] at ran
  obtain ⟨i, low, rfl⟩ := Array.mem_iff_getElem.mp mem
  refine loop_ok _ (fun a : Rewrite × Nat => m.callSignature? a.1.target = some a.1.signature) ?_ _ _ _ ran
    (rewrites[i], i) (by
      have : (rewrites[i], i) = rewrites.zipIdx[i]'(by simpa using low) := by simp
      rw [this]
      exact Array.mem_toList_iff.mpr (Array.getElem_mem _))
  · intro a b s h
    split at h
    · cases h
    · split at h
      · next signature found =>
        split at h
        · next same =>
          rw [found, signature_eq same]
          refine ⟨?_, rfl⟩
          repeat' split at h
          all_goals first | (cases h; done) | (cases h; exact ⟨_, rfl⟩)
        · cases h
      · cases h

theorem registry_imported {steps : Array ResidentLinker.Step} {m : Fir.Wasm.Module}
    (valid : validateRewrites (availableCallSiteRewrites steps m) m = .ok ()) {w : Rewrite}
    (mem : w ∈ availableCallSiteRewrites steps m) : Imported m w := by
  intro name e
  obtain ⟨i, inside, at_⟩ := (registry_rule mem).2 name e
  have sig := validated_signature valid w mem
  rw [e] at sig
  unfold Module.callSignature? at sig
  dsimp only at sig
  split at sig
  · next i found => exact ⟨i, found, Option.some.inj sig⟩
  · next none_ =>
    rw [Array.find?_eq_none] at none_
    exact absurd (beq_iff_eq.mpr at_) (none_ i inside)

theorem rule_words {m : Fir.Wasm.Module} {w : Rewrite} {r : ConditionalResultRefinement} (rule : Rule w.target w.signature r)
    (signed : m.callSignature? w.target = some w.signature) : Words m w r := by
  have : w.signature.params.size = r.argumentKinds.size ∧ (∀ k ∈ w.signature.params, k.valueType = .i32) ∧
      ∃ k, w.signature.results = #[k] ∧ k.valueType = .i32 := by
    clear signed
    generalize w.target = t at rule
    generalize w.signature = s at rule ⊢
    cases rule <;> exact ⟨rfl, by simp [AbiKind.valueType], _, rfl, rfl⟩
  exact ⟨signed, this.1, this.2.1, this.2.2⟩

/-- The rules that the linker takes from its registry are sound. That their
calls are typed follows from the validator. -/
theorem registry_sound {steps : Array ResidentLinker.Step} {m : Fir.Wasm.Module} {spell : Lean.Name → String} {pre : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts} {E : ConcreteExternalImpl}
    (adapted : FirTalos.adapt m spell = .ok pre) (resolved : FirTalos.Concrete.resolveHosts m = .ok hosts)
    (valid : validateRewrites (availableCallSiteRewrites steps m) m = .ok ()) (computes : Computes E) :
    RulesHold (availableCallSiteRewrites steps m) m pre.wasmModule hosts.env (fun st => st.host.externals = E) := by
  have named : Named (availableCallSiteRewrites steps m) := by
    intro w mem r h
    have := (registry_rule mem).1 r h
    generalize w.target = t at this
    generalize w.signature = sig at this
    cases this <;> exact ⟨_, rfl⟩
  refine ⟨?_, named, fun w mem r h => rule_sound adapted resolved computes ((registry_rule mem).1 r h) (registry_imported valid mem),
    fun w mem r h => rule_words ((registry_rule mem).1 r h) (validated_signature valid w mem)⟩
  · intro w mem r h fact
    have := (registry_rule mem).1 r h
    generalize w.target = t at this
    generalize w.signature = sig at this
    cases this <;> cases fact

/-! ## The whole premise -/

section Linker

variable {services : HostServices} {oracle : TargetOracle} {before after : HostedArtifact}
  {hosts : FirTalos.Concrete.ResolvedHosts}
  {symbol : HostedExport} {init : TargetInit} {store : Wasm.Store Host} {read : CacheProjection}

/-- As `rawAt_declared`, for the rules that the linker takes from its registry. -/
theorem rawAt_registry (steps : Array ResidentLinker.Step)
    (passed : after.symbolic = linkerModule (availableCallSiteRewrites steps before.symbolic) before.symbolic)
    (valid : validateRewrites (availableCallSiteRewrites steps before.symbolic) before.symbolic = .ok ())
    (resolved : FirTalos.Concrete.resolveHosts before.symbolic = .ok hosts)
    (empty : store.host.failure? = none)
    (computes : Computes store.host.externals)
    (args : ∀ {f}, before.symbolic.functions[symbol.sourceIndex]? = some f → init.args.size = f.params.size ∧
      ∀ i, kindAt f i = some .tagged → ∀ c, init.args[i]? = some c → Shape.small.Fits (physicalOfLane c.toLaneValue))
    (small : ∀ {f w}, before.symbolic.functions[symbol.sourceIndex]? = some f →
      before.adapted.wasmModule.funcs[symbol.sourceIndex]? = some w →
      SmallRun before.symbolic before.adapted.wasmModule
        (returnMachine read (services.trap oracle) before.adapted.wasmModule hosts.env) (entryFrame store w init) f)
    {new old : RawTargetBehavior} (run : rawAt services oracle after symbol init store read new)
    (run' : rawAt services oracle before symbol init store read old) :
    new = old ∨ ∃ n k st,
      new = filterMapEvents (services.observe oracle) init.world
        (classifyHeapTrap (viewEvents id) (services.trap oracle) n st) ∧
      old = filterMapEvents (services.observe oracle) init.world
        (classifyHeapTrap (viewEvents id) (services.trap oracle) k st) :=
  rawAt_declared _ passed resolved empty
    (registry_sound before.adaptedFromSource resolved valid computes) args small run run'

end Linker

end FirTalos.DecrementPass
