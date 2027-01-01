import FirTalos.Binary.JointOwned

/-!
# Shared call facts for resident arrays

Both constructors and push consume a sequence of physical i32 lanes.
A served declaration rules out refusals on every typed call, before
the binary proof inspects the actual host reply.
-/

set_option autoImplicit false

namespace FirTalos.Linking.Joint

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm (AbiKind)
open Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap FirTalos.Concrete

/-- Every typed request to a served declaration either succeeds or runs
out of memory. In particular its host cannot refuse to decode the call. -/
theorem Served.no_refusal {prims : Primitives} {host : TableHost}
    {covers : Spec.Module → Name → Prop} {m : Spec.Module} {entry n : Name}
    {tables : ClosureTables} {s : MemoryState} {args : Array ConcreteValue}
    (service : Served prims host covers) (prog : ProgramFacts m entry)
    (sig : covers m n) (call : TypedCall m tables n args s) (w : Nat) :
    ∀ reason, host tables.descriptors m n args s w ≠ .refuse reason := by
  obtain ⟨q, h, am, name, wf, typed, live, paid, mem, vals⟩ := call
  subst n
  obtain ⟨_, _, answer⟩ := service.total w prog sig wf typed live paid mem
  rcases service.related prog sig wf typed live paid mem vals answer with
    ⟨_, reply, _⟩ | ⟨_, _, _, reply, _⟩ <;> rw [reply] <;> nofun

/-- Read one physical word independent of the number and kinds of later
arguments. This avoids separate case splits over all physical value tuples. -/
theorem decode_word_head {k : AbiKind} {ks : List AbiKind} {i : Nat}
    {args : List Wasm.Value} {lanes : List LaneValue}
    (word : k.valueType = .i32)
    (ok : decodePhysicalLanes i (k :: ks) args = .ok lanes) :
    ∃ (w : Word32) (rest : List Wasm.Value) (tail : List LaneValue),
      args = .i32 (UInt32.ofNat w.value) :: rest ∧ lanes = .word32 w :: tail ∧
      decodePhysicalLanes (i + 1) ks rest = .ok tail := by
  cases args with
  | nil => simp [decodePhysicalLanes] at ok
  | cons a rest =>
    cases a <;> simp [decodePhysicalLanes, decodePhysicalLane, word, bind, Except.bind,
      pure, Except.pure] at ok
    rename_i bits
    cases dec : decodePhysicalLanes (i + 1) ks rest with
    | error err => rw [dec] at ok; cases ok
    | ok tail =>
      rw [dec] at ok
      cases ok
      exact ⟨Word32.ofUInt32 bits, rest, tail, by simp [Word32.ofUInt32], rfl, dec⟩

theorem decode_words_done {args : List Wasm.Value} {lanes : List LaneValue} {i : Nat}
    (ok : decodePhysicalLanes i [] args = .ok lanes) : args = [] ∧ lanes = [] := by
  cases args <;> simp [decodePhysicalLanes] at ok
  exact ⟨rfl, ok⟩

/-- A terminating execution determines a single final store, even when
the proof of the helper specifies that store only through a relation. -/
theorem CallStep.word {V : Type} {n : Wasm.Module} {idx g : Nat}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V} {cut : Store Unit → Prop}
    {a : Store Host} {b : Store Unit} {args tail : List Wasm.Value}
    {dst : Word32} {t : MemoryState}
    (run : TerminatesWith {} n idx b args
      (fun final out => out = .i32 (UInt32.ofNat dst.value) :: tail ∧
        R (replaceHeap a t) final)) :
    CallStep n idx g R view cut a b args tail (.ok (.word32 dst) t a.host.runtime.world none) := by
  obtain ⟨N, all⟩ := run
  obtain ⟨_, final, atN, rfl, related⟩ := all N le_rfl
  refine .inl ⟨_, _, final, rfl, related, N, fun fuel enough => ?_⟩
  have stable := Wasm.run_fuel_mono enough (by rw [atN]; nofun :
    Wasm.run N n idx b args {} ≠ .OutOfFuel)
  exact ⟨_, final, stable.trans atN, rfl, rfl⟩

end FirTalos.Linking.Joint
