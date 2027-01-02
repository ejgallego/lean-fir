module

public import FirTalos.Binary.LinkerFloat
public import FirTalos.Binary.ExternalWordHost
public import Fir.Compiler.FloatMeaning
import all Fir.LeanIR.FloatPrimitives

/-!
For casts and sign operations, compare the source, hosted target and installed
helper on every binary64 encoding, including signaling and signed NaNs.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.FloatBridge
open Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Binary.ExternalOracleBridge FirTalos.Binary.LinkerFloat
open FirTalos.Concrete

def physical (x : Spec.ScalarValue .bits32) : Wasm.Value :=
  physicalOfLane (lane x).toLaneValue

/-- No registered source call can miss the independent Talos specification,
even on arguments outside the differential corpus. This proves definedness,
leaving numerical agreement as a separate obligation. -/
theorem floatSpec_total (op : FloatPrimitives.Op) (x y : UInt64) :
    (floatSpec op.entry.name
      ((floatCall x y op.entry.meaning).args.toList.map physical)).isSome = true := by
  unfold floatSpec
  rw [FloatPrimitives.find_entry, Option.bind_eq_bind, Option.bind_some]
  cases op <;> rfl

/-- Bit-preserving casts and sign operations have no rounding step. -/
def Raw (op : FloatPrimitives.Op) : Prop :=
  op = .ofBits ∨ op = .ofModel ∨ op = .neg ∨ op = .abs

/-- Supply this equation once per operation, independently of any host or program. -/
def Agrees (op : FloatPrimitives.Op) : Prop :=
  ∀ x y, let c := floatCall x y op.entry.meaning
         floatSpec op.entry.name (c.args.toList.map physical) = some (physical c.result)

theorem agrees_raw (op : FloatPrimitives.Op) (raw : Raw op) : Agrees op := by
  intro x y
  dsimp only
  unfold floatSpec
  rw [FloatPrimitives.find_entry, Option.bind_eq_bind, Option.bind_some]
  rcases raw with rfl | rfl | rfl | rfl <;> rfl

/-- All registered shapes reach the installed helper without a host
specification premise. For the raw operations its result agrees with FIR
on the entire input space. -/
theorem installed (op : FloatPrimitives.Op) (x y : UInt64)
    {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {h : Fir.Wasm.Function} {g : Wasm.Function} {idx : Nat}
    {b : Wasm.Store Unit} {tail : List Wasm.Value}
    (same : HelperStays.Same (Fir.Wasm.Emit.ResidentFloat.helper op) h)
    (adapted : FirTalos.function sm h = .ok g)
    (localFn : n.imports[idx]? = none)
    (found : n.funcs[idx - n.imports.length]? = some g)
    (pages : 0 < b.mem.pages) :
    let call := floatCall x y op.entry.meaning
    ∃ res, floatSpec op.entry.name (call.args.toList.map physical) = some res ∧
      Wasm.TerminatesWith {} n idx b ((call.args.toList.map physical).reverse ++ tail)
        (fun final values => final = b ∧ values = res :: tail) ∧
      (Raw op → res = physical call.result) := by
  dsimp only
  have pure : PureFloatExt op.entry.name := by
    apply Array.contains_iff_mem.mpr
    apply List.mem_toArray.mpr
    exact List.mem_map.mpr ⟨op, List.mem_of_find?_eq_some (FloatPrimitives.find_entry op), rfl⟩
  have emitted : emittedFloatHelper op.entry.name =
      some (Fir.Wasm.Emit.ResidentFloat.helper op) := by
    simp [emittedFloatHelper, FloatPrimitives.find_entry, Option.bind_eq_bind, Option.bind_some]
  obtain ⟨res, spec⟩ := Option.isSome_iff_exists.mp (floatSpec_total op x y)
  refine ⟨res, spec, terminatesWith_pureFloat pure emitted same adapted localFn found pages spec, ?_⟩
  intro raw
  exact Option.some.inj (spec.symm.trans (agrees_raw op raw x y))

/-- The source answer determines both the hosted call and the installed
Wasm result, with neither a heap effect nor a change of world. -/
theorem raw_agreement (op : FloatPrimitives.Op) (raw : Raw op) (x y : UInt64)
    {m : Spec.Module} {q : Spec.Request .bits32} {heap : Spec.Heap .bits32} {world : Nat}
    {tables : ClosureTables} {mem : MemoryState} {am : AddrMap} {args : Array ConcreteValue}
    (priv : PrivateScalarImports m) (wf : q.wellFormed m)
    (live : LiveArgs heap q.args) (rel : HeapRel tables heap mem am)
    (vals : TraceRel (SpecValueRel am) args q.args)
    (name : q.name = op.entry.name)
    (input : q.args = (floatCall x y op.entry.meaning).args.map Spec.Value.scalar)
    (result : q.result = .scalar (floatCall x y op.entry.meaning).result.type)
    (mode : q.resultMode = .owned)
    {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {h : Fir.Wasm.Function} {g : Wasm.Function} {idx : Nat}
    {b : Wasm.Store Unit} {tail : List Wasm.Value}
    (same : HelperStays.Same (Fir.Wasm.Emit.ResidentFloat.helper op) h)
    (adapted : FirTalos.function sm h = .ok g)
    (localFn : n.imports[idx]? = none)
    (found : n.funcs[idx - n.imports.length]? = some g)
    (pages : 0 < b.mem.pages) :
    let call := floatCall x y op.entry.meaning
    scalarPrimitives.meaning q heap world = .ok (.scalar call.result) heap world ∧
    scalarExternalTarget m q.name args mem world = .ok (lane call.result) mem world none ∧
    Wasm.TerminatesWith {} n idx b ((call.args.toList.map physical).reverse ++ tail)
      (fun final values => final = b ∧ values = physical call.result :: tail) := by
  have reply := float_reply op x y q heap world name input result mode
  obtain ⟨v, _, run, agree⟩ := installed (tail := tail) op x y same adapted localFn found pages
  rw [agree raw] at run
  exact ⟨reply, ExternalWords.scalar_target (priv.name wf) wf live rel vals reply, run⟩

end FirTalos.Binary.FloatBridge
