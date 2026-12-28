import Batteries.Tactic.OpenPrivate
import Fir.Compiler.NatSourceBudget
import FirTalos.Binary.NatWordPower

/-!
# Power at a linked call site

The power import has no inline rewrite. The joint linker uses the same
direct-call rule as bitwise or. Its surviving row supplies the helper
needed for the word result, including after global indices move.
-/

set_option autoImplicit false
namespace FirTalos.Linking.Joint.WordPower

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps
open FirTalos.Binary FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode
open FirTalos.Binary.CompiledTransport FirTalos.Binary.HelperStays
open FirTalos.Binary.LinkerNatArith FirTalos.Linking.NatMulDiv FirTalos.Linking.Headroom
open Fir.Wasm.Emit.BinaryNames (prepare)
open private requiredHelpers from Fir.Wasm.Emit.ResidentNatArithmetic
open private calls_of_declCalls from FirTalos.Binary.LinkerNatArith
open private natArith_required_names natArith_present_nonempty from FirTalos.Binary.JointNatBitwise

/-- All direct calls in the power body must be checked by the arithmetic
pass or installed by it along with the power helper. -/
private theorem dependencies :
    Calls (fun n => n ∈ requiredHelpers ∨ n = ResidentNatArithmetic.mulFunction.name)
      ResidentNatArithmetic.powFunction.body := by
  refine calls_of_declCalls _ (by decide +kernel) ?_
  repeat' first
    | exact List.forall_mem_nil _
    | refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
    | exact Or.inr rfl
    | exact Or.inl (by decide +kernel)

def code : Make := fun _ _ p fs =>
  p = [.call (.declaration ResidentNatArithmetic.powFunction.name)] ∧
  fs = [ResidentNatArithmetic.powFunction]

def installed : HelperInstalled (· = .declaration ``Nat.pow) code :=
  NatBitwise.arithmeticDirectInstalled ``Nat.pow ResidentNatArithmetic.powFunction
    (.inr (.inr rfl)) rfl (by
      intro m out ok enabled
      have nonempty := natArith_present_nonempty
        (by simp [ResidentNatArithmetic.externalDeclarations]) enabled
      obtain ⟨mem, _, _, _, _, mul⟩ := natArithmeticAvailable_installs_op .pow enabled ok
      refine ⟨⟨_, mem, .refl _⟩, natPow_invariants.settled, ?_, natPow_invariants.helper, by decide⟩
      exact dependencies.imp (fun nm h => by
        rcases h with req | rfl
        · exact natArith_required_names (CompiledAbi.mapError_ok ok) nonempty req
        · exact ⟨_, (mul rfl).1, rfl⟩) _)

/-- Specialize the linker's call-site premises to the tagged operands
of an actual source call with a one-word result. The reached source state
pays for the allocation. The theorem covers the direct call itself, before
the enclosing host updates its trace. It does not assert an unrestricted
`Operates` instance for powers. -/
theorem placed_word_power
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {art : BinaryArtifact} {hosted : HostedArtifact}
    {before p s : FwModule} {d : ResidentPanicReport.Descriptor}
    {c : Linker.Code} {ρ : Nat → Nat} {g₀ g : Nat} {rows : List Wasm.Function} {decoded : Wasm.Module}
    {hosts : FirTalos.Concrete.ResolvedHosts} {l j : Nat} {row : Fir.Wasm.Import}
    {fs : List FwFunction} {q : Wasm.Program}
    (site : Site mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts)
    (orig : hosted.symbolic.imports[l]? = some row)
    (key : row.key = .external ``Nat.pow)
    (made : code (prepare art.source) (.declaration ``Nat.pow) (c (.declaration ``Nat.pow)) fs)
    (moved : ∀ u ∈ fs, (∃ h ∈ art.linked.functions, h.name = u.name) →
      ∃ h ∈ art.linked.functions, Moved ρ u h)
    (hit : (Linker.table before art.linked c ρ).code j l q)
    {init : TargetInit} {a : Store Host} {b : Store Unit} {tail : List Wasm.Value}
    (rel : RoomStore (translated art.linked rows) (Linker.table before art.linked c ρ)
      (linkedReportFinish art.linked) g init.world (closureDispatch hosted.symbolic)
      (closureDescriptors hosted.symbolic) a b)
    {base x y : Nat} {h : Spec.Heap .bits32} {tr : Array (Spec.Event .bits32)}
    {time input src event} {next : Spec.State .bits32} {req : Spec.Request .bits32} {w w' v report}
    (small : SmallRun mod src entry input)
    (reached : Spec.atTime mod (Spec.stickyRcPolicy .bits32) src
      (Spec.start mod entry input.args input.rt) time = .inr next)
    (trace : next.rt.trace = tr.push event)
    (operation : req.name = ``Nat.pow)
    (args : contents h req.args = some [Leaf.give x, Leaf.give y])
    (reply : scalarPrimitives.meaning req h w = .ok v next.rt.heap w' report)
    (hx : x ≤ maxImmediatePayload) (hy : y ≤ maxImmediatePayload) (fits : x ^ y < UInt64.size)
    (limit : base + floorBytes < wordModulus)
    (cursor : a.host.runtime.heap.heapCursor ≤ base + heapBytes h + traceBytes tr) :
    ∃ i a' b' answer, q = [.call i] ∧
      Wasm.TerminatesWith {} decoded i b (.i32 (encNat y) :: .i32 (encNat x) :: tail)
        (fun final vs => final = b' ∧ vs = .i32 answer :: tail) ∧
      RoomStore (translated art.linked rows) (Linker.table before art.linked c ρ)
        (linkedReportFinish art.linked) g init.world (closureDispatch hosted.symbolic)
        (closureDescriptors hosted.symbolic) a' b' ∧
      a'.host.runtime.heap.heapCursor ≤ base + heapBytes next.rt.heap + traceBytes next.rt.trace ∧
      ((x ^ y ≤ maxImmediatePayload ∧ a' = a ∧ b' = b ∧ answer = encNat (x ^ y)) ∨
      (maxImmediatePayload < x ^ y ∧ ∃ t rest addr,
        allocateIn (allocateNatural · (x ^ y)) a.host.runtime.heap.released a.host.runtime.heap =
          .ok (t, rest, addr) ∧ a' = setHeap (clearFailure a) t rest ∧ answer = UInt32.ofNat addr.value)) := by
  obtain ⟨single, rfl⟩ := made
  have sourceAt : art.source.imports[l]? = some row := by rw [← site.imports.same]; exact orig
  obtain ⟨idx, eq, found⟩ :=
    compiled_prepared_external_call_hit_at site.compiled site.imports.base sourceAt key hit single
  obtain ⟨actual, _, _, mem, named, _⟩ := decoded_func_of_callIndex site.bytes found
  obtain ⟨f, member, move⟩ := moved ResidentNatArithmetic.powFunction (by simp) ⟨actual, mem, named⟩
  have power := moved_same_of_still move natPow_invariants.still
  have table : leafTable req.name = some (fn2 Nat.pow) := by
    rw [operation]
    exact NatMulDivOp.leafTable_eq .pow
  have paid := NatAllocation.paid_by_small_run small reached trace table args reply
  have cost := (NatAllocation.source_charge table args reply).1
  change heapBytes next.rt.heap = heapBytes h + NatAllocation.charge (x ^ y) at cost
  obtain ⟨i, call, run⟩ := decoded_word_power (init := init) (tail := tail) site.compiled
    site.bytes site.frontier ⟨f, member, power⟩ rel hx hy fits limit (by omega) paid
  have ieq : idx = i := Option.some.inj (found.symm.trans call)
  subst i
  rw [cost, trace, SpecHeap.traceBytes_push]
  rcases run with ⟨tag, direct⟩ | ⟨large, t, rest, addr, b', alloc, bound, updated, exec⟩
  · exact ⟨idx, a, b, _, eq, direct, rel, by omega, .inl ⟨tag, rfl, rfl, rfl⟩⟩
  · exact ⟨idx, _, b', _, eq, exec, updated, by change t.heapCursor ≤ _; omega,
      .inr ⟨large, t, rest, addr, alloc, rfl, rfl⟩⟩

end FirTalos.Linking.Joint.WordPower
