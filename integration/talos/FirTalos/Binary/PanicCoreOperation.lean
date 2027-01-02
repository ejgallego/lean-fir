module

public import FirTalos.Binary.PanicCoreRoom
public import FirTalos.Binary.JointGuard
public import FirTalos.Binary.LinkerCall
import all Fir.Wasm.Emit.ResidentPanicReport

/-!
# The reporting import in observing and bounded simulations

A raw host function can be called with arbitrary words. A source panic call
carries the justification for the default and the message. Keep this fact at
the call boundary, as for the idle guard on ordinary operations. The guard
below uses only source execution and the hosted arguments and heap. It
consults neither the linked machine nor its result.

The whole-run proofs in `PanicCoreWhole` recover that justification from
the hosted simulation for bounded runs and prefixes before an explicit trap.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.PanicCoreService

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Primitives Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open Fir.Wasm.Emit.ResidentPanicReport
open FirTalos FirTalos.Concrete FirTalos.HostedSteps FirTalos.Correctness
open FirTalos.Linking FirTalos.Linking.Joint FirTalos.Binary.BinaryModel
open FirTalos.Binary.CompiledTransport FirTalos.Linking.Headroom

abbrev ReportBudget := Array ConcreteExternalEvent → Spec.Runtime .bits32 → Spec.Runtime .bits32 → Prop

def unbounded : ReportBudget := fun _ _ _ => True

/-- Charge the increase in source report bytes against the actual target prefix.
A trace may contain equal events at different positions. Only the byte
increase of the matching dispatch matters, so the proof need not identify
the event's position by its value. -/
def withinRoom (mod : Spec.Module) : ReportBudget := fun trace rt rt' =>
  payloadBytes (trace.filterMap panicObservation) + reportBytes mod rt'.trace ≤
    floorReportBytes + reportBytes mod rt.trace

/-- An actual dispatched source operation on the represented heap and inputs. -/
def ReportArgs (mod : Spec.Module) (tables : ClosureTables)
    (a : Wasm.Store Host) (vs : List Wasm.Value) (budget : ReportBudget := unbounded) : Prop :=
  ∃ (xs : Array (Spec.Value .bits32)) (q : Spec.Request .bits32)
    (src : Spec.ExternalOracle .bits32) (rt rt' : Spec.Runtime .bits32) (v : Spec.Value .bits32)
    (guard : FirTalos.Concrete.CallGuard) (am : AddrMap) (args : List ConcreteValue),
    Spec.Dispatched mod panicFunction.name xs q ∧
    Spec.external src q rt = .ok (rt', v) ∧
    MemRel (Hosting.lists guard) tables rt.heap a.host.runtime.heap am ∧
    TraceRel (SpecValueRel am) args.toArray q.args ∧
    vs = args.map (fun x => physicalOfLane x.toLaneValue) ∧ budget a.host.runtime.trace rt rt'

/-- At a matched dispatch the simulation's trace relation and the next
source checkpoint discharge the bounded-mode part of the guard. -/
theorem ReportArgs.of_small {mod : Spec.Module} {tables : ClosureTables}
    {xs : Array (Spec.Value .bits32)} {q : Spec.Request .bits32}
    {src : Spec.ExternalOracle .bits32} {rt rt' : Spec.Runtime .bits32} {v : Spec.Value .bits32}
    {entry : Name} {input : SourceInput} {k : Nat} {tgt : TargetOracle}
    {a : Wasm.Store Host} {am : AddrMap} {args : List ConcreteValue} {guard : FirTalos.Concrete.CallGuard}
    (sent : Spec.Dispatched mod panicFunction.name xs q)
    (run : Spec.external src q rt = .ok (rt', v))
    (heap : MemRel (Hosting.lists guard) tables rt.heap a.host.runtime.heap am)
    (related : TraceRel (SpecValueRel am) args.toArray q.args)
    (trace : TraceRel Eq (a.host.runtime.trace.filterMap (hostedServices.observe tgt))
      (Simulation.publicObservedTrace mod rt.trace))
    (small : SmallRun mod src entry input)
    {st : Spec.State .bits32}
    (reached : Spec.atTime mod (Spec.stickyRcPolicy .bits32) src
      (Spec.start mod entry input.args input.rt) k = .inr st)
    (next : st.rt = rt') :
    ReportArgs mod tables a (args.map (fun x => physicalOfLane x.toLaneValue)) (withinRoom mod) := by
  refine ⟨xs, q, src, rt, rt', v, guard, am, args, sent, run, heap, related, rfl, ?_⟩
  have sync := panicBytes_le_source trace
  have bound := (small.2 k st reached).2.2
  rw [next] at bound
  unfold withinRoom
  omega

open Classical in
noncomputable def reportFn (mod : Spec.Module) (tables : ClosureTables)
    (f : Wasm.HostFn Host) (budget : ReportBudget := unbounded) : Wasm.HostFn Host :=
  { f with invoke := fun a args =>
      if ReportArgs mod tables a args budget then f.invoke a args
      else .Trap (refused a) "unjustified report" }

def reportSlot (sm : Fir.Wasm.Module) (l : Nat) : Prop :=
  ∃ row, sm.imports[l]? = some row ∧ row.key = .external panicFunction.name

open Classical in
noncomputable def reportEnv (mod : Spec.Module) (sm : Fir.Wasm.Module)
    (env : Wasm.HostEnv Host) (budget : ReportBudget := unbounded) : Wasm.HostEnv Host :=
  { env with funcs := env.funcs.mapIdx fun l f =>
      if reportSlot sm l then reportFn mod (ClosureTables.ofModule sm) f budget else f }

variable {mod : Spec.Module} {sm : Fir.Wasm.Module} {env : Wasm.HostEnv Host}
  {l : Nat} {f : Wasm.HostFn Host}

theorem reportEnv_at (at_ : env.funcs[l]? = some f) (own : reportSlot sm l)
    (budget : ReportBudget := unbounded) :
    (reportEnv mod sm env budget).funcs[l]? = some (reportFn mod (ClosureTables.ofModule sm) f budget) := by
  simp [reportEnv, List.getElem?_mapIdx, at_, own]

theorem reportEnv_other (at_ : env.funcs[l]? = some f) (other : ¬ reportSlot sm l)
    (budget : ReportBudget := unbounded) :
    (reportEnv mod sm env budget).funcs[l]? = some f := by
  simp [reportEnv, List.getElem?_mapIdx, at_, other]

/-- At the corresponding source step the extra guard has no effect. -/
theorem reportEnv_dispatched {xs : Array (Spec.Value .bits32)} {q : Spec.Request .bits32}
    {src : Spec.ExternalOracle .bits32} {rt rt' : Spec.Runtime .bits32} {v : Spec.Value .bits32}
    {a : Wasm.Store Host} {am : AddrMap} {args : List ConcreteValue} {guard : FirTalos.Concrete.CallGuard}
    (at_ : env.funcs[l]? = some f) (own : reportSlot sm l)
    (sent : Spec.Dispatched mod panicFunction.name xs q)
    (run : Spec.external src q rt = .ok (rt', v))
    (heap : MemRel (Hosting.lists guard) (ClosureTables.ofModule sm) rt.heap a.host.runtime.heap am)
    (related : TraceRel (SpecValueRel am) args.toArray q.args) :
    let actual := args.map (fun x => physicalOfLane x.toLaneValue)
    ∃ f', (reportEnv mod sm env).funcs[l]? = some f' ∧ f'.invoke a actual = f.invoke a actual := by
  refine ⟨_, reportEnv_at at_ own, ?_⟩
  exact ite_eq_left (show ReportArgs mod (ClosureTables.ofModule sm) a _ from
    ⟨xs, q, src, rt, rt', v, guard, am, args, sent, run, heap, related, rfl, trivial⟩)

/-- The existing transfer lemmas for guarded hosts apply. -/
theorem reportEnv_refuses {hosted : HostedArtifact} {hosts : FirTalos.Concrete.ResolvedHosts}
    {guard : FirTalos.Concrete.CallGuard}
    (resolved : resolveHostsIn (.lists guard) hosted.symbolic = .ok hosts) :
    Refuses hosted.adapted.wasmModule (reportEnv mod hosted.symbolic hosts.env) hosts.env := by
  intro i imp imported
  obtain ⟨_, hf, _, at_, _⟩ :=
    resolved_refuses (hosted := hosted) (fun _ _ _ ok => ok) resolved resolved i imp imported
  by_cases own : reportSlot hosted.symbolic i
  · refine ⟨_, hf, reportEnv_at at_ own, at_, fun a args => ?_⟩
    by_cases ok : ReportArgs mod (ClosureTables.ofModule hosted.symbolic) a args
    · exact .inl (ite_eq_left ok)
    · exact .inr ⟨_, ite_eq_right ok⟩
  · exact ⟨_, hf, reportEnv_other at_ own, at_, fun _ _ => .inl rfl⟩

/-- Replaying one justified report suffices for arbitrary caller stacks.
The caller can keep extra invariants stable under the proved frame. -/
private theorem report_operation {mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts}
    (site : Site mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts)
    {l j : Nat} {row : Fir.Wasm.Import} {code : Wasm.Program}
    (slot : hosted.symbolic.imports[l]? = some row)
    (key : row.key = .external panicFunction.name)
    (hit : (Linker.table before art.linked c ρ).code j l code)
    {hf : Wasm.HostFn Host} {env : Wasm.HostEnv Host} {budget : ReportBudget}
    (imported : hosted.adapted.wasmModule.imports[l]? = some (importDecl row))
    (selected : env.funcs[l]? = some hf)
    {V : Type} {tgt : TargetOracle} {count count' : Nat}
    {B : Wasm.Store Host → Wasm.Store Unit → Prop}
    {ends : Wasm.Store Host → Prop} (refusal : ∀ a, ¬ ends (refused a))
    (step : ∀ {a b args}, B a b → a.host.externals = hostedServices.externals tgt →
      ReportArgs mod (ClosureTables.ofModule hosted.symbolic) a args budget →
      ∀ tail : List Wasm.Value, ∃ idx w a' b',
        code = [.call idx] ∧ hf.invoke a args = .Return [w] a' ∧
        Wasm.TerminatesWith {} (translated art.linked rows) idx b (args.reverse ++ tail)
          (fun final out => final = b' ∧ out = w :: tail) ∧ B a' b' ∧ ReportFrame a a' b b')
    {I : Wasm.Store Host → Wasm.Store Unit → Prop}
    (keeps : ∀ {a a' b b'}, I a b → ReportFrame a a' b b' → I a' b')
    {view : Wasm.Store Unit → V} {full : Wasm.Store Unit → Prop} {z : FirTalos.Linking.Shape} :
    let n := translated art.linked rows
    let R := Sized B count count'
    Operation hosted.adapted.wasmModule n (reportEnv mod hosted.symbolic env budget)
      (fun a b => Pinned (hostedServices.externals tgt) R a b ∧ I a b)
      view full ends z l code := by
  intro n R
  obtain ⟨i, rfl, ⟨installed⟩⟩ := installation_of_hit site slot key hit
  have one : (importDecl row).results.length = 1 := by
    have mem : row ∈ art.source.imports := by
      rw [← site.imports.same]
      exact Array.mem_of_getElem? slot
    simp only [importDecl, signature_of_compiled site.compiled mem key]
    simp [Fir.Wasm.Function.signature, Fir.Wasm.Emit.ResidentPanicReport.panicFunction,
      Fir.Wasm.Emit.ResidentPanicReport.panicFunctionFor]
  have guarded := reportEnv_at (mod := mod) (sm := hosted.symbolic) selected ⟨row, slot, key⟩ budget
  let S := fun a b => Pinned (hostedServices.externals tgt) R a b ∧ I a b
  have replay {a b args} (rel : S a b)
      (ok : ReportArgs mod (ClosureTables.ofModule hosted.symbolic) a args budget) (tail : List Wasm.Value) :
      ∃ vs a', hf.invoke a args = .Return vs a' ∧
        Wasm.TerminatesWith {} n i b (args.reverse ++ tail)
          (fun b' out => out = vs.take (importDecl row).results.length ++ tail ∧ S a' b') := by
    obtain ⟨idx, w, a', b', eq, invoked, ran, after, frame⟩ := step rel.1.1.rel rel.1.2 ok tail
    cases eq
    obtain ⟨N, all⟩ := ran
    refine ⟨_, _, invoked, N, fun k le => ?_⟩
    obtain ⟨out, final, ran', rfl, rfl⟩ := all k le
    refine ⟨_, _, ran', ?_, ⟨⟨after, ?_, ?_⟩, frame.pinned.trans rel.1.2⟩, keeps rel.2 frame⟩
    · rw [one]; rfl
    · rw [frame.program]; exact rel.1.1.size
    · rw [frame.linked]; exact rel.1.1.size'
  refine operation_helper installed.closed (translated_emitted site.bytes) installed.found
    imported guarded ?_ ?_
  · intro a a' b args vs tail rel invoke
    simp only [reportFn] at invoke
    split at invoke
    · next ok =>
      obtain ⟨_, _, returned, ran⟩ := replay rel ok tail
      cases returned.symm.trans invoke
      exact .inl ran
    · cases invoke
  · intro a a' b args tail msg rel invoke ended
    simp only [reportFn] at invoke
    split at invoke
    · next ok =>
      obtain ⟨_, _, returned, _⟩ := replay rel ok tail
      cases returned.symm.trans invoke
    · cases invoke
      exact absurd ended (refusal a)

/-- The reporting row of the observing half of `OperationsAt`, for modules
with or without closure cells. The extra source guard occurs only at
reporting imports. The operation includes the case of a full descriptor. -/
theorem operation_of_hit {mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts}
    (site : Site mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts)
    {l j : Nat} {row : Fir.Wasm.Import} {code : Wasm.Program}
    (slot : hosted.symbolic.imports[l]? = some row)
    (key : row.key = .external panicFunction.name)
    (hit : (Linker.table before art.linked c ρ).code j l code)
    {host : TableHost} (K : ClosureEntry host) (cells : Option (Nat × Nat))
    {V : Type} {tgt : TargetOracle} {world0 count count' : Nat}
    {view : Wasm.Store Unit → V} {full : Wasm.Store Unit → Prop} :
    let n := translated art.linked rows
    let T := Linker.table before art.linked c ρ
    let R := Sized (HostedStoreRel n T (linkedReportFinish art.linked) g world0
      hosted.symbolic.closureDispatch hosted.symbolic.closureDescriptors
      (ReportImage n (hostedServices.observe tgt))) count count'
    Operation hosted.adapted.wasmModule n
      (appEnv (Ordinary K art hosted) (reportEnv mod hosted.symbolic hosts.env) cells)
      (fun a b => Pinned (hostedServices.externals tgt) R a b ∧ JointAppState K art.linked T g cells a b)
      view full HostedExhausted (T.shape j) l code := by
  intro n T R
  let Base := (HostedStoreRel n T (linkedReportFinish art.linked) g world0
      hosted.symbolic.closureDispatch hosted.symbolic.closureDescriptors
      (ReportImage n (hostedServices.observe tgt)))
  have imported : hosted.adapted.wasmModule.imports[l]? = some (importDecl row) := by
    rw [(Linker.rows hosted.adaptedFromSource).imports, List.getElem?_map, Array.getElem?_toList, slot]
    rfl
  obtain ⟨_, _, hf, _, _, _, at_, _⟩ := resolveHostsIn_external_at site.resolved slot key
  have selected : hosts.env.funcs[l]? = some hf.function := by
    simp [FirTalos.Concrete.ResolvedHosts.env, at_]
  have step {a b args} (rel : Base a b) (impl : a.host.externals = hostedServices.externals tgt)
      (ok : ReportArgs mod (ClosureTables.ofModule hosted.symbolic) a args unbounded)
      (tail : List Wasm.Value) :
      ∃ idx w a' b', code = [.call idx] ∧ hf.function.invoke a args = .Return [w] a' ∧
        Wasm.TerminatesWith {} n idx b (args.reverse ++ tail)
          (fun final out => final = b' ∧ out = w :: tail) ∧ Base a' b' ∧ ReportFrame a a' b b' := by
    obtain ⟨xs, q, src, rt, rt', v, guard, am, actual, sent, run, heap, related, rfl, _⟩ := ok
    obtain ⟨idx, f, word, a', b', _, _, _, eq, atHost, invoked, ran, after, frame, _⟩ :=
      linked_report_of_hit site slot key hit sent run impl heap related rel tail
    cases Option.some.inj (selected.symm.trans atHost)
    exact ⟨idx, _, a', b', eq, invoked, ran, after, frame⟩
  obtain _ | ⟨obj, rem⟩ := cells
  · exact report_operation site slot key hit imported selected hostedExhausted_not_refused step (I := fun _ _ => True) (fun _ _ => trivial)
  have ordinary : Ordinary K art hosted l := by
    intro row' at' own
    cases Option.some.inj (slot.symm.trans at')
    obtain ⟨op, eq, _⟩ := K.runtime own
    simp [targetOf, key] at eq
  have guarded := reportEnv_at (mod := mod) (sm := hosted.symbolic) selected ⟨row, slot, key⟩
  refine Operation.ofIdle (idleCalls hostedExhausted_not_refused imported guarded ordinary)
    (fun h => K.busy h.2) ?_
  refine report_operation site slot key hit imported selected hostedExhausted_not_refused step (I := Idle T g obj rem) ?_
  intro a a' b b' idle frame
  exact idle.next frame.remaining frame.program (by rw [frame.linked]) (fun _ _ => by rw [frame.linked])

/-- The reporting row in bounded mode. Only a source step with a charged
successor can pass the guard. -/
theorem room_operation_of_hit {mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts}
    (site : Site mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts)
    {l j : Nat} {row : Fir.Wasm.Import} {code : Wasm.Program}
    (slot : hosted.symbolic.imports[l]? = some row)
    (key : row.key = .external panicFunction.name)
    (hit : (Linker.table before art.linked c ρ).code j l code)
    {host : TableHost} (K : ClosureEntry host) (cells : Option (Nat × Nat))
    {V : Type} {tgt : TargetOracle} {world0 count count' : Nat}
    {view : Wasm.Store Unit → V} {full : Wasm.Store Unit → Prop} :
    let n := translated art.linked rows
    let T := Linker.table before art.linked c ρ
    let R := Sized (RoomStore n T (linkedReportFinish art.linked) g world0
      hosted.symbolic.closureDispatch hosted.symbolic.closureDescriptors) count count'
    Operation hosted.adapted.wasmModule n
      (appEnv (Ordinary K art hosted) (reportEnv mod hosted.symbolic (boundedEnv hosts.env) (withinRoom mod)) cells)
      (fun a b => Pinned (hostedServices.externals tgt) R a b ∧ JointAppState K art.linked T g cells a b)
      view full (fun _ => False) (T.shape j) l code := by
  intro n T R
  let Base := (RoomStore n T (linkedReportFinish art.linked) g world0
      hosted.symbolic.closureDispatch hosted.symbolic.closureDescriptors)
  have imported : hosted.adapted.wasmModule.imports[l]? = some (importDecl row) := by
    rw [(Linker.rows hosted.adaptedFromSource).imports, List.getElem?_map, Array.getElem?_toList, slot]
    rfl
  obtain ⟨_, _, hf, _, _, _, at_, _⟩ := resolveHostsIn_external_at site.resolved slot key
  have selected : hosts.env.funcs[l]? = some hf.function := by
    simp [FirTalos.Concrete.ResolvedHosts.env, at_]
  have step {a b args} (rel : Base a b) (impl : a.host.externals = hostedServices.externals tgt)
      (ok : ReportArgs mod (ClosureTables.ofModule hosted.symbolic) a args (withinRoom mod))
      (tail : List Wasm.Value) :
      ∃ idx w a' b', code = [.call idx] ∧ (boundedFn hf.function).invoke a args = .Return [w] a' ∧
        Wasm.TerminatesWith {} n idx b (args.reverse ++ tail)
          (fun final out => final = b' ∧ out = w :: tail) ∧ Base a' b' ∧ ReportFrame a a' b b' := by
    obtain ⟨xs, q, src, rt, rt', v, guard, am, actual, sent, run, heap, related, rfl, charge⟩ := ok
    obtain ⟨idx, f, word, a', b', _, _, _, eq, atHost, invoked, ran, after, _, frame, _⟩ :=
      linked_room_of_charge site slot key hit sent run impl heap related charge rel tail
    cases Option.some.inj (selected.symm.trans atHost)
    exact ⟨idx, _, a', b', eq, boundedFn_return.mpr ⟨invoked, after.1.store.lists.fits⟩, ran, after, frame⟩
  obtain _ | ⟨obj, rem⟩ := cells
  · exact report_operation site slot key hit imported (boundedEnv_at selected) (fun _ h => h) step (I := fun _ _ => True) (fun _ _ => trivial)
  have ordinary : Ordinary K art hosted l := by
    intro row' at' own
    cases Option.some.inj (slot.symm.trans at')
    obtain ⟨op, eq, _⟩ := K.runtime own
    simp [targetOf, key] at eq
  have guarded := reportEnv_at (mod := mod) (sm := hosted.symbolic) (boundedEnv_at selected) ⟨row, slot, key⟩ (withinRoom mod)
  refine Operation.ofIdle (idleCalls (fun _ h => h) imported guarded ordinary)
    (fun h => K.busy h.2) ?_
  refine report_operation site slot key hit imported (boundedEnv_at selected) (fun _ h => h) step (I := Idle T g obj rem) ?_
  intro a a' b b' idle frame
  exact idle.next frame.remaining frame.program (by rw [frame.linked]) (fun _ _ => by rw [frame.linked])

/-- Resolving a call examines just the host function at its slot. -/
private theorem same_row {m n : Wasm.Module} {first second : Wasm.HostEnv Host}
    {R : Wasm.Store Host → Wasm.Store Unit → Prop} {V : Type} {view : Wasm.Store Unit → V}
    {full : Wasm.Store Unit → Prop} {ends : Wasm.Store Host → Prop}
    {z : FirTalos.Linking.Shape} {k : Nat} {code : Wasm.Program}
    {imp : Wasm.ImportDecl} (imported : m.imports[k]? = some imp)
    (eq : second.funcs[k]? = first.funcs[k]?)
    (op : Operation m n first R view full ends z k code) :
    Operation m n second R view full ends z k code := by
  have same (fuel : Nat) (a : Wasm.Store Host) (ls : Wasm.Locals) :
      Wasm.execOne fuel m a ls (.call k) second = Wasm.execOne fuel m a ls (.call k) first := by
    cases fuel with
    | zero => simp [Wasm.execOne.eq_def]
    | succ fuel =>
      rw [ExecSteps.execOne_call_eq, ExecSteps.execOne_call_eq]
      simp only [Wasm.run, imported, eq]
  exact ⟨fun rel more ran => op.returns rel more ((same _ _ _).symm.trans ran),
    fun rel more ran => op.traps rel more ((same _ _ _).symm.trans ran)⟩

/-- Assemble the observing simulation from the other imports alone. Their
proofs still use the original host. All reporting rows, including repeated
uses at different call sites, are supplied by `operation_of_hit`. -/
theorem observing_operations {mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts}
    (site : Site mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts)
    {host : TableHost} (K : ClosureEntry host) (cells : Option (Nat × Nat))
    {V : Type} {tgt : TargetOracle} {world0 count count' : Nat}
    {view : Wasm.Store Unit → V} {full : Wasm.Store Unit → Prop} :
    let n := translated art.linked rows
    let T := Linker.table before art.linked c ρ
    let R := Sized (HostedStoreRel n T (linkedReportFinish art.linked) g world0
      hosted.symbolic.closureDispatch hosted.symbolic.closureDescriptors
      (ReportImage n (hostedServices.observe tgt))) count count'
    (∀ j l imp code, T.code j l code → hosted.adapted.wasmModule.imports[l]? = some imp →
      ¬ reportSlot hosted.symbolic l →
      Operation hosted.adapted.wasmModule n (appEnv (Ordinary K art hosted) hosts.env cells)
        (fun a b => Pinned (hostedServices.externals tgt) R a b ∧ JointAppState K art.linked T g cells a b)
        view full HostedExhausted (T.shape j) l code) →
    OperationsAt K before art hosted c ρ rows g cells (reportEnv mod hosted.symbolic hosts.env)
      tgt R view full HostedExhausted := by
  intro n T R other j l imp code hit imported
  by_cases own : reportSlot hosted.symbolic l
  · obtain ⟨row, slot, key⟩ := own
    exact operation_of_hit site slot key hit K cells
  · refine same_row imported ?_ (other j l imp code hit imported own)
    cases cells <;> simp [appEnv, idleEnv, reportEnv, List.getElem?_mapIdx, own]
    rfl

/-- Assemble the bounded operations from the non-reporting rows. -/
theorem room_operations {mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts}
    (site : Site mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts)
    {host : TableHost} (K : ClosureEntry host) (cells : Option (Nat × Nat))
    {V : Type} {tgt : TargetOracle} {world0 count count' : Nat}
    {view : Wasm.Store Unit → V} {full : Wasm.Store Unit → Prop} :
    let n := translated art.linked rows
    let T := Linker.table before art.linked c ρ
    let R := Sized (RoomStore n T (linkedReportFinish art.linked) g world0
      hosted.symbolic.closureDispatch hosted.symbolic.closureDescriptors) count count'
    (∀ j l imp code, T.code j l code → hosted.adapted.wasmModule.imports[l]? = some imp →
      ¬ reportSlot hosted.symbolic l →
      Operation hosted.adapted.wasmModule n (appEnv (Ordinary K art hosted) (boundedEnv hosts.env) cells)
        (fun a b => Pinned (hostedServices.externals tgt) R a b ∧ JointAppState K art.linked T g cells a b)
        view full (fun _ => False) (T.shape j) l code) →
    OperationsAt K before art hosted c ρ rows g cells (reportEnv mod hosted.symbolic (boundedEnv hosts.env) (withinRoom mod))
      tgt R view full (fun _ => False) := by
  intro n T R other j l imp code hit imported
  by_cases own : reportSlot hosted.symbolic l
  · obtain ⟨row, slot, key⟩ := own
    exact room_operation_of_hit site slot key hit K cells
  · refine same_row imported ?_ (other j l imp code hit imported own)
    cases cells <;> simp [appEnv, idleEnv, reportEnv, List.getElem?_mapIdx, own]
    rfl

end FirTalos.Binary.PanicCoreService
