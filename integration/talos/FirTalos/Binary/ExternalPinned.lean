module

public import FirTalos.Binary.RuntimeHeadroom
public import FirTalos.Binary.RuntimeDecrementBridge

/-!
# Fixing the external implementation at a binary call

The local reading, writing and allocating rules have no use for the
external oracle. The simulation of an external operation needs the actual
implementation from the start of the instance. Carry it as an invariant of
the operation relation, leaving the three local rules unchanged.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking

open Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Compiler Fir.Compiler.Contract
open Fir.Compiler.Primitives FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps
open FirTalos.HostedTrace FirTalos.GenericTargetMachine FirTalos.Binary.Endless
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Resident.Reuse

open Fir.Wasm.Emit.BinaryNames (prepare)

def Pinned (E : ConcreteExternalImpl) (R : Store Host → Store Unit → Prop)
    (a : Store Host) (b : Store Unit) : Prop :=
  R a b ∧ a.host.externals = E

def PinnedResidentOperations (art : BinaryArtifact) (hosted : HostedArtifact)
    (code : Linker.Code) (ρ : Nat → Nat) (rows : List Wasm.Function)
    (hosts : FirTalos.Concrete.ResolvedHosts) (tgt : TargetOracle) (init : TargetInit) : Prop :=
    let n := translated art.linked rows
    let m := hosted.adapted.wasmModule
    let T := Linker.table (prepare art.source) art.linked code ρ
    let start := linkedReportFinish art.linked
    let R := fun g => HostedStoreRel n T start g init.world (closureDispatch hosted.symbolic)
      (closureDescriptors hosted.symbolic) (ReportImage n (hostedServices.observe tgt))
    ∀ g, Linker.HeapStart art.linked g →
      Reading (R g) HostedExhausted start g →
      Writing (R g) HostedExhausted start g →
      Allocating n (R g) (shows (observer n [] init)) (ReadableMarked n g) HostedExhausted start g →
      ∀ j l imp q, T.code j l q → m.imports[l]? = some imp →
        Operation m n hosts.env (Pinned (hostedServices.externals tgt) (R g))
          (shows (observer n [] init)) (ReadableMarked n g)
          HostedExhausted (T.shape j) l q

namespace Headroom

def PinnedRoomOperations (art : BinaryArtifact) (hosted : HostedArtifact)
    (code : Linker.Code) (ρ : Nat → Nat) (rows : List Wasm.Function)
    (hosts : FirTalos.Concrete.ResolvedHosts) (tgt : TargetOracle) (init : TargetInit) : Prop :=
    let n := translated art.linked rows
    let m := hosted.adapted.wasmModule
    let T := Linker.table (prepare art.source) art.linked code ρ
    let start := linkedReportFinish art.linked
    let R := fun g => RoomStore n T start g init.world (closureDispatch hosted.symbolic)
      (closureDescriptors hosted.symbolic)
    ∀ g, Linker.HeapStart art.linked g →
      Reading (R g) (fun _ => False) start g →
      Writing (R g) (fun _ => False) start g →
      Allocating n (R g) (shows (observer n [] init)) (fun _ => True) (fun _ => False) start g →
      ∀ j l imp q, T.code j l q → m.imports[l]? = some imp →
        Operation m n (boundedEnv hosts.env) (Pinned (hostedServices.externals tgt) (R g))
          (shows (observer n [] init))
          (fun _ => False) (fun _ => False) (T.shape j) l q

end Headroom

open FirTalos.ExecSteps

private theorem resolved_external_return {source : Fir.Wasm.Module} {reuse : Hosting}
    {hosts : FirTalos.Concrete.ResolvedHosts} {srcImp : Fir.Wasm.Import} {imp : ImportDecl}
    {m : Wasm.Module} {k fuel : Nat} {a a' : Store Host} {s s' : Locals}
    (resolved : resolveHostsIn reuse source = .ok hosts)
    (srcAt : source.imports[k]? = some srcImp) (impAt : m.imports[k]? = some imp)
    (run : execOne fuel m a s (.call k) hosts.env = .Fallthrough a' s') :
    a'.host.externals = a.host.externals := by
  cases fuel with
  | zero => simp [execOne.eq_def] at run
  | succ fuel =>
    rw [execOne_call_eq] at run
    cases found : hosts.env.funcs[k]? with
    | none => simp [Wasm.run, impAt, found] at run
    | some h =>
      simp only [Wasm.run, impAt, found] at run
      cases ret : h.invoke a (s.values.take imp.params.length).reverse with
      | Return vs out =>
        rw [ret] at run
        cases run
        exact (Binary.RuntimeDecrementBridge.resolved_clears_in resolved srcAt found ret).2
      | Trap st msg => rw [ret] at run; cases run
      | Throw st tag values => rw [ret] at run; cases run

/-- Resolution fixes the implementation on every successful import return,
including calls through the strict runtime guards. -/
theorem Operation.pin {V : Type} {source : Fir.Wasm.Module} {reuse : Hosting}
    {hosts : FirTalos.Concrete.ResolvedHosts} {srcImp : Fir.Wasm.Import} {imp : ImportDecl}
    {m n : Wasm.Module} {E : ConcreteExternalImpl} {R : Store Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop} {ends : Store Host → Prop}
    {z : Shape} {k : Nat} {q : Program}
    (resolved : resolveHostsIn reuse source = .ok hosts)
    (srcAt : source.imports[k]? = some srcImp) (impAt : m.imports[k]? = some imp)
    (op : Operation m n hosts.env R view full ends z k q) :
    Operation m n hosts.env (Pinned E R) view full ends z k q where
  returns {a a' b s s' t fuel} rel more run := by
    rcases op.returns rel.1 more run with ⟨b', t', related, after, steps⟩ | full
    · refine .inl ⟨b', t', ⟨related, ?_⟩, after, steps⟩
      exact (resolved_external_return resolved srcAt impAt run).trans rel.2
    · exact .inr full
  traps rel more run endAt := op.traps rel.1 more run endAt

/-- The cursor guard only removes returns, so the same invariant holds. -/
theorem Operation.pin_bounded {V : Type} {source : Fir.Wasm.Module} {reuse : Hosting}
    {hosts : FirTalos.Concrete.ResolvedHosts} {srcImp : Fir.Wasm.Import} {imp : ImportDecl}
    {m n : Wasm.Module} {E : ConcreteExternalImpl} {R : Store Host → Store Unit → Prop}
    {view : Store Unit → V}
    {z : Shape} {k : Nat} {q : Program}
    (resolved : resolveHostsIn reuse source = .ok hosts)
    (srcAt : source.imports[k]? = some srcImp) (impAt : m.imports[k]? = some imp)
    (op : Operation m n (Headroom.boundedEnv hosts.env) R view (fun _ => False) (fun _ => False) z k q) :
    Operation m n (Headroom.boundedEnv hosts.env) (Pinned E R) view
      (fun _ => False) (fun _ => False) z k q where
  returns rel more run := by
    rcases op.returns rel.1 more run with ⟨b', t', related, after, steps⟩ | full
    · have ret := ((Headroom.call_iff impAt).mp run).1
      exact .inl ⟨b', t', ⟨related, (resolved_external_return resolved srcAt impAt ret).trans rel.2⟩,
        after, steps⟩
    · exact .inr full
  traps _ _ _ impossible := impossible.elim

end FirTalos.Linking
