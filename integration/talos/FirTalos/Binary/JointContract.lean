module

public import FirTalos.Binary.ExternalWarmLayout
public import FirTalos.Binary.JointClosure
public import FirTalos.Binary.ReachServe

/-!
# The joint contract over the table

This file has statements and no proof of them. `JointContract` is the goal: each
program whose calls the table covers meets the binary contract.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking.Joint

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Correctness
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots FirTalos.Binary.ExternalWords
open FirTalos.Binary.ExternalOracleBridge FirTalos.Binary.NonAllocatingCoreContract
open FirTalos.Resident.Reuse Fir.Wasm.Emit Headroom
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)
open Fir.Wasm.Emit.BinaryNames (prepare)
open SourceFailure
open Fir.Wasm.Emit.ResidentLinker (applyStep isTailCallStep)

/-- A function of `before` calls this import. -/
def Called (before source : FwModule) (row : Fir.Wasm.Import) : Prop :=
  ∃ f ∈ before.functions, targetOf source row ∈ FirTalos.Linker.targets f.body

/-- Every import that a function of `before` calls is a core operation, a cache write or a call of the table. -/
def RowsCovered (covers : Spec.Module → CallTarget → Prop) (mod : Spec.Module) (before source : FwModule) : Prop :=
  ∀ i ∈ source.imports, Called before source i → (∃ op, i.key = .runtime op ∧
      ((NonAllocatingOps op ∨ AllocatingOps op) ∨ IsCacheSet op)) ∨
    covers mod (targetOf source i)

/-- The same for the functions that the linker starts with. An import that none of them calls needs no helper: lowering
keeps one for each external declaration, used or not. -/
def ImportsCovered (covers : Spec.Module → CallTarget → Prop) (mod : Spec.Module) (entries : Array Name)
    (source : FwModule) : Prop :=
  ∀ R, CachedExport.route (prepare source) (entries.map Fir.Wasm.Symbol.binaryName) = .ok R →
    RowsCovered covers mod R source

/-- What the table has to know of the external declarations of a program. A declaration that no run can enter is free. -/
structure InScope (scope : Name → Prop) (mod : Spec.Module) (entry : Name) (source : FwModule) : Prop where
  /-- The table covers each external declaration that a run of the entry, or of a constant, can enter. -/
  calls : Reaches scope mod entry
  /-- The linker uses names of one part for its own functions, so no import can have such a name. -/
  names : ∀ n ∈ Renaming.externals source, ¬ Binary.ExternalNames.Flat n

/-- The contract for two hosts that decline every name outside the table. `jointScoped` in `JointPlacement` proves it
for `K = .none`, and `jointScoped_all` in `JointApplication` with closure operations. None of the premises is
about a run. `OracleRel`, `Frugal` and the monotone frontier follow from `E.served`. -/
def JointScoped (prims : Primitives) (host : TableHost)
    (E : HelperEntry prims host) (K : ClosureEntry host) : Prop :=
  ∀ {mod : Spec.Module} {entries : Array Name} {entry : Name} {src : Spec.ExternalOracle .bits32}
    {D : ClosureDescriptorTable}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry),
    Accepted mod entry →
    PrivatePrimitives mod →
    ScopedHost (E.scope mod) mod prims src →
    (∀ D, Declines (E.scope mod) (host D mod)) →
    InScope (E.scope mod) mod entry artifact.artifact.source →
    ImportsCovered (fun m t => E.covers m t ∨ K.covers t) mod entries artifact.artifact.source →
    WarmUnchanged artifact.artifact entries →
    MeetsContract binaryModel artifact src (host D mod)

/-- The goal, for every source host that gives the primitives their meaning. The bytes run without a host, so the
target host is arbitrary. `covers` has the calls with a helper, and `scope` the names among them. -/
def JointContract (prims : Primitives) (scope : Spec.Module → Name → Prop)
    (covers : Spec.Module → CallTarget → Prop) : Prop :=
  ∀ {mod : Spec.Module} {entries : Array Name} {entry : Name} {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry),
    Accepted mod entry →
    PrivatePrimitives mod →
    Spec.ExternalOracle.Admissible mod src →
    Interprets mod prims src →
    InScope (scope mod) mod entry artifact.artifact.source →
    ImportsCovered covers mod entries artifact.artifact.source →
    WarmUnchanged artifact.artifact entries →
    MeetsContract binaryModel artifact src tgt

end FirTalos.Linking.Joint
