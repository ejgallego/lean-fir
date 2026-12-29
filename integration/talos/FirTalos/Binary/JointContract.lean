import FirTalos.Binary.ExternalWarmLayout
import FirTalos.Binary.JointClosure

/-!
# The joint contract over the table

This file has a statement and no proof of it. `JointContract` is the goal: each
program whose imports the table covers meets the binary contract.
-/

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
open private applyStep isTailCallStep from Fir.Wasm.Emit.ResidentLinker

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

/-- The goal. `jointContract` in `JointPlacement` proves it for `K = .none`, and
`jointContract_all` in `JointApplication` with closure operations. All premises after `Accepted` are about the
imports of the program, about its cached constants or about the host. None is
about a run. `OracleRel`, `Frugal` and the monotone frontier follow from `E.served`. -/
def JointContract (prims : Primitives) (host : Spec.Module → TargetOracle)
    (E : HelperEntry prims host) (K : ClosureEntry host) : Prop :=
  ∀ {mod : Spec.Module} {entries : Array Name} {entry : Name} {src : Spec.ExternalOracle .bits32}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry),
    Accepted mod entry →
    PrivatePrimitives mod →
    Spec.ExternalOracle.Admissible mod src →
    Interprets mod prims src →
    CoversExternals (fun m n => E.covers m (.declaration n)) mod →
    ImportsCovered (fun m t => E.covers m t ∨ K.covers t) mod entries artifact.artifact.source →
    WarmUnchanged artifact.artifact entries →
    MeetsContract binaryModel artifact src (host mod)

end FirTalos.Linking.Joint
