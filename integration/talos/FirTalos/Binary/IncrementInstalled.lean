module

public import FirTalos.Binary.IncrementPlaced
public import FirTalos.Binary.HostedIncrement
public import FirTalos.Binary.ReleaseInstalled
import all Fir.Wasm.Emit.ResidentReferenceCount

/-!
# The increment in every compiled binary

`operation_increment_placed` gives the increment in the form in which the linking theorem asks for it, for every program that
compiles to a module without imports.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking
open FirTalos.Binary
open Lean Wasm Fir.Wasm.Concrete FirTalos.Concrete FirTalos.HostedSteps
open Fir.Compiler.Contract (BinaryArtifact compileBinaryArtifact)
open Fir.Wasm.Emit.ResidentReferenceCount (incrementFunction)
open FirTalos.Binary.HelperStays (Resolved IsIncrement)
open FirTalos.Linker (regl reglOne)
open private incrementBody persistentBody liveHeapBody alignedHeapBody equalsConst
  from Fir.Wasm.Emit.ResidentReferenceCount
open Fir.Wasm.Emit.ResidentReferenceCount (checkedImmediateBody heapBody)

/-- The helper uses no global. -/
theorem increment_still {ordinal amount : Nat} {check : Bool} {f : Fir.Wasm.Function} (made : incrementFunction ordinal amount check = .ok f)
    (ρ : Nat → Nat) : regl ρ f.body = f.body := by
  cases made
  by_cases small : amount ≤ 2147483647 <;> cases check <;>
    simp [checkedImmediateBody, heapBody, alignedHeapBody, liveHeapBody, persistentBody, incrementBody, equalsConst, small, regl, reglOne]

/-- **The increment of every compiled binary.** Of the module nothing is left to show. -/
theorem operation_increment_placed {art : BinaryArtifact} {rs : List Function} {decoded : Wasm.Module}
    (d : FirTalos.Binary.CompiledDecode.Decoded art.linked art.bytes rs decoded)
    {s : Fir.Wasm.Module} {c : FirTalos.Linker.Code} {ρ : Nat → Nat} (resolved : Resolved HelperStays.Increments IsIncrement art.linked c ρ)
    {V : Type} {m : Wasm.Module} {env : HostEnv Host} {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store Host → Prop} {z : Shape} {j k start g amount : Nat} {imp : ImportDecl} {check : Bool}
    {q : Wasm.Program} (writing : Writing R ends start g)
    (target : FirTalos.callIndex? s (.runtime (.inc amount check)) = some k)
    (hit : (FirTalos.Linker.table s art.linked c ρ).code j k q)
    (imported : m.imports[k]? = some imp)
    (host : env.funcs[k]? = some (CallGuard.strict.wrap (.inc amount check) (incrementFn amount check))) :
    Operation m (FirTalos.Binary.CompiledTransport.translated art.linked rs) env R view full ends z k q := by
  have r := decoded_rows d
  obtain ⟨i, f, e, rfl, ⟨ordinal, _, _, eq, made, _⟩, found, moved⟩ :=
    operation_hit r d.closed resolved ⟨amount, check, rfl⟩ (by rintro _ _ ⟨_, _, _, _, _, call⟩; exact call) target hit
  cases eq
  obtain ⟨gf, here, adapted⟩ := r.row i e found
  have empty : (FirTalos.Binary.CompiledTransport.translated art.linked rs).imports = [] := by rw [r.imports, d.closed]; rfl
  exact operation_increment_copy writing empty (FirTalos.Binary.BinaryModel.translated_emitted d) made
    ⟨moved.name, moved.params, moved.results, moved.locals, moved.body.trans (increment_still made ρ)⟩ adapted here imported host

end FirTalos.Linking
