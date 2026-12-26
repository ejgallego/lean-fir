import FirTalos.HostedClosureAdapters
import FirTalos.HostedClosureDispatch

/-!
# Dispatch of a related indirect application

Every matcher reached on the path to the decoded closure calls its actual
host import. The final store contains the transfer snapshot, and the
pending labels hold the real caller continuation.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace

variable {source : Fir.Wasm.Module} {ctx : Fir.Wasm.Context} {fn : Fir.Wasm.Function}
  {labels : LabelContext} {d : LCNF.LetDecl .impure} {x : FVarId} {raw : Array Spec.Arg}
  {tail : Spec.Code} {sc : Spec.Scope .bits32} {rt : Spec.Runtime .bits32}
  {saved : List (Spec.Frame .bits32)} {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32}
  {policy : Spec.ExclusivityPolicy .bits32} {pending next : Spec.State .bits32}
  {seed m : AddrMap} {stack : List Wasm.Value} {outer : Wasm.Program}
  {frames : List StructuredWasmFrame} {before : StructuredWasmState Host}
  {E : Type} {view : Array ConcreteExternalEvent → Array E} {event : E → Observed → Prop}
  {table : ClosureTables} {code : List Fir.Wasm.Instruction} {program : Wasm.Program}
  {site : ClosureSite table seed ctx source fn labels stack outer frames
    sc d tail x raw rt saved pending before}
  {kinds : Array AbiKind}


variable {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
  {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
  {start : StructuredWasmState Host} {time : Nat} {spell : Name → String}

def ClosureTransfer.afterMatch (t : ClosureTransfer site mod next) : Wasm.Store Host :=
  let s := replaceHeap before.store t.mem
  {s with host := {s.host with closureApplication? := some ⟨site.ptr,t.f,t.arity,t.ks,t.lanes⟩}}

def ClosureSite.branchFrames (site : ClosureSite table seed ctx source fn labels stack outer frames
    sc d tail x raw rt saved pending before) (depth : Nat) : List StructuredWasmFrame :=
  List.replicate depth (.label 0 stack []) ++
    .label 0 stack (.localGet site.dest :: .localSet site.dest :: (site.last ++ outer)) :: frames

theorem ClosureTransfer.dispatch (t : ClosureTransfer site mod next)
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (dispatchEq : before.store.host.closureDispatch = table.dispatch)
    (descriptors : before.store.host.closureDescriptors = table.descriptors)
    (clean : before.store.host.failure? = none)
    {body : List Fir.Wasm.Instruction}
    (chosen : ∃ pre post, site.branches = pre ++
      ([.localGet x,.call (.runtime (.closureMatches t.f t.arity t.fixed.size))],body) :: post ∧
      ∀ b ∈ pre, b.1 ≠ [.localGet x,.call (.runtime (.closureMatches t.f t.arity t.fixed.size))])
    (reached : atTime (returnMachine cache trap target.wasmModule hosts.env) start time =
      .inr before) :
    ∃ depth program, instructions source fn labels body = .ok program ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env) start
        (time + 3 * (depth + 1)) = .inr ⟨t.afterMatch,.running site.ls program,
          site.branchFrames depth⟩ := by
  obtain ⟨pre,row,post,layout,miss,f,a,k,emitted⟩ := t.selectedRows adapted resolved chosen
  have built := site.adaptedBranches
  rw [layout] at built
  have clear : clearFailure before.store = before.store := by
    unfold clearFailure
    rw [← clean]
  have atChain := site.atChain reached
  have aligned : {site.ls with values := stack} = site.ls :=
    congrArg (fun vs => {site.ls with values := vs}) site.stackEq.symm
  let suffix : Wasm.Program := .localGet site.dest :: .localSet site.dest :: (site.last ++ outer)
  have initial : atTime (returnMachine cache trap target.wasmModule hosts.env) start time =
      .inr ⟨before.store,.running {site.ls with values := stack} (site.chain ++ suffix),frames⟩ := by
    rw [aligned]
    exact atChain
  have run := closureCandidateRows_selected_atTime
    (locals := site.ls) (tail := stack) (postSelectedSuffix := suffix)
    _ pre row post rfl dispatchEq descriptors clear rfl t.decoded t.taken
    adapted resolved site.located built miss f a k hostedAtomic (fun s => s.host.runtime.trace)
    (readReturn cache) (classifyHeapTrap (viewEvents id) trap) rfl site.physical initial
  refine ⟨pre.length,_,emitted,?_⟩
  rw [aligned] at run
  simpa only [closureCandidateWithTransfer,f.symm,a.symm,k.symm,beq_self_eq_true,
    Bool.and_self,↓reduceIte,afterMatch,ClosureSite.branchFrames,suffix] using run

/-- A projection after the match is justified by the application that the match has recorded. The source heap is the
one after the transfer, where the closure may be gone. -/
theorem ClosureTransfer.projFine (t : ClosureTransfer site mod next) {i : Nat} {kind : AbiKind} {lane : LaneValue}
    (read : ClosureApplication.project ⟨site.ptr,t.f,t.arity,t.ks,t.lanes⟩ site.ptr t.f t.arity t.fixed.size
      i kind = .ok lane) :
    Fine table t.heap site.am t.afterMatch [objectArg site.ptr] (.closureProj t.f t.arity t.fixed.size i kind) :=
  ⟨_,t.fixed,lane,rfl,rfl,t.captures,read⟩

/-- A successful source return rules out both dispatch to a callee and
over-application, without an extra assumption about the arity. -/
theorem ClosureTransfer.less_of_ret (t : ClosureTransfer site mod next)
    {v : Spec.Value .bits32} (returned : next.control = .ret v) :
    t.fixed.size + site.args.size < t.arity := by
  rw [t.outcome] at returned
  simp only [Array.size_append] at returned
  split at returned
  · assumption
  · contradiction

/-- Saturation dispatches to the callee without pushing the extra
application frame that would carry surplus arguments. -/
theorem ClosureTransfer.full_of_call (t : ClosureTransfer site mod next)
    {f : Name} {args : Array (Spec.Value .bits32)} (called : next.control = .call f args)
    (same : next.frames.length = pending.frames.length) :
    t.fixed.size + site.args.size = t.arity := by
  have out := t.outcome
  simp only [Array.size_append] at out
  split at out
  · rw [out] at called
    contradiction
  · rw [out] at same
    dsimp only at same
    split at same <;> simp at same
    omega

end FirTalos.HostedSteps
