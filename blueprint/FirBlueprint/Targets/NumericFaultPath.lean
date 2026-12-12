import FirBlueprint.Targets.NumericBodyDepth

/-! A finite prefix of flat steps transports a residual host trap to the raw interpreter. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.ExternalSite

open FirBlueprint.Targets.NumericBody FirBlueprint.Targets.Rooted

namespace FirBlueprint.Targets.NumericFault

variable {ctx : Fir.Wasm.Context} {program : Fir.LeanIR.ImpureProgram}
  {name : Name} {xs : Array (LCNF.Arg .impure)} {callee : LCNF.Decl .impure}
  {decl : LCNF.LetDecl .impure} {code tail : LCNF.Code .impure}
  {s t : MachineState} {impl : ExternalImpl} {obs : Observation} {v : Value}
  {rt : RuntimeState} {env : Env} {id : FVarId} {n : Nat}
  {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
  {hosts : ResolvedHosts} {after : RuntimeState}
  {st last : Wasm.Store Host} {w : RefinementWitness} {ls : Wasm.Locals}
  {m : Wasm.Module} {host : Wasm.HostEnv Host} {msg : String}
  {p q : StructuredWasmState Host} {reserve : Nat}

def Flat (m : Wasm.Module) (p : StructuredWasmState Host) : Prop :=
  p.frames = [] ∧ match p.control with
  | .running _ tape => tape.all (simple m) = true
  | _ => True

def Traps (m : Wasm.Module) (host : Wasm.HostEnv Host) (last : Wasm.Store Host)
    (msg : String) (p : StructuredWasmState Host) : Prop :=
  match p.control with
  | .running ls tape => ∀ k, Wasm.exec (k+1) m p.store ls tape host = .Trap last msg
  | _ => False

theorem same {i : Wasm.Instruction} {ls' : Wasm.Locals} {next : Wasm.Store Host}
    (ok : simple m i = true)
    (step : Wasm.execOne n m st ls i host = .Fallthrough next ls') (k : Nat) :
    Wasm.execOne (k+1) m st ls i host = .Fallthrough next ls' := by
  cases n with
  | zero => simp [Wasm.execOne.eq_def] at step
  | succ n =>
    unfold simple at ok
    split at ok
    · simpa only [Wasm.execOne.eq_def] using step
    · simpa only [Wasm.execOne.eq_def] using step
    · simpa only [Wasm.execOne.eq_def] using step
    · simpa only [Wasm.execOne.eq_def] using step
    · simpa only [Wasm.execOne.eq_def] using step
    · obtain ⟨_,found⟩ := Option.isSome_iff_exists.mp ok
      simpa only [Wasm.execOne.eq_def,Wasm.run,found] using step
    · contradiction

theorem thread (step : StructuredWasmStep m host p q) (ok : Flat m p) :
    Flat m q ∧ (Traps m host last msg q → Traps m host last msg p) := by
  cases step <;> simp only [Flat,Traps,List.all_cons,Bool.and_eq_true] at ok ⊢
  all_goals try solve | simp [simple] at ok
  all_goals try solve | simp_all [simple]
  all_goals cases ok.1
  case atomic executed =>
    exact ⟨⟨rfl,ok.2.2⟩,fun h k => by rw [Wasm.exec,same ok.2.1 executed k]; exact h k⟩
  case importedCall executed =>
    exact ⟨⟨rfl,ok.2.2⟩,fun h k => by rw [Wasm.exec,same ok.2.1 executed k]; exact h k⟩

theorem through (path : FinitePath (StructuredWasmStep m host) n p q)
    (ok : Flat m p) (trap : Traps m host last msg q) : Traps m host last msg p := by
  induction path with
  | refl => exact trap
  | cons step _ ih =>
    obtain ⟨keep,back⟩ := thread (last := last) (msg := msg) step ok
    exact back (ih keep trap)

def failed (st : Wasm.Store Host) (err : MemoryError) : Wasm.Store Host :=
  { st with host := {st.host with failure? := some (.runtime (ConcreteError.toTrap (.target err))) } }

theorem immediate {idx : Nat} {imp : Wasm.ImportDecl} {tape : Wasm.Program}
    {hf : Wasm.HostFn Host} {err : MemoryError} {args below : List Wasm.Value}
    (store : p.store = st)
    (control : p.control = .running {ls with values := args.reverse ++ below} (.call idx :: tape))
    (imported : m.imports[idx]? = some imp) (installed : host.funcs[idx]? = some hf)
    (arity : imp.params.length = args.length)
    (fault : hf.invoke st args =
      trap (clearFailure st) (.runtime (ConcreteError.toTrap (.target err)))) :
    ∃ msg, Traps m host (failed st err) msg p := by
  have eq : ((args.reverse ++ below).take imp.params.length).reverse = args := by
    rw [arity, ← List.length_reverse (as := args),List.take_left,List.reverse_reverse]
  refine ⟨s!"FIR concrete host failure: {repr (HostFailure.runtime (ConcreteError.toTrap (.target err)))}",?_⟩
  rw [Traps,control,store]
  intro k
  simp only [Wasm.exec,Wasm.execOne.eq_def,Wasm.run,imported,installed,eq,fault,trap]
  rfl

end FirBlueprint.Targets.NumericFault
