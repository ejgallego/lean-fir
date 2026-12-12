import FirBlueprint.Targets.NumericBodyExport

/-! A decidable single-depth test for generated reads, constants, local writes and imports. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.ExternalSite

namespace FirBlueprint.Targets.NumericBody

variable {ctx : Fir.Wasm.Context} {program : Fir.LeanIR.ImpureProgram}
  {name : Name} {xs : Array (LCNF.Arg .impure)} {callee : LCNF.Decl .impure}
  {decl : LCNF.LetDecl .impure} {code tail : LCNF.Code .impure}
  {s t : MachineState} {impl : ExternalImpl} {obs : Observation} {v : Value}
  {rt : RuntimeState} {env : Env} {id : FVarId} {n : Nat}

open private Flat Flat.cons Flat.imported NoTail NoTail.cons
  from FirBlueprint.Targets.NatFragmentFuel
open FirBlueprint.Targets.NatFragment

def simple (m : Wasm.Module) : Wasm.Instruction → Bool
  | .localGet _ | .localSet _ | .ret | .const _ | .unreachable => true
  | .call idx => m.imports[idx]?.isSome
  | _ => false

def singleDepth (m : Wasm.Module) (p : Wasm.Program) : Bool :=
  !p.isEmpty && p.all (simple m)

private theorem depth {m : Wasm.Module} {p : Wasm.Program} (h : p.all (simple m) = true) :
    Flat m p ∧ NoTail m p := by
  induction p with
  | nil =>
    constructor
    · intros st ls env fuel; simp [Wasm.exec]
    · intros st ls env idx next args; simp [Wasm.exec]
  | cons i rest ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    obtain ⟨test,tail⟩ := h
    obtain ⟨flat,done⟩ := ih tail
    constructor
    · refine Flat.cons ?_ flat
      intro st ls host fuel
      unfold simple at test
      split at test <;> first | contradiction | simp only [Wasm.execOne.eq_def]
      obtain ⟨_,found⟩ := Option.isSome_iff_exists.mp test
      simp only [Wasm.run,found]
    · refine NoTail.cons ?_ done
      intros
      unfold simple at test
      split at test <;> first | contradiction | simp only [Wasm.execOne.eq_def]
      all_goals (repeat' split) <;> simp

theorem singleDepth_run {m : Wasm.Module} {idx : Nat} {f : Wasm.Function}
    (absent : m.imports[idx]? = none) (defined : m.funcs[idx - m.imports.length]? = some f)
    (test : singleDepth m f.body = true) (st : Wasm.Store Host) (args : List Wasm.Value)
    (env : Wasm.HostEnv Host) (fuel : Nat) :
    Wasm.run (fuel+1) m idx st args env = Wasm.run 1 m idx st args env ∧
    Wasm.run 0 m idx st args env = .OutOfFuel := by
  obtain ⟨flat,tail⟩ := depth (m := m) (p := f.body) (Bool.and_eq_true_iff.mp test).2
  unfold Flat at flat
  constructor
  · rw [Wasm.run_eq absent,Wasm.run_eq absent,defined]
    simp only [flat]
    cases run : Wasm.exec 1 m st
      (f.toLocals (List.take f.numParams args).reverse) f.body env <;> try rfl
    · rename_i depth _ _
      cases depth <;> rfl
    · exact (tail _ _ _ _ _ _ run).elim
  · rw [Wasm.run_eq absent,defined]
    cases h : f.body with
    | nil => simp [h,singleDepth] at test
    | cons i rest => simp [h,Wasm.exec,Wasm.execOne.eq_def]

end FirBlueprint.Targets.NumericBody

/-! Recover single-depth execution from the paid source path and the production compiler equations. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.ExternalSite

namespace FirBlueprint.Targets.NumericBody

variable {ctx : Fir.Wasm.Context} {program : Fir.LeanIR.ImpureProgram}
  {name : Name} {xs : Array (LCNF.Arg .impure)} {callee : LCNF.Decl .impure}
  {decl : LCNF.LetDecl .impure} {code tail : LCNF.Code .impure}
  {s t : MachineState} {impl : ExternalImpl} {obs : Observation} {v : Value}
  {rt : RuntimeState} {env : Env} {id : FVarId} {n : Nat}

variable {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
  {hosts : ResolvedHosts} {after : RuntimeState} {m : Wasm.Module}
  {steps cost : Nat} {tape : Wasm.Program} {body : LCNF.Code .impure}

theorem simpleArgs {args : List (LCNF.Arg .impure)} {ops : List Fir.Wasm.Instruction}
    {kinds : List AbiKind} (compiled : DeclarationArgsCompiled ctx args ops kinds)
    (adapted : FirTalos.instructions sym fn [] ops = .ok tape) : tape.all (simple m) = true := by
  induction compiled generalizing tape with
  | nil =>
    simp [FirTalos.instructions,Pure.pure,Except.pure] at adapted
    cases adapted
    rfl
  | canonicalErased arg rest ih =>
    obtain ⟨i,tail,head,next,rfl⟩ := instructions_cons_eq_ok adapted
    have eq : i = .const 0 := by
      simp [FirTalos.instruction,Pure.pure,Except.pure] at head
      exact head.symm
    rw [eq,List.all_cons,Bool.and_eq_true]
    exact ⟨rfl,ih next⟩
  | @fvar id kind args ops kinds found rest ih =>
    obtain ⟨i,tail,head,next,rfl⟩ := instructions_cons_eq_ok adapted
    cases slot : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) id with
    | none => simp [FirTalos.instruction,slot] at head
    | some j =>
      have eq : i = .localGet j := by
        simp [FirTalos.instruction,slot,Pure.pure,Except.pure] at head
        exact head.symm
      rw [eq,List.all_cons,Bool.and_eq_true]
      exact ⟨rfl,ih next⟩

theorem layout (spec : ConcreteSupportedFunction program ctx body sym fn target hosts)
    (path : Rooted.PaidBody ctx impl spec.sourceResultKind rt env code after v steps cost)
    (priced : Rooted.Priced code)
    (adapted : CodeAdapted ctx sym fn [] code tape) :
    singleDepth target.wasmModule tape = true := by
  induction path generalizing tape with
  | ret =>
    obtain ⟨_,_,_,_,_,rfl⟩ := CodeAdapted.return_eq spec.localsAligned adapted
    rfl
  | @direct rt env decl tail next out final result steps cost supported made _ ih =>
    rw [Rooted.Priced] at priced
    obtain ⟨ops,restCode,prefixCode,rest,slot,compiled,cont,ad,nextAd,_,rfl⟩ := CodeAdapted.let_eq adapted
    have later := ih priced.2 ⟨_,cont,nextAd⟩
    rcases priced.1 with ⟨n,op,kind⟩|⟨name,xs,op⟩
    · cases Except.ok.inj (compiled.symm.trans (compileLetValue_naturalLiteral op kind))
      cases h : FirTalos.callIndex? sym (.runtime (.literal (.nat n) .tobject)) with
      | none => simp [FirTalos.instructions,FirTalos.instruction,h] at ad
      | some idx =>
        have eq : prefixCode = [.call idx] := by
          simp [FirTalos.instructions,FirTalos.instruction,h] at ad
          exact (Except.ok.inj ad).symm
        obtain ⟨_,imported,_⟩ := spec.naturalLiteralCall h
        rw [eq]
        have ok := (Bool.and_eq_true_iff.mp later).2
        simp only [singleDepth,List.singleton_append,List.all_cons,Bool.and_eq_true]
        exact ⟨rfl,by simp [simple,imported],rfl,ok⟩
    · exact ((supported []).value_ne_fap name xs op).elim
  | @call rt env decl tail next out final result steps cost site shape kind response _ ih =>
    rw [Rooted.Priced] at priced
    obtain ⟨ops,restCode,prefixCode,rest,slot,compiled,cont,ad,nextAd,_,rfl⟩ := CodeAdapted.let_eq adapted
    have ok := (Bool.and_eq_true_iff.mp (ih priced.2 ⟨_,cont,nextAd⟩)).2
    have expected : compileLetValue ctx decl =
        .ok (site.argumentCode ++ [.call (.declaration site.name)]) := by
      simp [compileLetValue,site.valueEq,site.valueKind,site.declarationArgumentsCompiled,
        site.declarationFound,site.nonempty,Bind.bind,Except.bind,Pure.pure,Except.pure]
    cases Except.ok.inj (compiled.symm.trans expected)
    obtain ⟨args,idx,argAd,callFound,rfl⟩ := instructions_append_declaration_call_eq ad
    have found := site.declarationFound
    rw [spec.contextProgram] at found
    obtain ⟨_,_,_,_,_,_,imported,_⟩ := spec.externalCall found site.declarationExternal callFound
    have reads := simpleArgs (m := target.wasmModule)
      (DeclarationArgsCompiled.ofCompileDeclarationArguments site.declarationArgumentsCompiled) argAd
    simp only [singleDepth,List.append_assoc,List.singleton_append,List.all_append,List.all_cons,
      Bool.and_eq_true]
    exact ⟨by simp,reads,by simp [simple,imported],rfl,ok⟩

theorem generatedDepth (spec : ConcreteSupportedFunction program ctx body sym fn target hosts)
    (path : Rooted.PaidBody ctx impl spec.sourceResultKind rt env body after v steps cost)
    (priced : Rooted.Priced body) :
    singleDepth target.wasmModule spec.targetFunction.body = true := by
  have test := layout spec path priced spec.bodyAdapted
  have tail : (FirTalos.functionTerminal sym fn).all (simple target.wasmModule) = true := by
    unfold FirTalos.functionTerminal
    dsimp only
    (repeat' split) <;> rfl
  rw [spec.targetBodyEq]
  simp [singleDepth] at test ⊢
  simp [List.all_eq_true] at tail
  exact ⟨by simp [test.1],test.2,tail⟩

end FirBlueprint.Targets.NumericBody
