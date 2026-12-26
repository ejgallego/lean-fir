import FirTalos.HostedClosureFields
import FirTalos.HostedOperands
import Fir.Compiler.HeapClosureCall

/-!
# From an indirect let to its generated closure dispatch

The source suspends the let before consuming the closure. The physical
caller still holds its old locals and operand stack at this point. Invert
the actual compiler and adapter to identify the candidate chain, the two
instructions which bind its result, and the arbitrary continuation.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace


open private split_program from FirTalos.HostedContinuation

variable {source : Fir.Wasm.Module} {ctx : Fir.Wasm.Context} {fn : Fir.Wasm.Function}
  {labels : LabelContext} {d : LCNF.LetDecl .impure} {x : FVarId} {raw : Array Spec.Arg}
  {tail : Spec.Code} {sc : Spec.Scope .bits32} {rt : Spec.Runtime .bits32}
  {saved : List (Spec.Frame .bits32)} {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32}
  {policy : Spec.ExclusivityPolicy .bits32} {pending next : Spec.State .bits32}
  {seed m : AddrMap} {stack : List Wasm.Value} {outer : Wasm.Program}
  {frames : List StructuredWasmFrame} {before : StructuredWasmState Host}
  {E : Type} {view : Array ConcreteExternalEvent → Array E} {event : E → Observed → Prop}
  {table : ClosureTables} {code : List Fir.Wasm.Instruction} {program : Wasm.Program}

private theorem source_dispatch
    (rhs : d.value = .fvar x raw)
    (suspend : Spec.step mod policy oracle ⟨.code sc (.let d tail),saved,rt⟩ = .inr pending)
    (applyStep : Spec.step mod policy oracle pending = .inr next) :
    ∃ ty loc args, ImpureType.ofExpr? d.type = some ty ∧
      sc.get x = .ok (.object (.heap loc)) ∧ raw.mapM sc.arg = .ok args ∧
      pending = ⟨.apply (.object (.heap loc)) args,.bind sc d.fvarId ty tail :: saved,rt⟩ := by
  have unstep {s t} (step : Spec.step mod policy oracle s = .inr t) :
      Spec.advance mod policy oracle s = .ok (.inr t) := by
    unfold Spec.step at step
    split at step <;> cases step; assumption
  have run := unstep suspend
  simp only [Spec.advance,Spec.runCode] at run
  obtain ⟨_,eval,run⟩ := Spec.bind_ok run
  cases run
  unfold Spec.evalLet at eval
  obtain ⟨ty,type,eval⟩ := Spec.bind_ok eval
  dsimp only at eval
  rw [rhs] at eval
  dsimp only at eval
  obtain ⟨v,read,eval⟩ := Spec.bind_ok eval
  obtain ⟨args,mapped,eval⟩ := Spec.bind_ok eval
  cases eval
  have app := unstep applyStep
  simp only [Spec.advance] at app
  obtain ⟨_,applyRun,_⟩ := Spec.bind_ok app
  unfold Spec.applyClosure at applyRun
  obtain ⟨loc,ptr,_⟩ := Spec.bind_ok applyRun
  have addr := Spec.need_ok ptr
  have eq : v = .object (.heap loc) := by
    cases v with
    | object r => cases r <;> simp [Spec.Value.loc?] at addr; simp [addr]
    | _ => contradiction
  subst v
  exact ⟨ty,loc,args,Spec.need_ok type,read,mapped,rfl⟩

private theorem target_dispatch
    (rhs : d.value = .fvar x raw) (nonempty : raw.isEmpty = false)
    (compiled : compileCode ctx (.let d tail) = .ok code)
    (emitted : instructions source fn labels code = .ok program) :
    ∃ kind argCode kinds candidates chain dest rest last,
      letValueKind d = .ok kind ∧ compileArgs ctx raw = .ok (argCode,kinds) ∧
      compileClosureDispatch ctx d.fvarId x kind argCode kinds =
        compileClosureCandidateChainFrom (compileClosureFallback ctx d.fvarId x kind argCode kinds)
          candidates ++ [.localGet d.fvarId] ∧
      instructions source fn labels (compileClosureCandidateChainFrom
        (compileClosureFallback ctx d.fvarId x kind argCode kinds) candidates) = .ok chain ∧
      findFVar? (fn.params.toList ++ fn.locals.toList) d.fvarId = some dest ∧
      compileCode ctx tail = .ok rest ∧ instructions source fn labels rest = .ok last ∧
      program = chain ++ .localGet dest :: .localSet dest :: last := by
  obtain ⟨head,rest,first,cont,rfl⟩ := compileCode_let_inv compiled
  unfold compileLetValue at first
  rw [rhs] at first
  cases result : letValueKind d with
  | error => simp [result,bind,Except.bind] at first
  | ok kind =>
    cases localRead : getLocal ctx x with
    | error => simp [result,localRead,bind,Except.bind] at first
    | ok pair =>
      cases built : compileArgs ctx raw with
      | error => simp [result,localRead,built,bind,Except.bind] at first
      | ok args =>
        obtain ⟨argCode,kinds⟩ := args
        simp [result,localRead,built,nonempty,bind,Except.bind,pure,Except.pure] at first
        have form : ∃ candidates, compileClosureDispatch ctx d.fvarId x kind argCode kinds =
            compileClosureCandidateChainFrom (compileClosureFallback ctx d.fvarId x kind argCode kinds)
              candidates ++ [.localGet d.fvarId] := ⟨_,rfl⟩
        obtain ⟨casesList,eq⟩ := form
        rw [← first,eq] at emitted
        obtain ⟨_,last,init,final,rfl⟩ := split_program emitted
        rw [List.append_assoc] at init
        obtain ⟨chain,assign,adapted,set,rfl⟩ := split_program init
        cases slot : findFVar? (fn.params.toList ++ fn.locals.toList) d.fvarId with
        | none => simp [instructions,instruction,slot,bind,Except.bind,throw] at set
        | some dest =>
          simp [instructions,instruction,slot,bind,Except.bind,pure,Except.pure] at set
          subst assign
          exact ⟨kind,argCode,kinds,casesList,chain,dest,rest,last,rfl,rfl,eq,adapted,
            rfl,cont,final,by simp⟩

/-- All indices are recovered from the caller. The prefix is a source
suspension. No target instruction has been spent at this boundary. -/
structure ClosureSite (table : ClosureTables) (seed : AddrMap)
    (ctx : Fir.Wasm.Context) (source : Fir.Wasm.Module) (fn : Fir.Wasm.Function)
    (labels : LabelContext) (stack : List Wasm.Value) (outer : Wasm.Program)
    (frames : List StructuredWasmFrame) (sc : Spec.Scope .bits32)
    (d : LCNF.LetDecl .impure) (tail : Spec.Code) (x : FVarId) (raw : Array Spec.Arg)
    (rt : Spec.Runtime .bits32) (saved : List (Spec.Frame .bits32))
    (pending : Spec.State .bits32) (before : StructuredWasmState Host) where
  ty : ImpureType
  loc : Spec.Location
  args : Array (Spec.Value .bits32)
  argCode : List Fir.Wasm.Instruction
  argKinds : Array AbiKind
  resultKind : AbiKind
  candidates : List (List Fir.Wasm.Instruction × List Fir.Wasm.Instruction)
  chain : Wasm.Program
  rest : List Fir.Wasm.Instruction
  last : Wasm.Program
  index : Nat
  dest : Nat
  ls : Wasm.Locals
  am : AddrMap
  ptr : Word32
  image : LocalImage am sc (fun _ => True) fn ls
  typed : ImpureType.ofExpr? d.type = some ty
  read : sc.get x = .ok (.object (.heap loc))
  mapped : raw.mapM sc.arg = .ok args
  suspended : pending = ⟨.apply (.object (.heap loc)) args,.bind sc d.fvarId ty tail :: saved,rt⟩
  lowered : letValueKind d = .ok resultKind
  compiled : compileArgs ctx raw = .ok (argCode,argKinds)
  dispatch : compileClosureDispatch ctx d.fvarId x resultKind argCode argKinds =
    compileClosureCandidateChainFrom
      (compileClosureFallback ctx d.fvarId x resultKind argCode argKinds) candidates ++
        [.localGet d.fvarId]
  emitted : instructions source fn labels (compileClosureCandidateChainFrom
    (compileClosureFallback ctx d.fvarId x resultKind argCode argKinds) candidates) = .ok chain
  resultSlot : findFVar? (fn.params.toList ++ fn.locals.toList) d.fvarId = some dest
  continuation : compileCode ctx tail = .ok rest
  adapted : instructions source fn labels rest = .ok last
  control : before.control = .running ls
    (chain ++ .localGet dest :: .localSet dest :: (last ++ outer))
  stackEq : ls.values = stack
  framesEq : before.frames = frames
  extendsSeed : seed.Extends am
  heap : HeapRel table rt.heap before.store.host.runtime.heap am
  budget : WithinCharge before.store.host.runtime.heap rt.heap
  pointer : SpecValueRel am (.word32 ptr) (.object (.heap loc))
  located : findFVar? (fn.params.toList ++ fn.locals.toList) x = some index
  physical : ls.get index = some (.i32 (UInt32.ofNat ptr.value))

theorem CodeImage.closureSite
    (current : CodeImage mod table seed ctx source fn labels stack outer frames view event
      ⟨.code sc (.let d tail),saved,rt⟩ before)
    (rhs : d.value = .fvar x raw) (nonempty : raw.isEmpty = false)
    (suspend : Spec.step mod policy oracle ⟨.code sc (.let d tail),saved,rt⟩ = .inr pending)
    (applyStep : Spec.step mod policy oracle pending = .inr next) :
    Nonempty (ClosureSite table seed ctx source fn labels stack outer frames
      sc d tail x raw rt saved pending before) := by
  obtain ⟨ty,loc,args,typed,read,mapped,suspended⟩ := source_dispatch rhs suspend applyStep
  obtain ⟨_,_,_,_,ls,am,eq,compiled,emitted,control,values,ext,heap,budget,⟨image⟩⟩ :=
    current.code
  cases eq
  obtain ⟨kind,ac,aks,candidates,chain,dest,rest,last,result,acomp,dispatch,run,slot,
    cont,adapted,rfl⟩ := target_dispatch rhs nonempty compiled emitted
  obtain ⟨c,localValue,val⟩ := image.reads trivial read
  obtain ⟨i,found,physical⟩ := image.physical localValue
  cases val with
  | heap _ ptr addr heapPtr =>
    exact ⟨⟨ty,loc,args,ac,aks,kind,candidates,chain,rest,last,i,dest,ls,am,ptr,image,typed,
      read,mapped,suspended,result,acomp,dispatch,run,slot,cont,adapted,
      by simpa only [List.append_assoc,List.cons_append] using control,values,current.saved,
      ext,heap,budget,.heap _ _ addr heapPtr,found,physical⟩⟩

variable (site : ClosureSite table seed ctx source fn labels stack outer frames
  sc d tail x raw rt saved pending before)

theorem ClosureSite.wordMap :
    HostedOperands.Word32LocalMap site.image.locals
      (fn.params.toList ++ fn.locals.toList) site.ls :=
  fun {_ _} v => site.image.physical v

theorem ClosureSite.atChain {cache : CacheProjection}
    {trap : Nat → Wasm.Store Host → HostedOutcome} {wm : Wasm.Module} {env : Wasm.HostEnv Host}
    {start : StructuredWasmState Host} {time : Nat}
    (reached : atTime (returnMachine cache trap wm env) start time = .inr before) :
    atTime (returnMachine cache trap wm env) start time =
      .inr ⟨before.store,.running site.ls
        (site.chain ++ .localGet site.dest :: .localSet site.dest :: (site.last ++ outer)),frames⟩ := by
  rw [reached,← site.control,← site.framesEq]

end FirTalos.HostedSteps
