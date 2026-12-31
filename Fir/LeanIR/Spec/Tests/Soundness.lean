import Fir.LeanIR.Spec

/-! Checked controls for the ownership judgment, separate from the structural
corpus. The string is moved into a constructor, projected as a loan, retained,
and returned after recursively releasing the constructor. -/
namespace Fir.LeanIR.Spec.SoundnessTests
open Lean Lean.Compiler
open Lean.Compiler.LCNF.ImpureType (object tobject)

private def x : FVarId := ⟨`x⟩
private def y : FVarId := ⟨`y⟩
private def z : FVarId := ⟨`z⟩
private def info : LCNF.CtorInfo := ⟨`Box,0,1,0,0⟩
private def box : LCNF.LetDecl .impure := ⟨y,`y,object,.ctor info #[.fvar x]⟩
private def project : LCNF.LetDecl .impure := ⟨z,`z,object,.oproj 0 y⟩
private def body : Code :=
  .let box (.let project (.inc z 1 false false (.dec y 1 false false (some 1) (.return z))))
private def identity : Decl :=
  {name := `roundtrip,params := #[⟨x,`x,object,false⟩],levelParams := [],
   type := object,inlineAttr? := none,value := .code body}
private def program := Module.ofProgram ⟨#[identity]⟩
private def ptr (l : Nat) : Value .bits32 := .object (.heap l)
private def input : Runtime .bits32 := {heap := #[{object := .string "input"}]}
private def initial := start program `roundtrip #[ptr 0] input
private def deny : ExternalOracle .bits32 := fun _ _ _ => .refuse "unexpected"
private def policy := stickyRcPolicy .bits32
private def ownedX : Binding .bits32 := ⟨x,ptr 0,.own 0⟩
private def movedX : Binding .bits32 := ⟨x,ptr 0,.moved⟩
private def ownedY : Binding .bits32 := ⟨y,ptr 1,.own 0⟩
private def movedY : Binding .bits32 := ⟨y,ptr 1,.moved⟩
private def loanZ : Binding .bits32 := ⟨z,ptr 0,.loan⟩
private def ownedZ : Binding .bits32 := ⟨z,ptr 0,.own 0⟩
private def guide : Nat → Cut .bits32
  | 2 => {vars := [ownedX]}
  | 3 => {vars := [ownedY,movedX]}
  | 4 => {vars := [loanZ,ownedY,movedX]}
  | 5 => {vars := [ownedZ,ownedY,movedX]}
  | 6 => {vars := [ownedZ,movedY,movedX]}
  | _ => {vars := []}

#guard checkModule .bits32 program

private theorem movedCannotRead : ¬ Reads x (ptr 0) (guide 4).vars := by
  have active {γ : Locals .bits32} (read : Reads x (ptr 0) γ) :
      ∃ b ∈ γ, b.name = x ∧ b.role ≠ .moved := by
    induction read with
    | here ne => exact ⟨_,List.mem_cons_self,rfl,by rintro ⟨⟩; exact absurd ne (by decide)⟩
    | there _ _ ih =>
      obtain ⟨b,mem,eq,ne⟩ := ih
      exact ⟨b,List.mem_cons_of_mem _ mem,eq,ne⟩
  intro h
  have := active h
  simp [guide,movedX,ownedY,loanZ,x,y,z] at this

private theorem stringInput (m : Module) : Ownership m input {owned := [0]} noSlots := by
  have emp : Maintained m (#[] : Heap .bits32) noSlots (fun _ => 0) := by
    exact ⟨by simp [Account,Paid,slotCount],⟨fun _ => 0,by simp [Ordered]⟩⟩
  have paid := Maintained.alloc (obj := HeapObject.string "input") (r := fun _ => 0)
    (by simpa [HeapObject.fields] using emp) (by trivial) (by intro j; rfl)
  have eq : ({owned := [0]} : Roots).shares = pay (fun _ => 0) (ptr 0) := by
    funext i; cases i <;> simp [Roots.shares,pay,ptr,Value.loc?]
  apply Maintained.ownership
  · rw [eq]; exact paid
  · exact ⟨by simp,by simp [noSlots]⟩
  · simp [Globals,input]

private theorem inputOwned (m : Module)
    (args : Roots.arguments {} m `roundtrip #[ptr 0] = {owned := [0]}) :
    Owned m (start m `roundtrip #[ptr 0] input) [] noSlots := by
  refine ⟨rfl,?_⟩
  change Ownership m input (Roots.arguments {} m `roundtrip #[ptr 0]) noSlots
  rw [args]
  exact stringInput m

private theorem beginOwned : Owned program initial [] noSlots :=
  inputOwned program (by
    simp [Roots.arguments,program,Module.ofProgram,Program.findDecl?,identity]; rfl)

private def scope : Scope .bits32 := {env := [(x,ptr 0)], result := some .object}
private def pairScope := boundScope scope y (ptr 1)
private def fullScope := boundScope pairScope z (ptr 0)
private def pairCell : HeapCell .bits32 := {object := .ctor ⟨0,#[ptr 0],#[],#[]⟩}
private def paired : Runtime .bits32 := {heap := #[{object := .string "input"},pairCell]}
private def retained : Runtime .bits32 :=
  {heap := #[{object := .string "input",rc := 2},pairCell]}
private def freed : Runtime .bits32 :=
  {heap := #[{object := .string "input"},{pairCell with rc := 0,live := false}]}
private def dropY : Code := .dec y 1 false false (some 1) (.return z)
private def incZ : Code := .inc z 1 false false dropY
private def s1 : State .bits32 := ⟨.call `roundtrip #[ptr 0],[],input⟩
private def s2 : State .bits32 := ⟨.code scope body,[],input⟩
private def s3 : State .bits32 := ⟨.code pairScope (.let project incZ),[],paired⟩
private def s4 : State .bits32 := ⟨.code fullScope incZ,[],paired⟩
private def s5 : State .bits32 := ⟨.code fullScope dropY,[],retained⟩
private def s6 : State .bits32 := ⟨.code fullScope (.return z),[],freed⟩
private def s7 : State .bits32 := ⟨.ret (ptr 0),[],freed⟩
private abbrev tick := step program policy deny
private theorem a0 : tick initial = .inr s1 := rfl
private theorem a1 : tick s1 = .inr s2 := by rfl
private theorem readX : (#[.fvar x] : Array Arg).mapM scope.arg = .ok #[ptr 0] := by
  rw [Array.mapM_eq_mapM_toList]; rfl
private theorem a2 : tick s2 = .inr s3 := by
  simp only [tick,step,advance,s2,runCode,body,box,evalLet,readX]; rfl
private theorem a3 : tick s3 = .inr s4 := by rfl
private theorem a4 : tick s4 = .inr s5 := by rfl
private theorem a5 : tick s5 = .inr s6 := by rfl
private theorem a6 : tick s6 = .inr s7 := by rfl
private theorem a7 : tick s7 = .inl (.terminates #[] 0 (.string "input")) := by rfl

private theorem exec (k : Nat) : atTime program policy deny initial k =
    match k with
    | 0 => .inr initial
    | 1 => .inr s1
    | 2 => .inr s2
    | 3 => .inr s3
    | 4 => .inr s4
    | 5 => .inr s5
    | 6 => .inr s6
    | 7 => .inr s7
    | _ => .inl (.terminates #[] 0 (.string "input")) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [atTime,ih]
    match k with
    | 0 => exact a0
    | 1 => exact a1
    | 2 => exact a2
    | 3 => exact a3
    | 4 => exact a4
    | 5 => exact a5
    | 6 => exact a6
    | 7 => exact a7
    | _+8 => rfl

private theorem ownedPath : Guided program policy deny initial guide := by
  refine ⟨beginOwned,?_⟩
  intro n st eq
  rw [exec] at eq
  match n with
  | 0 =>
    cases eq
    apply Instruction.control
    apply ControlRule.entry
    exact ⟨rfl,⟨.refl _,fun i mem => .inl mem⟩⟩
  | 1 =>
    cases eq
    apply Instruction.control
    apply ControlRule.enter (d := identity) (env := [(x,ptr 0)]) (t := .object) (k := body)
    · exact ⟨rfl,rfl,rfl,rfl,rfl⟩
    · rfl
    · refine ⟨rfl,⟨?_,?_⟩⟩
      · simp [atCut,savedRoots,State.roots,Roots.arguments,program,Module.ofProgram,
          Program.findDecl?,identity,locals,ownedX]; exact .refl _
      · intro i mem; change i ∈ ([] : List Nat) at mem; contradiction
  | 2 =>
    cases eq
    apply Instruction.data
    refine DataRule.ctor (info := info) (args := #[.fvar x]) (vs := #[ptr 0]) rfl rfl
      rfl rfl rfl ⟨readX,?_⟩ ?_ ⟨fun _ => rfl,?_⟩ {} ?_ ?_
    · intro b mem; simp at mem; subst b; exact ⟨_,.here (by decide)⟩
    · simp; rfl
    · intro i mem; change i ∈ ([] : List Nat) at mem; contradiction
    · exact .refl _
    · exact .refl _
  | 3 =>
    cases eq
    apply Instruction.data
    refine DataRule.project (i := 1) (c := pairCell) (obj := ⟨0,#[ptr 0],#[],#[]⟩)
      (v := ptr 0) (x := y) (idx := 0) (t := .object)
      rfl rfl ⟨rfl,.here (by decide)⟩ rfl rfl rfl rfl rfl (.refl _) ?_
    intro i mem
    change i ∈ [0] at mem
    simp at mem; subst i; exact .inr rfl
  | 4 =>
    cases eq
    apply Instruction.data
    refine DataRule.inc (v := ptr 0) ⟨rfl,.here (by decide)⟩ rfl (by decide) rfl
      ⟨fun _ => rfl,?_⟩ (.refl _)
    intro i mem; change i ∈ ([] : List Nat) at mem; contradiction
  | 5 =>
    cases eq
    apply Instruction.data
    refine DataRule.dec (v := ptr 1) ⟨rfl,.there (by simp [ownedZ,z,y]) (.here (by decide))⟩ rfl
      ⟨1,pairCell,⟨0,#[ptr 0],#[],#[]⟩,rfl,rfl,rfl,rfl,rfl⟩ ?_
      ⟨fun _ => rfl,?_⟩ (.swap 1 0 [])
    · intro i c cell _ v mem
      match i with
      | 0 => cases cell; simp [retained,HeapObject.fields] at mem
      | 1 => cases cell; simp [retained,pairCell,HeapObject.fields] at mem; subst v; rfl
      | _+2 => simp [retained] at cell
    · intro i mem; change i ∈ ([] : List Nat) at mem; contradiction
  | 6 =>
    cases eq
    apply Instruction.control
    refine ControlRule.result (v := ptr 0) (w := ptr 0) ⟨rfl,.here (by decide)⟩ rfl
      ⟨rfl,⟨.refl _,?_⟩⟩
    intro i mem; change i ∈ ([] : List Nat) at mem; contradiction
  | 7 => cases eq; exact .finish
  | _+8 => cases eq

private theorem admissible (m : Module) : ExternalOracle.Admissible m deny := by
  constructor
  · intro _ _ _ _ _ _ _ _ _ _ e; cases e
  · intro _ _ _ _ _ _ _ _; rfl

example (wf : program.WF .bits32) :
    StepUse program s5 s6 noSlots noSlots (locals [ownedZ,ownedY,movedX])
      (locals [ownedZ,movedY,movedX]) ∧
    Owned program s6 [ownedZ,movedY,movedX] noSlots := by
  exact ⟨ownedPath.stepUse (n := 5) wf (admissible _) (exec 5) a5,
    ownedPath.owned (n := 6) wf (admissible _) (exec 6)⟩

example : Executes program policy deny `roundtrip #[ptr 0] input
    (.terminates #[] 0 (.string "input")) :=
  ⟨rfl,_,.finite (n := 8) (exec 8),rfl⟩

private def foreignDecl : Decl := {identity with value := .extern ⟨[]⟩}
private def host := Module.ofProgram ⟨#[foreignDecl]⟩
private def query : Request .bits32 :=
  ⟨`roundtrip,foreignDecl.params,.object,#[ptr 0],true,⟨[]⟩,.owned⟩

#guard checkModule .bits32 host

private theorem hostTyped : HostRule host query := by
  refine ⟨rfl,rfl,⟨rfl,foreignDecl,rfl,rfl,rfl,rfl,rfl,rfl,[(x,ptr 0)],rfl,?_⟩,rfl,rfl⟩
  rw [Array.mapM_eq_mapM_toList]; rfl

private theorem queryBacked : CallerBacked input.heap noSlots {} query := by
  intro l mem
  have none : (requestRoots {} query).borrowed = [] := by
    simp [requestRoots,query,foreignDecl,identity,Roots.add]; rfl
  rw [none] at mem; cases mem

-- This control invariant does not mention the reply, its heap or the oracle.
private def emptyCut : Cut .bits32 := {vars := []}
private inductive HostInv : State .bits32 → Cut .bits32 → Prop where
  | entry : HostInv (start host `roundtrip #[ptr 0] input) emptyCut
  | request : HostInv s1 emptyCut
  | result (v rt) : HostInv ⟨.ret v,[],rt⟩ emptyCut

private theorem hostRules : WellOwned host HostInv := by
  intro st src inv pre p
  cases inv with
  | entry =>
    refine ⟨emptyCut,?_,?_⟩
    · exact .control (.entry ⟨rfl,⟨.refl _,fun _ h => .inl h⟩⟩)
    · intro o _ next e
      change Sum.inr s1 = Sum.inr next at e
      cases e; exact .request
  | request =>
    refine ⟨emptyCut,.host query hostTyped rfl queryBacked,?_⟩
    intro o _ next e
    change step host p o ⟨.call query.name query.args,[],input⟩ = _ at e
    rw [step,hostTyped.advance_eq] at e
    cases reply : external o query input with
    | error err => cases err <;> rw [reply] at e <;> contradiction
    | ok pair =>
      obtain ⟨out,v⟩ := pair
      rw [reply] at e
      cases e; exact .result _ _
  | result v rt =>
    refine ⟨emptyCut,.finish,?_⟩
    intro o _ next e
    simp only [step,advance] at e
    cases whole : deepLive rt.heap.size rt.heap v with
    | false => rw [whole] at e; contradiction
    | true =>
      rw [whole] at e
      cases obs : observe rt.heap v with
      | ok => rw [obs] at e; contradiction
      | error err => rw [obs] at e; cases err <;> contradiction

example (wf : host.WF .bits32) (oracle : ExternalOracle .bits32)
    (adm : ExternalOracle.Admissible host oracle) (b : Outcome .bits32)
    (run : Executes host policy oracle `roundtrip #[ptr 0] input b) :
    Fir.Compiler.Behavior.isSafe b :=
  hostRules.safe wf adm .entry (inputOwned host (by
    simp [Roots.arguments,host,Module.ofProgram,Program.findDecl?,foreignDecl,identity]; rfl)) run

example : Executes host policy deny `roundtrip #[ptr 0] input
    (.definedFail #[] 0 (.externalRefusal `roundtrip "unexpected")) := by
  refine ⟨rfl,.definedFail #[] 0 (.externalRefusal `roundtrip "unexpected"),.finite (n := 2) ?_,rfl⟩
  have argv : (foreignDecl.params.mapM fun p => need ([(x,ptr 0)].lookup p.fvarId)) =
      .ok #[ptr 0] := by rw [Array.mapM_eq_mapM_toList]; rfl
  have find : host.program.findDecl? `roundtrip = some foreignDecl := rfl
  change step host policy deny s1 = _
  have env : bindParams [] foreignDecl.params #[ptr 0] = .ok [(x,ptr 0)] := rfl
  have ty : ImpureType.ofExpr? foreignDecl.type = some .object := rfl
  have regular : (host.metaOf `roundtrip).initClass = .regular := rfl
  have leaf : foreignDecl.value = .extern ⟨[]⟩ := rfl
  unfold need at argv
  simp [step,advance,invoke,s1,regular,find,leaf,env,ty,argv,need,ensure,bind,Except.bind]; rfl

private def invalid := Module.ofProgram ⟨#[{identity with value := .code (.unreach object)}]⟩
#guard checkModule .bits32 invalid

private theorem wrong : Executes invalid policy deny `roundtrip #[ptr 0] input (.goesWrong #[]) :=
  ⟨rfl,.goesWrong #[],.finite (n := 3) rfl,rfl⟩

example (wf : invalid.WF .bits32) (g : Nat → Cut .bits32) :
    ¬ Guided invalid policy deny (start invalid `roundtrip #[ptr 0] input) g :=
  fun typed => executes_safe wf (admissible _) typed wrong

-- Structural acceptance and valid initial ownership still allow a dangling
-- result in hand-written code. This test uses no unreach instruction.
private def dangling := Module.ofProgram
  ⟨#[{identity with value := .code (.dec x 1 false false none (.return x))}]⟩
#guard checkModule .bits32 dangling

example : Owned dangling (start dangling `roundtrip #[ptr 0] input) [] noSlots ∧
    Executes dangling policy deny `roundtrip #[ptr 0] input (.goesWrong #[]) :=
  ⟨inputOwned dangling (by
    simp [Roots.arguments,dangling,Module.ofProgram,Program.findDecl?,identity]; rfl),
    rfl,.goesWrong #[],.finite (n := 5) rfl,rfl⟩

-- One request and one recursive call per cycle. The stack grows without
-- bound, so no state can repeat. Only the import's visibility will vary.
private def unitVal : Value .bits32 := .object (.tagged 0 (by decide))
private def loopTail : Code := .let ⟨z,`z,tobject,.fap `loop #[.fvar y]⟩ (.return z)
private def loopBody : Code := .let ⟨y,`y,tobject,.fap `pulse #[.fvar x]⟩ loopTail
private def loopDecl : Decl :=
  {identity with
    name := `loop, type := tobject,
    params := #[⟨x,`x,tobject,false⟩], value := .code loopBody}
private def pulse : Decl := {loopDecl with name := `pulse, value := .extern ⟨[]⟩}
private def loops (visible : Bool) := Module.ofProgram ⟨#[loopDecl,pulse]⟩
  (fun n => {publicIO := if n == `pulse then visible else true})
private def beat : Event .bits32 := ⟨`pulse,#[.tagged 0],.tagged 0,7,none⟩
private def echo : ExternalOracle .bits32 := fun _ h w => .ok unitVal h w
private def clocked (n : Nat) : Runtime .bits32 := {trace := Array.replicate n beat, world := 7}
private def loopScope : Scope .bits32 := {env := [(x,unitVal)], result := some .tobject}
private def resumed := boundScope loopScope y unitVal
private def checkpoint (n : Nat) (fr : List (Frame .bits32)) : State .bits32 :=
  ⟨.call `loop #[unitVal],fr,clocked n⟩

#guard checkModule .bits32 (loops true) && checkModule .bits32 (loops false)

private theorem cycleSteps (pub : Bool) (n : Nat) (fr : List (Frame .bits32))
    (st : State .bits32) (t : Nat)
    (hit : atTime (loops pub) policy echo st t = .inr (checkpoint n fr)) :
    atTime (loops pub) policy echo st (t+5) = .inr
      (checkpoint (n+1) (.bind resumed z .tobject (.return z) :: fr)) := by
  let take := step (loops pub) policy echo
  let parked := Frame.bind loopScope y .tobject loopTail :: fr
  have enter : take (checkpoint n fr) = .inr ⟨.code loopScope loopBody,fr,clocked n⟩ := rfl
  have send : take ⟨.code loopScope loopBody,fr,clocked n⟩ =
      .inr ⟨.call `pulse #[unitVal],parked,clocked n⟩ := by
    have arg : (#[.fvar x] : Array Arg).mapM loopScope.arg = .ok #[unitVal] := by
      rw [Array.mapM_eq_mapM_toList]; rfl
    simp only [take,step,advance,runCode,evalLet,loopBody,arg]; rfl
  have reply : take ⟨.call `pulse #[unitVal],parked,clocked n⟩ =
      .inr ⟨.ret unitVal,parked,clocked (n+1)⟩ := by
    have args : (pulse.params.mapM fun p => need ([(x,unitVal)].lookup p.fvarId)) =
        .ok #[unitVal] := by rw [Array.mapM_eq_mapM_toList]; rfl
    have find : (loops pub).program.findDecl? `pulse = some pulse := rfl
    have env : bindParams [] pulse.params #[unitVal] = .ok [(x,unitVal)] := rfl
    have ty : ImpureType.ofExpr? pulse.type = some .tobject := rfl
    have leaf : pulse.value = .extern ⟨[]⟩ := rfl
    have obs : #[unitVal].mapM (observe (clocked n).heap) = .ok #[.tagged 0] := by
      rw [Array.mapM_eq_mapM_toList]; rfl
    have regular : ((loops pub).metaOf `pulse).initClass = .regular := rfl
    unfold need at args
    simp only [take,step,advance,invoke,regular,find,leaf,env,ty,args,need,ensure,bind,Except.bind]
    have eq : clocked (n+1) = {clocked n with trace := (clocked n).trace.push beat} := by
      simp [clocked,Array.replicate_succ]
    rw [eq]
    simp only [external,ask,echo,bind,Except.bind,obs]
    cases pub <;> rfl
  have resume : take ⟨.ret unitVal,parked,clocked (n+1)⟩ =
      .inr ⟨.code resumed loopTail,fr,clocked (n+1)⟩ := rfl
  have recur : take ⟨.code resumed loopTail,fr,clocked (n+1)⟩ =
      .inr (checkpoint (n+1) (.bind resumed z .tobject (.return z) :: fr)) := by
    have arg : (#[.fvar y] : Array Arg).mapM resumed.arg = .ok #[unitVal] := by
      rw [Array.mapM_eq_mapM_toList]; rfl
    simp only [take,step,advance,runCode,evalLet,loopTail,arg]; rfl
  rw [atTime,atTime,atTime,atTime,atTime,hit]
  unfold take at *
  simp only [enter,send,reply,resume,recur]

private def boot (pub : Bool) := start (loops pub) `loop #[unitVal] (clocked 0)

private theorem visits (pub : Bool) (n : Nat) :
    ∃ k fr, n ≤ k ∧ atTime (loops pub) policy echo (boot pub) k = .inr (checkpoint n fr) := by
  induction n with
  | zero => exact ⟨1,[],by decide,rfl⟩
  | succ n ih =>
    obtain ⟨k,fr,le,hit⟩ := ih
    exact ⟨k+5,_,by omega,cycleSteps pub n fr _ k hit⟩

private theorem pulsing (pub : Bool) :
    Runs (loops pub) policy echo (boot pub) (.reacts (fun _ => beat)) := by
  obtain ⟨b,path⟩ := runs_total (loops pub) policy echo (boot pub)
  cases path with
  | @finite n b stop =>
    obtain ⟨k,fr,le,hit⟩ := visits pub n
    have later : atTime (loops pub) policy echo (boot pub) k = .inl b := by
      clear hit
      induction le with
      | refl => exact stop
      | step _ ih => rw [atTime,ih]
    rw [later] at hit; contradiction
  | @silent xs tr w p quiet =>
    obtain ⟨cut,fixed⟩ := quiet
    obtain ⟨k,fr,le,hit⟩ := visits pub (cut+tr.size+1)
    rw [p.atTime_eq] at hit
    have eq := (fixed k (by omega)).1
    rw [Sum.inr.inj hit] at eq
    have := congrArg Array.size eq
    simp [checkpoint,clocked] at this
    omega
  | @reactive xs f p loud =>
    have hf : f = fun _ => beat := by
      funext i
      obtain ⟨k,fr,le,hit⟩ := visits pub (i+1)
      rw [p.atTime_eq] at hit
      have ev := loud.1 k i (by simp [Sum.inr.inj hit,checkpoint,clocked])
      simpa [Sum.inr.inj hit,checkpoint,clocked] using ev.symm
    rw [← hf]
    exact .reactive p loud

example : Executes (loops true) policy echo `loop #[unitVal] (clocked 0)
    (.reacts (fun _ => beat)) := by
  have inf : InfinitelyPublic (loops true) (fun _ => beat) := fun i => ⟨i,Nat.le_refl _,rfl⟩
  exact ⟨rfl,_,pulsing true,publicBehavior_reacts 7 inf⟩

example : Executes (loops false) policy echo `loop #[unitVal] (clocked 0)
    (.silentDiverges #[] 7) := by
  have tail : PrivateTail (loops false) (fun _ => beat) 0 := by intro i _; rfl
  have fin : ¬ InfinitelyPublic (loops false) (fun _ => beat) := by
    intro inf
    obtain ⟨i,le,e⟩ := inf 0
    rw [tail i le] at e; contradiction
  obtain ⟨n,_,first,h⟩ := publicBehavior_silent (R := ObservableValue .bits32) (X := Empty) 7 fin
  have : n = 0 := Nat.eq_zero_of_le_zero (first 0 tail)
  subst n
  exact ⟨rfl,_,pulsing false,h⟩

-- Acceptance discharges the invariant even with a nonpersistent borrowed
-- argument. The host retains the only initial share of this string.
private def borrowDecl : Decl :=
  {identity with
    params := #[⟨x,`x,object,true⟩],
    value := .code (.inc x 1 false false (.return x))}
private def borrowed := Module.ofProgram ⟨#[borrowDecl]⟩
private def borrowedStart := start borrowed `roundtrip #[ptr 0] input

#guard (checkOwnership .bits32 borrowed `roundtrip).isOk
#guard !(checkOwnership .bits32 invalid `roundtrip).isOk
#guard !(checkOwnership .bits32 dangling `roundtrip).isOk

private theorem borrowedArgs : EntryArgs borrowed `roundtrip #[ptr 0] [0] := by
  refine ⟨⟨borrowDecl,rfl,.cons (t := .object) rfl rfl .nil⟩,?_⟩
  intro i mem
  simp [Roots.arguments,borrowed,Module.ofProgram,Program.findDecl?,borrowDecl,identity] at mem
  exact mem

private theorem borrowedOwned : Owned borrowed borrowedStart [] noSlots [0] := by
  refine ⟨rfl,?_⟩
  have before := stringInput borrowed
  have eq : Roots.arguments {owned := [0]} borrowed `roundtrip #[ptr 0] =
      {owned := [0], borrowed := [0]} := by
    simp [Roots.arguments,borrowed,Module.ofProgram,Program.findDecl?,borrowDecl,identity]; rfl
  change Ownership borrowed input (Roots.arguments {owned := [0]} borrowed `roundtrip #[ptr 0]) noSlots
  rw [eq]
  apply Maintained.ownership (by exact before.maintained)
  · exact ⟨fun _ mem => .inl mem,by simp [noSlots]⟩
  · exact before.global

private theorem borrowedAccept : checkOwnership .bits32 borrowed `roundtrip = .ok () := by
  have hyg : ImpureHygiene.declHygienic borrowDecl = true := by
    simp [ImpureHygiene.declHygienic,borrowDecl,identity,ImpureHygiene.codeScoped,ImpureHygiene.codeBinders,
      object,ImpureHygiene.paramIds,ImpureHygiene.bindersUnique,ImpureHygiene.bindersUnique.go]
    rfl
  have dec : (Check.declaration .bits32 .leanC borrowed.program borrowDecl).isOk := by
    simp [Check.declaration,borrowDecl,identity,Check.code]
    rfl
  have md : borrowed.validDecl borrowDecl = true := by
    simp [Module.validDecl,borrowed,Module.ofProgram,Program.findDecl?,borrowDecl,identity]
    rfl
  have wf : checkModule .bits32 borrowed = true := by
    simp [checkModule,checkTypedImpureProgram,show borrowed.program.decls = #[borrowDecl] from rfl,
      hyg,dec,md,show borrowed.initOrder = [] from rfl]
  rw [checkOwnership,checkWith,wf]
  have lookup : borrowed.program.findDecl? `roundtrip = some borrowDecl := rfl
  have declTy : ImpureType.ofExpr? borrowDecl.type = some .object := rfl
  have find : RC.bodyCallees borrowed `roundtrip = [] := by
    simp [RC.bodyCallees, lookup, borrowDecl, identity, RC.callees]
  have names : RC.reach borrowed (borrowed.program.decls.size+1) [`roundtrip] [`roundtrip] = [`roundtrip] := by
    rw [RC.reach]; simp [find]
  have got {α : Type} {opt : Option α} {u : α} (h : opt = some u) (msg : String) :
      RC.get opt msg = .ok ⟨u,h⟩ := by cases h; rfl
  have all : ∃ q, RC.checkAll false .bits32 borrowed
      (RC.reach borrowed (borrowed.program.decls.size+1) [`roundtrip] [`roundtrip])
      (RC.reach borrowed (borrowed.program.decls.size+1) [`roundtrip] [`roundtrip]) = .ok q := by
    rw [names]
    simp only [RC.checkAll,RC.checkDecl,got lookup,got declTy,RC.require,Bind.bind,Except.bind,
      pure,Except.pure,show (borrowed.metaOf `roundtrip).initClass = .regular from rfl,
      show borrowDecl.params.isEmpty = false from rfl,↓reduceDIte]
    simp only [borrowDecl,identity,RC.runCodeCheck,RC.checkCode,RC.checkStep]
    exact ⟨_,rfl⟩
  have mem : `roundtrip ∈ RC.reach borrowed (borrowed.program.decls.size+1) [`roundtrip] [`roundtrip] := by rw [names]; simp
  obtain ⟨q,ok⟩ := all
  simp only [RC.certify,got lookup,got declTy,RC.require,show borrowed.initOrder = [] from rfl,
    show borrowDecl.params.isEmpty = false from rfl,↓reduceDIte,Bind.bind,Except.bind,pure,Except.pure,ok,mem]
  rfl

example (p : ExclusivityPolicy .bits32) :
    ∃ b, Executes borrowed p deny `roundtrip #[ptr 0] input b ∧ Fir.Compiler.Behavior.isSafe b ∧
      ∀ c, Executes borrowed p deny `roundtrip #[ptr 0] input c → b = c :=
  checked_executes borrowedAccept borrowedArgs borrowedOwned rfl (admissible _) p

example (p : ExclusivityPolicy .bits32) :
    ∃ g, Guided borrowed p deny borrowedStart g [0] :=
  let ⟨g,guide,_⟩ := source_preservation borrowedAccept borrowedArgs borrowedOwned (admissible _) p
  ⟨g,guide⟩

private def withBody (k : Code) :=
  Module.ofProgram ⟨#[{identity with value := .code k}]⟩
private def repeated : Code :=
  .let ⟨y,`y,object,.ctor {info with size := 3} #[.fvar x,.fvar x,.fvar x]⟩ (.return y)

#guard (checkOwnership .bits32 (withBody (.inc x 2 false false repeated)) `roundtrip).isOk
#guard !(checkOwnership .bits32 (withBody (.inc x 1 false false repeated)) `roundtrip).isOk
#guard !(checkOwnership .bits32 (withBody (.inc x 3 false false repeated)) `roundtrip).isOk
#guard (checkOwnership .bits32
  (withBody (.inc x 1 false false (.dec x 1 false false none (.return x)))) `roundtrip).isOk
#guard !(checkOwnership .bits32 (Module.ofProgram
  ⟨#[{borrowDecl with value := .code (.return x)}]⟩) `roundtrip).isOk

private def groundModule (value : LCNF.LetValue .impure) (kind : DeclInitClass) :=
  Module.ofProgram ⟨#[{identity with
    params := #[],type := tobject,
    value := .code (.let ⟨y,`y,tobject,value⟩ (.return y))}]⟩ (fun _ => {initClass := kind})

#guard (checkOwnership .bits32 (groundModule (.lit (.str "s")) .closedLazy) `roundtrip).isOk
#guard (checkOwnership .bits32 (groundModule (.lit (.nat 4294967296)) .simpleGround) `roundtrip).isOk
#guard (checkOwnership .bits64 (groundModule (.lit (.nat 4294967296)) .simpleGround) `roundtrip).isOk
#guard (checkOwnership .bits32
  (groundModule (.ctor {info with size := 0, cidx := 3} #[]) .closedLazy) `roundtrip).isOk

namespace Swap

/-! Pair swap on the slow path with p shared (rc 2). The first retain
must leave the other loan backed by a field of p. -/
def f : FVarId := ⟨`f⟩
def s : FVarId := ⟨`s⟩
def p : FVarId := ⟨`p⟩
def ptr (l : Nat) : Value .bits32 := .object (.heap l)
def sc : Scope .bits32 := {env := [(s,ptr 1),(f,ptr 0),(p,ptr 2)]}
def cellP (n : Nat) : HeapCell .bits32 := {object := .ctor ⟨0,#[ptr 0,ptr 1],#[],#[]⟩, rc := n}
def str (n : Nat) : HeapCell .bits32 := {object := .string "s", rc := n}
def rt (i j n : Nat) : Runtime .bits32 := {heap := #[str i,str j,cellP n]}
def g (rs rf rp : Role) : Locals .bits32 := [⟨s,ptr 1,rs⟩,⟨f,ptr 0,rf⟩,⟨p,ptr 2,rp⟩]
variable {m : Fir.LeanIR.Spec.Module} {k : Code}
theorem inc1 : DataRule m [] (rt 1 1 2) [] sc (g .loan .loan (.own 1)) (g (.own 0) .loan (.own 1))
    (.inc s 1 false false k) := by
  refine .inc (v := ptr 1) ⟨rfl,.here (by decide)⟩ rfl (by decide) rfl ⟨fun _ => rfl,?_⟩ (.refl _)
  intro i mem; change i ∈ [0] at mem; simp at mem; subst i
  exact .field (j := 2) (b := 0) (w := ptr 0) (.own (by decide : 2 ∈ [1,2,2])) rfl rfl rfl rfl
theorem inc2 : DataRule m [] (rt 1 2 2) [] sc (g (.own 0) .loan (.own 1)) (g (.own 0) (.own 0) (.own 1))
    (.inc f 1 false false k) := by
  refine .inc (v := ptr 0) ⟨rfl,.there (by simp [s,f]) (.here (by decide))⟩ rfl (by decide) rfl
    ⟨fun _ => rfl,?_⟩ (List.Perm.swap 0 1 [2,2])
  intro i mem; change i ∈ ([] : List Nat) at mem; contradiction
theorem dec3 : DataRule m [] (rt 2 2 2) [] sc (g (.own 0) (.own 0) (.own 1)) (g (.own 0) (.own 0) (.own 0))
    (.dec p 1 true false none k) := by
  refine .dec (v := ptr 2) ⟨rfl,.there (by simp [s,p]) (.there (by simp [f,p]) (.here (by decide)))⟩ rfl rfl ?_
    ⟨fun _ => rfl,?_⟩ (by decide : [1,0,2,2].Perm [2,1,0,2])
  · intro i c cell _ v mem
    match i with
    | 0 => cases cell; change v ∈ ([] : List (Value .bits32)) at mem; contradiction
    | 1 => cases cell; change v ∈ ([] : List (Value .bits32)) at mem; contradiction
    | 2 =>
      cases cell; change v ∈ [ptr 0,ptr 1] at mem
      rcases List.mem_cons.mp mem with rfl | mem
      · rfl
      · cases List.mem_singleton.mp mem; rfl
    | _+3 => simp [rt] at cell
  · intro i mem; change i ∈ ([] : List Nat) at mem; contradiction

end Swap

namespace Apply

/-! A closure is built, applied in excess, partially and exactly. The guide
uses the closure rules at every one of these steps. All arguments are
immediate values, so only the closures are counted. -/
def x : FVarId := ⟨`x⟩
def g : FVarId := ⟨`g⟩
def r : FVarId := ⟨`r⟩
def p : FVarId := ⟨`p⟩
def q : FVarId := ⟨`q⟩
def c : FVarId := ⟨`c⟩
def e : FVarId := ⟨`e⟩
def u : Value .bits32 := .object (.tagged 0 (by decide))
def ptr (l : Nat) : Value .bits32 := .object (.heap l)
def param (v : FVarId) (n : Name) : Param := ⟨v,n,tobject,false⟩
def constDecl : Decl :=
  {name := `const,params := #[param p `p,param q `q],levelParams := [],
   type := tobject,inlineAttr? := none,value := .code (.return p)}
def makeTail : Code := .let ⟨e,`e,tobject,.fvar c #[.fvar p]⟩ (.return e)
def makeBody : Code := .let ⟨c,`c,tobject,.pap `const #[]⟩ makeTail
def makeDecl : Decl :=
  {constDecl with name := `make,params := #[param p `p],value := .code makeBody}
def mainTail : Code := .let ⟨r,`r,tobject,.fvar g #[.fvar x,.fvar x]⟩ (.return r)
def mainBody : Code := .let ⟨g,`g,tobject,.pap `make #[]⟩ mainTail
def mainDecl : Decl :=
  {constDecl with name := `main,params := #[param x `x],value := .code mainBody}
def program := Module.ofProgram ⟨#[constDecl,makeDecl,mainDecl]⟩

#guard checkModule .bits32 program

def deny : ExternalOracle .bits32 := fun _ _ _ => .refuse "unexpected"
def policy := stickyRcPolicy .bits32
def make0 : HeapCell .bits32 := {object := .closure `make 1 #[]}
def const0 : HeapCell .bits32 := {object := .closure `const 2 #[]}
def const1 : HeapCell .bits32 := {object := .closure `const 2 #[u]}
def dead (cell : HeapCell .bits32) : HeapCell .bits32 := {cell with live := false, rc := 0}
def on (h : Heap .bits32) : Runtime .bits32 := {heap := h}
def h1 : Heap .bits32 := #[make0]
def h2 : Heap .bits32 := #[dead make0]
def h3 : Heap .bits32 := #[dead make0,const0]
def h4 : Heap .bits32 := #[dead make0,dead const0,const1]
def h5 : Heap .bits32 := #[dead make0,dead const0,dead const1]
def main0 : Scope .bits32 := {env := [(x,u)], result := some .tobject}
def main1 := boundScope main0 g (ptr 0)
def main2 := boundScope main1 r u
def make0s : Scope .bits32 := {env := [(p,u)], result := some .tobject}
def make1 := boundScope make0s c (ptr 1)
def make2 := boundScope make1 e (ptr 2)
def constScope : Scope .bits32 := {env := [(q,u),(p,u)], result := some .tobject}
def toMain : Frame .bits32 := .bind main1 r .tobject (.return r)
def toMake : Frame .bits32 := .bind make1 e .tobject (.return e)
def rest : List (Frame .bits32) := [.apply #[u],toMain]

def trace : Nat → State .bits32
  | 0 => start program `main #[u] {}
  | 1 => ⟨.call `main #[u],[],{}⟩
  | 2 => ⟨.code main0 mainBody,[],{}⟩
  | 3 => ⟨.code main1 mainTail,[],on h1⟩
  | 4 => ⟨.apply (ptr 0) #[u,u],[toMain],on h1⟩
  | 5 => ⟨.call `make #[u],rest,on h2⟩
  | 6 => ⟨.code make0s makeBody,rest,on h2⟩
  | 7 => ⟨.code make1 makeTail,rest,on h3⟩
  | 8 => ⟨.apply (ptr 1) #[u],toMake :: rest,on h3⟩
  | 9 => ⟨.ret (ptr 2),toMake :: rest,on h4⟩
  | 10 => ⟨.code make2 (.return e),rest,on h4⟩
  | 11 => ⟨.ret (ptr 2),rest,on h4⟩
  | 12 => ⟨.apply (ptr 2) #[u],[toMain],on h4⟩
  | 13 => ⟨.call `const #[u,u],[toMain],on h5⟩
  | 14 => ⟨.code constScope (.return p),[toMain],on h5⟩
  | 15 => ⟨.ret u,[toMain],on h5⟩
  | 16 => ⟨.code main2 (.return r),[],on h5⟩
  | _ => ⟨.ret u,[],on h5⟩

abbrev tick := step program policy deny
theorem none (sc : Scope .bits32) : (#[] : Array Arg).mapM sc.arg = .ok #[] := by
  rw [Array.mapM_eq_mapM_toList]; rfl
theorem twice : (#[.fvar x,.fvar x] : Array Arg).mapM main1.arg = .ok #[u,u] := by
  rw [Array.mapM_eq_mapM_toList]; rfl
theorem once : (#[.fvar p] : Array Arg).mapM make1.arg = .ok #[u] := by
  rw [Array.mapM_eq_mapM_toList]; rfl
theorem constABI : boxedABI constDecl = true := by simp [boxedABI,constDecl,param]; rfl
theorem makeABI : boxedABI makeDecl = true := by simp [boxedABI,makeDecl,constDecl,param]; rfl
theorem findConst : program.program.findDecl? `const = some constDecl := rfl
theorem findMake : program.program.findDecl? `make = some makeDecl := rfl
theorem constFlag : (program.metaOf `const).boxedABI = true := constABI
theorem makeFlag : (program.metaOf `make).boxedABI = true := makeABI
theorem a0 : tick (trace 0) = .inr (trace 1) := rfl
theorem a1 : tick (trace 1) = .inr (trace 2) := by rfl
theorem a2 : tick (trace 2) = .inr (trace 3) := by
  simp only [tick,step,advance,trace,runCode,mainBody,evalLet,none,findMake,makeFlag,makeABI,
    need,ensure,bind,Except.bind]
  rfl
theorem a3 : tick (trace 3) = .inr (trace 4) := by
  simp only [tick,step,advance,trace,runCode,mainTail,evalLet,twice]; rfl
theorem a4 : tick (trace 4) = .inr (trace 5) := by
  simp only [tick,step,advance,trace,applyClosure,ptr,Value.loc?,need,bind,Except.bind]
  rw [show live (on h1).heap 0 = .ok make0 from rfl]
  simp only [make0,findMake,makeFlag,makeABI,ensure]
  rfl
theorem a5 : tick (trace 5) = .inr (trace 6) := by rfl
theorem a6 : tick (trace 6) = .inr (trace 7) := by
  simp only [tick,step,advance,trace,runCode,makeBody,evalLet,none,findConst,constFlag,constABI,
    need,ensure,bind,Except.bind]
  rfl
theorem a7 : tick (trace 7) = .inr (trace 8) := by
  simp only [tick,step,advance,trace,runCode,makeTail,evalLet,once]; rfl
theorem a8 : tick (trace 8) = .inr (trace 9) := by
  simp only [tick,step,advance,trace,applyClosure,ptr,Value.loc?,need,bind,Except.bind]
  rw [show live (on h3).heap 1 = .ok const0 from rfl]
  simp only [const0,findConst,constFlag,constABI,ensure]
  rfl
theorem a9 : tick (trace 9) = .inr (trace 10) := by rfl
theorem a10 : tick (trace 10) = .inr (trace 11) := by rfl
theorem a11 : tick (trace 11) = .inr (trace 12) := by rfl
theorem a12 : tick (trace 12) = .inr (trace 13) := by
  simp only [tick,step,advance,trace,applyClosure,ptr,Value.loc?,need,bind,Except.bind]
  rw [show live (on h4).heap 2 = .ok const1 from rfl]
  simp only [const1,findConst,constFlag,constABI,ensure]
  rfl
theorem a13 : tick (trace 13) = .inr (trace 14) := by rfl
theorem a14 : tick (trace 14) = .inr (trace 15) := by rfl
theorem a15 : tick (trace 15) = .inr (trace 16) := by rfl
theorem a16 : tick (trace 16) = .inr (trace 17) := by rfl
theorem a17 : tick (trace 17) = .inl (.terminates #[] 0 (.tagged 0)) := by rfl

theorem exec (k : Nat) : atTime program policy deny (trace 0) k =
    if k ≤ 17 then .inr (trace k) else .inl (.terminates #[] 0 (.tagged 0)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [atTime,ih]
    match k with
    | 0 => exact a0
    | 1 => exact a1
    | 2 => exact a2
    | 3 => exact a3
    | 4 => exact a4
    | 5 => exact a5
    | 6 => exact a6
    | 7 => exact a7
    | 8 => exact a8
    | 9 => exact a9
    | 10 => exact a10
    | 11 => exact a11
    | 12 => exact a12
    | 13 => exact a13
    | 14 => exact a14
    | 15 => exact a15
    | 16 => exact a16
    | 17 => exact a17
    | _+18 => rfl

def inMain (role : Role) : Locals .bits32 := [⟨g,ptr 0,role⟩,⟨x,u,.own⟩]
def inMake (role : Role) : Locals .bits32 := ⟨c,ptr 1,role⟩ :: ⟨p,u,.own⟩ :: inMain .moved
def guide : Nat → Cut .bits32
  | 2 => {vars := [⟨x,u,.own⟩]}
  | 3 => {vars := inMain .own}
  | 4 | 5 | 11 | 12 | 13 | 15 => {vars := inMain .moved}
  | 6 => {vars := ⟨p,u,.own⟩ :: inMain .moved}
  | 7 => {vars := inMake .own}
  | 8 | 9 => {vars := inMake .moved}
  | 10 => {vars := ⟨e,ptr 2,.own⟩ :: inMake .moved}
  | 14 => {vars := ⟨q,u,.own⟩ :: ⟨p,u,.own⟩ :: inMain .moved}
  | 16 => {vars := ⟨r,u,.own⟩ :: inMain .moved}
  | _ => {vars := []}

/-- Immediate arguments add no root. -/
theorem immediates {f : Name} {d : Decl} {xs : Array (Value .bits32)} (roots : Roots)
    (find : program.program.findDecl? f = some d)
    (args : ∀ q ∈ (d.params.zip xs).toList, q.2 = u) : roots.arguments program f xs = roots := by
  simp only [Roots.arguments,find]
  rw [← Array.foldl_toList]
  generalize (d.params.zip xs).toList = l at args
  induction l generalizing roots with
  | nil => rfl
  | cons q l ih =>
    rw [List.foldl_cons,args q List.mem_cons_self]
    exact ih _ (fun q mem => args q (List.mem_cons_of_mem _ mem))

theorem begin : Owned program (trace 0) [] noSlots := by
  refine ⟨rfl,?_⟩
  have emp : Maintained program (#[] : Heap .bits32) noSlots (fun _ => 0) :=
    ⟨by simp [Account,Paid,slotCount],⟨fun _ => 0,by simp [Ordered]⟩⟩
  change Ownership program {} (Roots.arguments {} program `main #[u]) noSlots
  rw [immediates (d := mainDecl) {} rfl (by simp [mainDecl,constDecl])]
  exact Maintained.ownership (rt := {}) (roots := {}) (o := noSlots) emp ⟨by simp,by simp [noSlots]⟩
    (by simp [Globals])

/-- No field of these heaps is a scalar. -/
theorem fields {h : Heap .bits32}
    (each : ∀ cell ∈ h.toList, ∀ v ∈ cell.object.fields.toList, v = u) : ReferenceFields h := by
  intro i cell at_ _ v mem
  rw [each cell (by simpa using Array.mem_of_getElem? at_) v mem]; rfl

theorem pathOwned : Guided program policy deny (trace 0) guide := by
  refine ⟨begin,?_⟩
  intro n st eq
  rw [exec] at eq
  have empty {l : List Nat} (is : l = []) : ∀ i ∈ l, False := by subst is; simp
  have enters {f : Name} {d : Decl} {xs : Array (Value .bits32)} {fr : List (Frame .bits32)}
      {γ : Locals .bits32} (find : program.program.findDecl? f = some d)
      (args : ∀ q ∈ (d.params.zip xs).toList, q.2 = u) :
      atCut program (.call f xs) fr γ = codeRoots program fr γ :=
    immediates _ find args
  match n with
  | 0 =>
    cases eq
    exact .control (.entry ⟨rfl,⟨.refl _,fun i mem => .inl mem⟩⟩)
  | 1 =>
    cases eq
    refine .control (.enter (d := mainDecl) (env := [(x,u)]) (t := .tobject) (k := mainBody)
      ⟨rfl,rfl,rfl,rfl,rfl⟩ rfl ⟨rfl,⟨?_,fun i mem => (empty rfl i mem).elim⟩⟩)
    rw [enters (d := mainDecl) rfl (by simp [mainDecl,constDecl])]; exact .refl _
  | 2 =>
    cases eq
    refine .data (.pap (f := `make) (args := #[]) (vs := #[]) (decl := makeDecl) (env := [])
      (t := .tobject) rfl rfl rfl rfl makeABI makeFlag (by decide)
      ⟨none _,fun _ mem => by simp at mem⟩ rfl
      ⟨fun _ => rfl,fun i mem => (empty rfl i mem).elim⟩ {} (.refl _) (.refl _))
  | 3 =>
    cases eq
    refine .control (.applyTo (x := g) (args := #[.fvar x,.fvar x]) (fn := ptr 0) (vs := #[u,u])
      (t := .tobject) rfl rfl ⟨rfl,.here (by decide)⟩ ⟨twice,fun y mem => ?_⟩
      ⟨rfl,⟨.refl _,fun i mem => (empty rfl i mem).elim⟩⟩)
    simp at mem; subst y
    exact ⟨u,.there (by simp [g,x]) (.here (by decide))⟩
  | 4 =>
    cases eq
    refine .control (.apply rfl (by simp [Reserved,Closed,noSlots]) rfl
      ⟨0,make0,`make,1,#[],makeDecl,[(p,u)],rfl,rfl,rfl,rfl,rfl,rfl⟩
      (fields (by simp [h1,on,make0,HeapObject.fields])) fun i mem => (empty rfl i mem).elim)
  | 5 =>
    cases eq
    refine .control (.enter (d := makeDecl) (env := [(p,u)]) (t := .tobject) (k := makeBody)
      ⟨rfl,rfl,rfl,rfl,rfl⟩ rfl ⟨rfl,⟨?_,fun i mem => (empty rfl i mem).elim⟩⟩)
    rw [enters (d := makeDecl) rfl (by simp [makeDecl,constDecl])]; exact .refl _
  | 6 =>
    cases eq
    refine .data (.pap (f := `const) (args := #[]) (vs := #[]) (decl := constDecl) (env := [])
      (t := .tobject) rfl rfl rfl rfl constABI constFlag (by decide)
      ⟨none _,fun _ mem => by simp at mem⟩ rfl
      ⟨fun _ => rfl,fun i mem => (empty rfl i mem).elim⟩ {} (.refl _) (.refl _))
  | 7 =>
    cases eq
    refine .control (.applyTo (x := c) (args := #[.fvar p]) (fn := ptr 1) (vs := #[u])
      (t := .tobject) rfl rfl ⟨rfl,.here (by decide)⟩ ⟨once,fun y mem => ?_⟩
      ⟨rfl,⟨.refl _,fun i mem => (empty rfl i mem).elim⟩⟩)
    simp at mem; subst y
    exact ⟨u,.there (by simp [c,p]) (.here (by decide))⟩
  | 8 =>
    cases eq
    refine .control (.apply rfl (by simp [Reserved,Closed,noSlots]) rfl
      ⟨1,const0,`const,2,#[],constDecl,[(p,u)],rfl,rfl,rfl,rfl,rfl,rfl⟩
      (fields (by simp [h3,on,make0,const0,dead,HeapObject.fields]))
      fun i mem => (empty rfl i mem).elim)
  | 9 =>
    cases eq
    refine .control (.resume (w := ptr 2) rfl
      ⟨rfl,⟨.refl _,fun i mem => (empty rfl i mem).elim⟩⟩)
  | 10 =>
    cases eq
    refine .control (.result (v := ptr 2) (w := ptr 2) ⟨rfl,.here (by decide)⟩ rfl
      ⟨rfl,⟨.refl _,fun i mem => (empty rfl i mem).elim⟩⟩)
  | 11 =>
    cases eq
    exact .control (.reapply ⟨rfl,⟨.refl _,fun i mem => (empty rfl i mem).elim⟩⟩)
  | 12 =>
    cases eq
    refine .control (.apply rfl (by simp [Reserved,Closed,noSlots]) rfl
      ⟨2,const1,`const,2,#[u],constDecl,[(q,u),(p,u)],rfl,rfl,rfl,rfl,rfl,rfl⟩
      (fields (by simp [h4,on,make0,const0,const1,dead,HeapObject.fields]))
      fun i mem => (empty rfl i mem).elim)
  | 13 =>
    cases eq
    refine .control (.enter (d := constDecl) (env := [(q,u),(p,u)]) (t := .tobject)
      (k := .return p) ⟨rfl,rfl,rfl,rfl,rfl⟩ rfl
      ⟨rfl,⟨?_,fun i mem => (empty rfl i mem).elim⟩⟩)
    rw [enters (d := constDecl) rfl (by simp [constDecl])]; exact .refl _
  | 14 =>
    cases eq
    refine .control (.result (v := u) (w := u)
      ⟨rfl,.there (by simp [q,p]) (.here (by decide))⟩ rfl
      ⟨rfl,⟨.refl _,fun i mem => (empty rfl i mem).elim⟩⟩)
  | 15 =>
    cases eq
    refine .control (.resume (w := u) rfl
      ⟨rfl,⟨.refl _,fun i mem => (empty rfl i mem).elim⟩⟩)
  | 16 =>
    cases eq
    refine .control (.result (v := u) (w := u) ⟨rfl,.here (by decide)⟩ rfl
      ⟨rfl,⟨.refl _,fun i mem => (empty rfl i mem).elim⟩⟩)
  | 17 => cases eq; exact .finish
  | _+18 => cases eq

theorem admissible : ExternalOracle.Admissible program deny := by
  constructor
  · intro _ _ _ _ _ _ _ _ _ _ e; cases e
  · intro _ _ _ _ _ _ _ _; rfl

/-- The invariant holds after the excess, the partial and the exact application. -/
example (wf : program.WF .bits32) :
    Owned program (trace 5) (inMain .moved) noSlots ∧
    Owned program (trace 9) (inMake .moved) noSlots ∧
    Owned program (trace 13) (inMain .moved) noSlots :=
  ⟨pathOwned.owned (n := 5) wf admissible (exec 5),
    pathOwned.owned (n := 9) wf admissible (exec 9),
    pathOwned.owned (n := 13) wf admissible (exec 13)⟩

example : Executes program policy deny `main #[u] {} (.terminates #[] 0 (.tagged 0)) :=
  ⟨rfl,_,.finite (n := 18) (exec 18),rfl⟩

/-! The guard. An applied value that is no closure stops the machine. -/
theorem immediate (fr : List (Frame .bits32)) (rt : Runtime .bits32) :
    ShapeGuard program ⟨.apply u #[u],fr,rt⟩ := by
  refine .apply (fun _ pt => nomatch pt) ?_
  rintro ⟨_,_,_,_,_,_,_,is,_⟩
  cases is

example (fr : List (Frame .bits32)) (rt : Runtime .bits32) (next : State .bits32) :
    step program policy deny ⟨.apply u #[u],fr,rt⟩ ≠ .inr next :=
  ShapeGuard.apply_stop (by rintro ⟨_,_,_,_,_,_,_,is,_⟩; cases is) deny next

end Apply

namespace ClosureCheck

/-! The check with closures on small programs. Every parameter and result is
an object word, so every declaration here is a closure target. -/
def f : FVarId := ⟨`f⟩
def g : FVarId := ⟨`g⟩
def h : FVarId := ⟨`h⟩
def k : FVarId := ⟨`k⟩
def o : FVarId := ⟨`o⟩
def p : FVarId := ⟨`p⟩
def q : FVarId := ⟨`q⟩
def r : FVarId := ⟨`r⟩
def t : FVarId := ⟨`t⟩
def v : FVarId := ⟨`v⟩
def xs : FVarId := ⟨`xs⟩
def own (x : FVarId) : Param := ⟨x,x.name,tobject,false⟩
def lend (x : FVarId) : Param := ⟨x,x.name,tobject,true⟩
def fn (name : Name) (ps : Array Param) (body : Code) : Decl :=
  {name,params := ps,levelParams := [],type := tobject,inlineAttr? := none,value := .code body}
def bind (x : FVarId) (e : LCNF.LetValue .impure) (rest : Code) : Code := .let ⟨x,x.name,tobject,e⟩ rest
def inc (x : FVarId) (rest : Code) : Code := .inc x 1 true false rest
def dec (x : FVarId) (rest : Code) : Code := .dec x 1 true false none rest
def result (m : Module) (entry : Name) : String :=
  match checkTier1Closures .bits32 m entry with
  | .ok _ => "ok"
  | .error why => why

/-- Returns its first argument and releases the second. -/
def first : Decl := fn `first #[own p,own q] (dec q (.return p))
/-- Applies a fresh closure partially: the result is a closure again. -/
def make : Decl := fn `make #[own p]
  (bind g (.pap `first #[]) (bind r (.fvar g #[.fvar p]) (.return r)))
/-- An excess application: `make` takes one argument, and its result is
applied exactly to the other. -/
def twice (shares : Bool) : Decl := fn `twice #[own p]
  (let tail := bind g (.pap `make #[]) (bind r (.fvar g #[.fvar p,.fvar p]) (.return r))
   if shares then inc p tail else tail)
def calls (shares : Bool) := Module.ofProgram ⟨#[first,make,twice shares]⟩

#guard result (calls true) `twice == "ok"
#guard result (calls true) `make == "ok"
-- The check without closures rejects it as before.
#guard (match checkTier1Ownership .bits32 (calls true) `twice with
  | .error why => why == "closure" | .ok _ => false)
-- The second use of the argument has no share.
#guard result (calls false) `twice == "application arguments"

/-- A value applied to itself needs one share as the function and one as
the argument. -/
def self (shares : Bool) : Decl := fn `self #[own f]
  (let tail := bind r (.fvar f #[.fvar f]) (.return r)
   if shares then inc f tail else tail)
#guard result (Module.ofProgram ⟨#[self true]⟩) `self == "ok"
#guard result (Module.ofProgram ⟨#[self false]⟩) `self == "application arguments"

def nil : LCNF.CtorInfo := ⟨`List.nil,0,0,0,0⟩
def cons : LCNF.CtorInfo := ⟨`List.cons,1,2,0,0⟩
def pairInfo : LCNF.CtorInfo := ⟨`Prod.mk,0,2,0,0⟩
def pairOf : Decl := fn `pairOf #[own k,own v]
  (.let ⟨o,`o,object,.ctor pairInfo #[.fvar k,.fvar v]⟩ (.return o))
def map : Decl := fn `map #[own f,own xs] (.cases ⟨`List,tobject,xs,#[
  .ctorAlt nil (dec f (.return xs)),
  .ctorAlt cons
    (bind h (.oproj 0 xs) (bind t (.oproj 1 xs) (inc h (inc t (dec xs (inc f
      (bind v (.fvar f #[.fvar h]) (bind r (.fap `map #[.fvar f,.fvar t])
        (.let ⟨o,`o,object,.ctor cons #[.fvar v,.fvar r]⟩ (.return o))))))))))]⟩)
/-- A map over a list with a function that captures the first argument. -/
def mapPairs : Decl := fn `mapPairs #[own k,own xs]
  (bind f (.pap `pairOf #[.fvar k]) (bind r (.fap `map #[.fvar f,.fvar xs]) (.return r)))
def mapping := Module.ofProgram ⟨#[pairOf,map,mapPairs]⟩
#guard checkModule .bits32 mapping
#guard result mapping `mapPairs == "ok"

/-- A closure stored in a constructor. -/
def box : Decl := fn `box #[own k,own xs]
  (bind f (.pap `pairOf #[.fvar k]) (.let ⟨o,`o,object,.ctor cons #[.fvar f,.fvar xs]⟩ (.return o)))
#guard result (Module.ofProgram ⟨#[pairOf,box]⟩) `box == "ok"

/-- The closure is never released. -/
def leak : Decl := fn `leak #[own k,own xs] (bind f (.pap `pairOf #[.fvar k]) (.return xs))
#guard result (Module.ofProgram ⟨#[pairOf,leak]⟩) `leak == "outstanding shares"
/-- A borrowed variable is captured without a share of its own. -/
def capture (shares : Bool) : Decl := fn `capture #[lend k]
  (let tail := bind f (.pap `pairOf #[.fvar k]) (.return f)
   if shares then inc k tail else tail)
#guard result (Module.ofProgram ⟨#[pairOf,capture true]⟩) `capture == "ok"
#guard result (Module.ofProgram ⟨#[pairOf,capture false]⟩) `capture == "closure captures"

/-- A closure target that leaks its second argument. Nothing names it. -/
def bad : Decl := fn `bad #[own p,own q] (.return p)
-- Without an application it is not checked. With one it is, wherever it is.
#guard result (Module.ofProgram ⟨#[pairOf,box,bad]⟩) `box == "ok"
#guard result (Module.ofProgram ⟨#[self true,bad]⟩) `self == "outstanding shares"
#guard result (Module.ofProgram ⟨#[first,make,twice true,bad]⟩) `twice == "outstanding shares"

/-- An import with an erased parameter may be called, also when values are
applied: no closure has an import as its target. -/
def erasing : Decl :=
  {fn `erasing #[⟨k,`k,LCNF.ImpureType.erased,false⟩,own xs] (.return xs) with value := .extern ⟨[]⟩}
def viaImport (applied : Bool) : Decl := fn `viaImport #[own f,own xs]
  (.let ⟨k,`k,LCNF.ImpureType.erased,.erased⟩ (bind r (.fap `erasing #[.fvar k,.fvar xs])
    (if applied then bind v (.fvar f #[.fvar r]) (.return v) else dec f (.return r))))
#guard result (Module.ofProgram ⟨#[erasing,viaImport false]⟩) `viaImport == "ok"
#guard result (Module.ofProgram ⟨#[erasing,viaImport true]⟩) `viaImport == "ok"
/-- A closure over the import itself is rejected. Lean captures a wrapper. -/
def overImport : Decl := fn `overImport #[own xs]
  (bind f (.pap `erasing #[]) (bind r (.fvar f #[.erased,.fvar xs]) (.return r)))
#guard result (Module.ofProgram ⟨#[erasing,overImport]⟩) `overImport == "module"

/-- A scalar is applied. The module check rejects it already, and so does
the body check on its own. -/
def scalar : Decl := fn `scalar #[⟨k,`k,LCNF.ImpureType.uint8,false⟩,own xs]
  (bind r (.fvar k #[.fvar xs]) (.return r))
#guard result (Module.ofProgram ⟨#[scalar]⟩) `scalar == "module"
#guard (match RC.certifyClosures false .bits32 (Module.ofProgram ⟨#[scalar]⟩) `scalar with
  | .error why => why == "applied value is not a closure" | .ok _ => false)

-- A certificate of the present checks still serves assumptions without closures.
example {m : Module} {names : List Name} {t : ImpureType} {body : Code}
    {R : RC.Assumptions .bits32 true} (good : ∀ f ∈ names, RC.Good true .bits32 m names f)
    (checked : RC.Checked true .bits32 m names t [] none [] [] body)
    (calls : ∀ f d t, RC.Listed m names f d t → RC.Callable R m f d.params t) :
    RC.Body R m t [] body [] :=
  checked R (RC.callRules_of_good good calls)
end ClosureCheck

namespace WideCheck
open ClosureCheck

/-! The wider rules: an erased value bound at type `tagged`, and a constant
whose persistent retains come later than its binding. -/
def before (m : Module) (entry : Name) : String :=
  match checkTier1Closures .bits32 m entry with
  | .ok _ => "ok"
  | .error why => why
def wide (m : Module) (entry : Name) : String :=
  match checkTier1Wide .bits32 m entry with
  | .ok _ => "ok"
  | .error why => why

def erasedAt (t : Expr) : Module := Module.ofProgram ⟨#[fn `erasedAt #[own xs]
  (.let ⟨k,`k,t,.erased⟩ (.return xs))]⟩
#guard before (erasedAt LCNF.ImpureType.tagged) `erasedAt == "let representation"
#guard wide (erasedAt LCNF.ImpureType.tagged) `erasedAt == "ok"
#guard wide (erasedAt tobject) `erasedAt == "ok"
-- The context keeps the erased type, so the value may be returned as erased.
def erasedResult : Module := Module.ofProgram ⟨#[{fn `erasedResult #[own xs]
  (.let ⟨k,`k,LCNF.ImpureType.tagged,.erased⟩ (dec xs (.return k))) with type := LCNF.ImpureType.erased}]⟩
#guard wide erasedResult `erasedResult == "ok"
-- The machine faults when an erased value is bound at these types.
#guard wide (erasedAt object) `erasedAt == "module"
#guard wide (erasedAt LCNF.ImpureType.uint8) `erasedAt == "module"
#guard (match RC.certifyClosures true .bits32 (erasedAt object) `erasedAt with
  | .error why => why == "let representation" | .ok _ => false)

/-- A cached constant: a pair of small numbers. -/
def cell : Decl := fn `cell #[]
  (.let ⟨v,`v,LCNF.ImpureType.tagged,.lit (.nat 1)⟩
    (.let ⟨o,`o,object,.ctor pairInfo #[.fvar v,.fvar v]⟩ (.return o)))
def withCell (d : Decl) : Module :=
  Module.ofProgram ⟨#[cell,d]⟩ fun f => if f == `cell then {initClass := .closedLazy} else {}
/-- The constant is retained `n` times after another binding and stored `uses` times. -/
def late (n uses : Nat) : Decl := fn `late #[own xs]
  (.let ⟨k,`k,object,.fap `cell #[]⟩ (.let ⟨v,`v,LCNF.ImpureType.tagged,.lit (.nat 2)⟩
    (.inc k n true true (dec xs
      (.let ⟨o,`o,object,.ctor pairInfo (if uses == 2 then #[.fvar k,.fvar k] else #[.fvar k,.fvar v])⟩
        (.return o))))))
#guard before (withCell (late 2 2)) `late == "constructor arguments"
#guard wide (withCell (late 2 2)) `late == "ok"
-- The count of a permanent cell does not change, so other numbers of retains are harmless as well.
#guard before (withCell (late 1 2)) `late == "constructor arguments"
#guard wide (withCell (late 1 2)) `late == "ok"
#guard wide (withCell (late 3 2)) `late == "ok"
-- A constant is permanent, so one use needs no retain: accepted before, and still.
#guard before (withCell (late 3 1)) `late == "ok"
-- Accepted before with one share, and still.
#guard before (withCell (late 1 1)) `late == "ok"
#guard wide (withCell (late 1 1)) `late == "ok"
/-- A persistent retain gives no share of a value that is not a constant. -/
def param : Decl := fn `param #[own xs,own k]
  (.let ⟨v,`v,LCNF.ImpureType.tagged,.lit (.nat 2)⟩ (.inc k 2 true true (dec xs
    (.let ⟨o,`o,object,.ctor pairInfo #[.fvar k,.fvar k]⟩ (.return o)))))
#guard (match RC.certifyClosures true .bits32 (Module.ofProgram ⟨#[param]⟩) `param with
  | .error why => why == "constructor arguments" | .ok _ => false)
/-- The retains differ between the arms, so no exact number of shares fits both. -/
def arms : Decl := fn `arms #[own xs]
  (.let ⟨k,`k,object,.fap `cell #[]⟩ (.cases ⟨`List,tobject,xs,#[
    .ctorAlt nil (.inc k 2 true true (.let ⟨o,`o,object,.ctor pairInfo #[.fvar k,.fvar k]⟩ (.return o))),
    .ctorAlt cons (dec xs (.inc k 1 true true (.return k)))]⟩))
#guard before (withCell arms) `arms == "constructor arguments"
#guard wide (withCell arms) `arms == "ok"

/-! Local values at erased parameters. The wrapper is the one that Lean emits
for a function whose closure has type arguments. -/
def lax (m : Module) (entry : Name) : String :=
  match checkTier1Erased .bits32 m entry with
  | .ok _ => "ok"
  | .error why => why
/-- The first error of the last check alone. -/
def laxAlone (m : Module) (entry : Name) : String :=
  match RC.certifyClosures true .bits32 m entry (lax := true) with
  | .ok _ => "ok"
  | .error why => why
def ty (x : FVarId) (t : Expr) (borrow : Bool := false) : Param := ⟨x,x.name,t,borrow⟩
def erasedType : Expr := LCNF.ImpureType.erased
def void : Expr := LCNF.ImpureType.void

/-- `Id.instMonad._lam_1`: two type arguments, two borrowed values. -/
def lam (t : Expr := erasedType) (borrow : Bool := false) : Decl :=
  fn `lam #[ty k t borrow,ty v t,lend p,lend q] (inc p (.return p))
/-- `Id.instMonad._lam_1._boxed`, with some code after the call. -/
def boxed (after : Code → Code := id) (args : Array FVarId := #[k,v,p,q]) : Decl :=
  fn `boxed #[own k,own v,own p,own q]
    (bind r (.fap `lam (args.map .fvar)) (after (dec q (dec p (.return r)))))
/-- Builds the closure and applies it. -/
def applied : Decl := fn `applied #[own p,own q]
  (bind g (.pap `boxed #[]) (bind r (.fvar g #[.erased,.erased,.fvar p,.fvar q]) (.return r)))
def wrapped (d e : Decl) : Module := Module.ofProgram ⟨#[d,e,applied]⟩

#guard checkModule .bits32 (wrapped lam boxed)
#guard before (wrapped lam boxed) `applied == "call arguments"
#guard wide (wrapped lam boxed) `applied == "call arguments"
#guard lax (wrapped lam boxed) `applied == "ok"
#guard lax (wrapped lam boxed) `boxed == "ok"
#guard lax (wrapped (lam void) boxed) `applied == "ok"
-- Entries that the wider rules accept stay accepted.
#guard lax (withCell (late 2 2)) `late == "ok"

-- The share of a borrowed argument of type `tobject` stays with the caller, which loses it here.
def loses : Decl := fn `boxed #[own k,own v,own p,own q]
  (bind r (.fap `lam #[.fvar k,.fvar v,.fvar p,.fvar q]) (dec p (.return r)))
#guard lax (wrapped lam loses) `applied == "call arguments"
#guard laxAlone (wrapped lam loses) `applied == "outstanding shares"
-- At parameters of type `tobject` nothing changes: a borrowed one leaves the share, an owned one takes it.
def plainLam : Decl := fn `lam #[lend k,own v,lend p,lend q] (inc p (dec v (.return p)))
#guard laxAlone (wrapped plainLam boxed) `applied == "outstanding shares"
#guard laxAlone (wrapped plainLam (boxed (dec k))) `applied == "ok"

-- The argument is spent. A later use has no share, whatever it does.
#guard laxAlone (wrapped lam (boxed (dec k))) `applied == "release without ownership"
#guard laxAlone (wrapped lam (boxed (inc k ∘ dec k))) `applied == "retain after move"
#guard laxAlone (wrapped lam (boxed id #[k,k,p,q])) `applied == "call arguments"
-- With a second share the value may be used again.
def again (after : Code → Code) : Decl := fn `boxed #[own k,own v,own p,own q]
  (inc k (bind r (.fap `lam #[.fvar k,.fvar v,.fvar p,.fvar q]) (after (dec q (dec p (.return r))))))
#guard laxAlone (wrapped lam (again (dec k))) `applied == "ok"
#guard laxAlone (wrapped lam (again id)) `applied == "outstanding shares"
-- An erased parameter that is borrowed takes no share, so the caller still releases it.
#guard laxAlone (wrapped (lam erasedType true) (boxed (dec k))) `applied == "ok"
#guard laxAlone (wrapped (lam erasedType true) boxed) `applied == "outstanding shares"

/-- A value of type `object` is a heap reference, so this call cannot continue. -/
def pointer (t : Expr) : Decl := fn `boxed #[ty k t,own v,own p,own q]
  (bind r (.fap `lam #[.fvar k,.fvar v,.fvar p,.fvar q]) (dec q (dec p (.return r))))
#guard laxAlone (wrapped lam (pointer object)) `boxed == "call arguments"
#guard laxAlone (wrapped lam (pointer LCNF.ImpureType.tagged)) `boxed == "ok"
#guard laxAlone (wrapped lam (pointer LCNF.ImpureType.uint8)) `boxed == "call arguments"

-- An import gets its arguments themselves, so the rule does not apply to it.
def foreignLam : Decl := {lam with value := .extern ⟨[]⟩}
#guard laxAlone (Module.ofProgram ⟨#[foreignLam,boxed]⟩) `boxed == "call arguments"

/-- A type argument that is captured. -/
def ignoring : Decl := fn `ignoring #[ty k erasedType,own xs] (.return xs)
def captures : Decl := fn `captures #[own k] (bind f (.pap `ignoring #[.fvar k]) (.return f))
#guard wide (Module.ofProgram ⟨#[ignoring,captures]⟩) `captures == "closure captures"
#guard lax (Module.ofProgram ⟨#[ignoring,captures]⟩) `captures == "ok"

/-- The rule does not extend to jumps: a jump certifies that the argument of
an erased parameter is the erased value. -/
def jumps : Decl := fn `jumps #[own k,own xs]
  (.jp ⟨f,`f,#[ty v erasedType],tobject,.return xs⟩ (.jmp f #[.fvar k]))
#guard laxAlone (Module.ofProgram ⟨#[jumps]⟩) `jumps == "jump arguments"

/-! What the machine does. An immediate value binds, and the callee gets the
erased value. A heap reference ends the run, by the guard of the call. -/
def small : Value .bits32 := .object (.tagged 5 (by decide))
def callLam (first : Value .bits32) : State .bits32 :=
  ⟨.call `lam #[first,.erased,small,small],[],{}⟩
def erasedPolicy : ExclusivityPolicy .bits32 := stickyRcPolicy .bits32
def refuse : ExternalOracle .bits32 := fun _ _ _ => .refuse ""
#guard (match step (wrapped lam boxed) erasedPolicy refuse (callLam small) with
  | .inr ⟨.code sc _,_,_⟩ => (sc.env.lookup k).any fun | .erased => true | _ => false
  | _ => false)
#guard (match step (wrapped lam boxed) erasedPolicy refuse (callLam (.object (.heap 0))) with
  | .inl (.goesWrong _) => true
  | _ => false)

example : ShapeGuard (wrapped lam boxed) (callLam (.object (.heap 0))) :=
  .argument (d := lam) rfl (.here (t := .erased) rfl (by simp) rfl rfl)

/-- Why this check has its own statement. At the call the binding facts of
`wide_preservation` say that an argument for an erased parameter is the erased
value. The wrapper may hold a small number there. -/
example (fr : List (Frame .bits32)) (rt : Runtime .bits32) (rest : Code) :
    ¬ RC.Represented (wrapped lam boxed)
      ⟨.code {env := [(k,small),(v,small),(p,small),(q,small)]}
        (bind r (.fap `lam #[.fvar k,.fvar v,.fvar p,.fvar q]) rest),fr,rt⟩ true := by
  rintro ⟨⟨d,vs,used,tier,found,mapped,pass⟩,_⟩
  cases (show some lam = some d from found)
  rw [Array.mapM_eq_mapM_toList] at mapped
  cases (show Except.ok #[small,small,small,small] = Except.ok vs from mapped)
  have h := RC.Passed.head (ps := lam.params.toList.tail) (p := ty k erasedType) pass
  cases tier <;> cases h.1 .erased rfl
/-! The arm of a constructor knows the representation of the scrutinee. Lean
omits the retain and the release of a value without fields. -/
/-- The first error of the wider rules alone. -/
def wideAlone (d : Decl) (more : Array Decl := #[]) : String :=
  match RC.certifyClosures true .bits32 (Module.ofProgram ⟨more.push d⟩) d.name with
  | .ok _ => "ok"
  | .error why => why
def verdicts (d : Decl) (more : Array Decl := #[]) : String × String :=
  let m := Module.ofProgram ⟨more.push d⟩
  (before m d.name,wide m d.name)
def noFields : LCNF.CtorInfo := ⟨`none,0,0,0,0⟩
def oneField : LCNF.CtorInfo := ⟨`some,1,1,0,0⟩
/-- A cell with a scalar field only. -/
def oneScalar : LCNF.CtorInfo := ⟨`word,1,0,0,8⟩
def split (x : FVarId) (none some : Code) (info : LCNF.CtorInfo := oneField) : Code :=
  .cases ⟨`Option,tobject,x,#[.ctorAlt noFields none,.ctorAlt info some]⟩
/-- Any result that owns nothing. -/
def done (x : FVarId := r) : Code := .let ⟨x,x.name,LCNF.ImpureType.tagged,.lit (.nat 0)⟩ (.return x)
/-- The unchecked forms, for a value known to be a cell. -/
def decRef (x : FVarId) (n : Nat) (rest : Code) : Code := .dec x 1 false false (some n) rest
def incRef (x : FVarId) (rest : Code) : Code := .inc x 1 false false rest

/-- `List.tail`: the borrowed argument is returned where it has no fields. -/
def tail (cell : Code := bind t (.oproj 0 k) (inc t (.return t))) : Decl :=
  fn `tail #[lend k] (split k (.return k) cell)
#guard verdicts tail == ("return without ownership","ok")
#guard wideAlone (tail (.return k)) == "return without ownership"

/-- The owned argument is released only where it has fields. -/
def drops (cell : Code) (bare : Code := done v) (info : LCNF.CtorInfo := oneField) : Decl :=
  fn `drops #[own k] (split k bare cell info)
#guard verdicts (drops (decRef k 1 done)) == ("outstanding shares","ok")
#guard verdicts (drops (incRef k (decRef k 1 (decRef k 1 done)))) == ("outstanding shares","ok")
#guard verdicts (drops (decRef k 0 done) (info := oneScalar)) == ("outstanding shares","ok")
#guard wideAlone (drops done) == "outstanding shares"
#guard wideAlone (drops done (info := oneScalar)) == "outstanding shares"
#guard wideAlone (drops (decRef k 1 (decRef k 1 done))) == "release without ownership"
#guard wideAlone (drops (decRef k 1 done) (incRef k (done v))) == "retain representation"
-- A checked release of a value without fields does nothing, and is accepted as before.
#guard verdicts (drops (dec k done) (dec k (done v))) == ("ok","ok")

/-- The default arm knows nothing, even when one constructor is left. -/
def dropsDefault : Decl := fn `dropsDefault #[own k]
  (.cases ⟨`Option,tobject,k,#[.ctorAlt oneField (decRef k 1 done),.default (done v)]⟩)
#guard wideAlone dropsDefault == "outstanding shares"

/-- A new value of the same name is not the scrutinee. -/
def shadows : Decl := fn `shadows #[own k,own q]
  (split k (.let ⟨k,`k,object,.ctor oneField #[.fvar q]⟩ (dec k (dec k done))) (dec k (dec q done)))
#guard wideAlone shadows == "release without ownership"

/-- The value goes to a join point, which owns its parameter once. -/
def joins (body : Code := .return p) : Decl := fn `joins #[own k]
  (.jp ⟨h,`h,#[own p],tobject,body⟩ (split k (.jmp h #[.fvar k]) (.jmp h #[.fvar k])))
#guard verdicts joins == ("ok","ok")
#guard wideAlone (joins (dec p (dec p done))) == "release without ownership"
/-- A join point checked in both contexts. Its retain is checked. -/
def after : Decl := fn `after #[lend k]
  (.jp ⟨h,`h,#[],tobject,inc k (.return k)⟩ (split k (.jmp h #[]) (.jmp h #[])))
#guard verdicts after == ("ok","ok")
/-- What an arm knows is kept in the join point that it enters. -/
def afterBare : Decl := fn `afterBare #[lend k]
  (.jp ⟨h,`h,#[],tobject,.return k⟩ (split k (.jmp h #[]) (inc k (.return k))))
#guard verdicts afterBare == ("return without ownership","ok")

/-- A scalar scrutinee is typed already. -/
def enum : Decl := fn `enum #[ty k LCNF.ImpureType.uint8]
  (.cases ⟨`Bool,tobject,k,#[.ctorAlt noFields done,.default (done v)]⟩)
#guard verdicts enum == ("ok","ok")

/-- The representation can also reject a body: here the arm without fields
returns the value at type `object`, which ends the run. The attempt without it
keeps the body. -/
def returns : Code := .cases ⟨`Option,object,k,#[.ctorAlt noFields (.return k),.ctorAlt oneField (.return k)]⟩
def narrows : Decl := {fn `narrows #[own k] returns with type := object}
#guard verdicts narrows == ("ok","ok")
#guard wideAlone narrows == "ok"
def reason {P : Prop} : RC.CheckResult P → String | .ok _ => "ok" | .error why => why
#guard reason (RC.runCodeCheck (mode := ⟨true,false,true,false,true,false⟩) true .bits32
  (Module.ofProgram ⟨#[narrows]⟩) [`narrows] .object [⟨k,.tobject,.own 0⟩] returns) == "return type"
-- The rule serves the check with local values at erased parameters as well.
#guard laxAlone (Module.ofProgram ⟨#[tail]⟩) `tail == "ok"
/-! A field that was read stays borrowed while its parent is held, also across
literals, cases, releases of other values and calls of imports. -/
def foreign (name : Name) (ps : Array Param) : Decl := {fn name ps done with value := .extern ⟨[]⟩}
def reads : Decl := foreign `reads #[lend p]
/-- An import that reads the first argument and takes the second. -/
def takes : Decl := foreign `takes #[lend p,own q]
def ask (x y : FVarId) (rest : Code) : Code := bind x (.fap `reads #[.fvar y]) rest
def give (x y z : FVarId) (rest : Code) : Code := bind x (.fap `takes #[.fvar y,.fvar z]) rest
def field (x y : FVarId) (rest : Code) : Code := bind x (.oproj 0 y) rest
def number (x : FVarId) (rest : Code) : Code := .let ⟨x,x.name,LCNF.ImpureType.tagged,.lit (.nat 1)⟩ rest
def lasts (ps : Array Param) (body : Code) : String × String := verdicts (fn `lasts ps body) #[reads,takes]
def lastsAlone (ps : Array Param) (body : Code) : String := wideAlone (fn `lasts ps body) #[reads,takes]

#guard lasts #[lend k] (field t k (ask r t (.return r))) == ("ok","ok")
#guard lasts #[lend k,own q] (dec q (field t k (ask r t (.return r)))) == ("ok","ok")
#guard lasts #[own k] (field t k (ask r t (dec k (.return r)))) == ("ok","ok")
-- Used again after the call, retained late, and with a literal in between.
#guard lasts #[own k] (field t k (ask r t (number v (ask p t (inc t (dec k (dec r (dec p (.return t))))))))) ==
  ("ok","ok")
#guard lasts #[own k,own q] (field t k (dec q (ask r t (dec k (.return r))))) == ("ok","ok")
-- A field of a field.
#guard lasts #[lend k,own xs] (dec xs (field t k (field q t (ask r q (.return r))))) == ("ok","ok")
-- An erased argument.
#guard verdicts (fn `lasts #[lend k,own q] (dec q (field t k (bind r (.fap `sized #[.erased,.fvar t]) (.return r)))))
  #[foreign `sized #[ty v erasedType,lend p]] == ("ok","ok")
-- The loan does not outlive the last share of its parent.
#guard lastsAlone #[own k] (field t k (dec k (ask r t (.return r)))) == "call arguments"
#guard lastsAlone #[own k] (field t k (ask r t (dec k (inc t (dec r (.return t)))))) == "retain after move"
#guard lasts #[own k] (inc k (field t k (dec k (ask r t (dec k (.return r)))))) == ("ok","ok")
-- Nor the last share of a parent of its parent, unless the parent has a share of its own.
#guard lastsAlone #[own k] (field t k (field q t (dec k (ask r q (.return r))))) == "call arguments"
#guard lasts #[own k] (field t k (inc t (field q t (dec k (ask r q (dec t (.return r))))))) == ("ok","ok")
#guard lastsAlone #[own k] (field t k (inc t (field q t (dec t (dec k (ask r q (.return r))))))) == "call arguments"
-- The same call takes the parent.
#guard lastsAlone #[own k] (field t k (give r t k (.return r))) == "call arguments"
#guard lastsAlone #[own k] (field t k (field q t (give r q k (.return r)))) == "call arguments"
#guard lasts #[own k] (inc k (field t k (give r t k (ask p t (dec k (dec p (.return r))))))) == ("ok","ok")
#guard lastsAlone #[own k] (inc k (field t k (give r t k (dec k (ask p t (dec p (.return r))))))) == "call arguments"
-- The same object once lent and once given: the caller needs a second share.
#guard lastsAlone #[own k] (give r k k (.return r)) == "loan across move"
#guard lasts #[own k] (inc k (give r k k (dec k (.return r)))) == ("ok","ok")
-- A loan has no share to give, to release, or to return.
#guard lastsAlone #[own k,own q] (field t k (give r q t (dec q (dec k (.return r))))) == "call arguments"
#guard lastsAlone #[lend k] (field t k (ask r t (dec t (.return r)))) == "release without ownership"
#guard lastsAlone #[lend k] (field t k (ask r t (dec r (.return t)))) == "return without ownership"
#guard lastsAlone #[own k] (field t k (inc t (ask r t (dec k (.return r))))) == "outstanding shares"
-- Each arm has its own loans.
#guard lasts #[own k,lend v] (field t k (split v (dec k (done p)) (ask r t (dec k (.return r))))) ==
  ("ok","ok")
#guard lastsAlone #[own k,lend v] (field t k (split v (dec k (ask r t (.return r))) (ask r t (dec k (.return r))))) ==
  "call arguments"
-- An arm that binds the parent's name again: the loan of the old one is not kept.
#guard lastsAlone #[own k,own q,lend v] (field t k (split v
    (.let ⟨k,`k,object,.ctor oneField #[.fvar q]⟩ (ask r t (dec k (.return r)))) (dec q (dec k (done p))))) ==
  "call arguments"
#guard lastsAlone #[own k,lend v] (field t k (split v (number k (ask r t (.return r))) (dec k (done p)))) ==
  "call arguments"
-- A name bound again to a field of the new parent is a loan from that one.
#guard lastsAlone #[own k,own q] (field t k (field t q (dec q (ask r t (dec k (.return r)))))) == "call arguments"
-- A panic is not a call of an import. A call of a declaration with a body and a construction keep the loans.
#guard wideAlone (fn `lasts #[lend k,own q] (dec q (field t k (bind r (.fap `panicCore #[.fvar t]) (.return r)))))
  #[foreign `panicCore #[lend p]] == "panicCore parameters"

/-! The panic report consumes its message and returns the default, which it borrows. -/
def panicDecl : Decl :=
  {fn `panicCore #[ty k erasedType,lend v,ty p object] done with type := tobject, value := .extern ⟨[]⟩}
def reporting (after : Code → Code) (def_ : Param := lend v) : Decl := fn `reporting #[def_,ty p object]
  (bind r (.fap `panicCore #[.erased,.fvar v,.fvar p]) (after (.return r)))
#guard wideAlone (reporting id) #[panicDecl] == "ok"
-- An owned default stays with the caller, which releases it.
#guard wideAlone (reporting (dec v) (own v)) #[panicDecl] == "ok"
#guard wideAlone (reporting id (own v)) #[panicDecl] == "outstanding shares"
-- The message is gone.
#guard wideAlone (reporting (dec p)) #[panicDecl] == "release without ownership"
-- The declaration must be the one that the machine reports.
#guard wideAlone (reporting id) #[{panicDecl with params := #[ty k erasedType,own v,ty p object]}] == "panicCore default"
#guard wideAlone (reporting id) #[{panicDecl with params := #[ty k erasedType,lend v,lend p]}] == "panicCore message"

/-- The certificate, evaluated by the kernel. -/
example : (RC.certify true .bits32 (Module.ofProgram ⟨#[panicDecl,reporting id]⟩) `reporting).isOk = true := by
  decide +kernel
#guard wideAlone (fn `lasts #[lend k,own q] (dec q (field t k (bind r (.fap `body #[.fvar t]) (.return r)))))
  #[fn `body #[lend p] (inc p (.return p))] == "ok"
#guard lastsAlone #[lend k,own q] (field t k (.let ⟨o,`o,object,.ctor oneField #[.fvar q]⟩
  (ask r t (dec o (.return r))))) == "ok"

/-! An element read through an import with a borrowed result is a loan from the
array, and from the default if there is one. -/
def nothing (x : FVarId) : Param := ty x erasedType
def getAt : Decl := foreign `Array.getInternalBorrowed #[nothing o,lend k,lend v,nothing p]
def getOr : Decl := foreign `Array.get!InternalBorrowed #[nothing o,lend q,lend k,lend v]
/-- `x` is the element of `y` at `i`. -/
def item (x y i : FVarId) (rest : Code) : Code :=
  bind x (.fap `Array.getInternalBorrowed #[.erased,.fvar y,.fvar i,.erased]) rest
def itemOr (x : FVarId) (fallback : Arg) (y i : FVarId) (rest : Code) : Code :=
  bind x (.fap `Array.get!InternalBorrowed #[.erased,fallback,.fvar y,.fvar i]) rest
def items (ps : Array Param) (body : Code) : String × String :=
  verdicts (fn `items ps body) #[reads,takes,getAt,getOr]
def itemsAlone (ps : Array Param) (body : Code) : String :=
  wideAlone (fn `items ps body) #[reads,takes,getAt,getOr]
def only : String × String := ("borrowed import result","ok")

-- Read, release the index, retain the element, release the array.
#guard items #[own k,own v] (item t k v (dec v (inc t (dec k (.return t))))) == only
#guard items #[lend k,lend v] (item t k v (inc t (.return t))) == only
-- The array is a field, and it is an element.
#guard items #[own k,own v] (field xs k (item t xs v (dec v (inc t (dec k (.return t)))))) == only
#guard items #[own k,own v] (item xs k v (item t xs v (dec v (inc t (dec k (.return t)))))) == only
-- A field of the element, and an import that reads it.
#guard items #[own k,own v] (item t k v (field q t (ask r q (dec v (dec k (.return r)))))) == only
-- Another share of the array backs the loan.
#guard items #[own k,own v] (inc k (item t k v (dec k (dec v (inc t (dec k (.return t))))))) == only
#guard items #[own k,own q,lend v] (item t k v (give r t q (inc t (dec k (dec r (.return t)))))) == only
-- The array ends first, by a release or by a call, also as a field or an element of what ended.
#guard itemsAlone #[own k,lend v] (item t k v (dec k (inc t (.return t)))) == "retain after move"
#guard itemsAlone #[own k,lend v] (item t k v (dec k (ask r t (.return r)))) == "call arguments"
#guard itemsAlone #[own k,lend q,lend v] (item t k v (give r q k (inc t (dec r (.return t))))) == "retain after move"
#guard itemsAlone #[own k,lend v] (item t k v (give r t k (.return r))) == "call arguments"
#guard itemsAlone #[own k,lend v] (field xs k (item t xs v (dec k (inc t (.return t))))) == "retain after move"
#guard itemsAlone #[own k,lend v] (item xs k v (item t xs v (dec k (inc t (.return t))))) == "retain after move"
#guard itemsAlone #[own k,lend v] (item t k v (field q t (dec k (inc q (.return q))))) == "retain after move"
#guard itemsAlone #[own k,lend v] (dec k (item t k v (inc t (.return t)))) == "owned argument of a lending import"
-- The loan has no share to return, to give or to release, and a retain gives one.
#guard itemsAlone #[lend k,lend v] (item t k v (.return t)) == "return without ownership"
#guard itemsAlone #[lend k,lend v] (item t k v (give r k t (.return r))) == "call arguments"
#guard itemsAlone #[lend k,lend v] (item t k v (dec t (done r))) == "release without ownership"
#guard itemsAlone #[lend k,lend v] (item t k v (inc t (dec t (dec t (done r))))) == "release without ownership"
#guard itemsAlone #[lend k,lend v] (item t k v (inc t (done r))) == "outstanding shares"
#guard itemsAlone #[own k,lend v] (item t k v (inc t (.return t))) == "outstanding shares"
-- Each arm has its own loans.
#guard items #[own k,lend v,lend o] (item t k v (split o (dec k (done r)) (inc t (dec k (.return t))))) == only
#guard itemsAlone #[own k,lend v,lend o] (item t k v (split o (dec k (inc t (.return t))) (inc t (dec k (.return t))))) ==
  "retain after move"
-- The default is a second parent, whatever the read returns.
#guard items #[own k,own q,own v] (itemOr t (.fvar q) k v (dec v (inc t (dec q (dec k (.return t)))))) == only
#guard items #[own k,own v] (itemOr t .erased k v (dec v (inc t (dec k (.return t))))) == only
#guard itemsAlone #[own k,own q,lend v] (itemOr t (.fvar q) k v (dec q (inc t (dec k (.return t))))) == "retain after move"
#guard itemsAlone #[own k,own q,lend v] (itemOr t (.fvar q) k v (dec k (inc t (dec q (.return t))))) == "retain after move"
#guard itemsAlone #[own k,lend v] (itemOr t .erased k v (dec k (inc t (.return t)))) == "retain after move"
#guard itemsAlone #[own k,own xs,lend v] (field q k (itemOr t (.fvar q) xs v (dec k (inc t (dec xs (.return t)))))) ==
  "retain after move"
-- The caller holds a parent that the element hides. A new value of the array's name is not the parent.
#guard itemsAlone #[lend k,lend v] (item k k v (inc k (.return k))) == "ok"
#guard itemsAlone #[lend k,lend q,lend v] (itemOr q (.fvar q) k v (inc q (.return q))) == "ok"
#guard itemsAlone #[lend q,own k,lend v] (item t k v (dec k (field k q (inc t (.return t))))) == "retain after move"
#guard itemsAlone #[own q,own k,lend v] (item t k v (number k (dec q (inc t (.return t))))) == "retain after move"
-- An array that the import takes would be consumed by the read.
#guard wideAlone (fn `items #[own k,lend v] (item t k v (inc t (.return t))))
  #[foreign `Array.getInternalBorrowed #[nothing o,own k,lend v,nothing p]] == "owned argument of a lending import"
#guard wideAlone {fn `items #[lend k,lend v] (.let ⟨t,`t,object,.fap `Array.getInternalBorrowed
  #[.erased,.fvar k,.fvar v,.erased]⟩ (inc t (.return t))) with type := object} #[getAt] == "import result"
-- The import itself is no entry.
#guard wideAlone getAt == "borrowed import result"
-- The public check and the check with closures reject every such program as before.
#guard (match checkTier1Ownership .bits32 (Module.ofProgram ⟨#[getAt,
  fn `items #[lend k,lend v] (item t k v (inc t (.return t)))]⟩) `items with
  | .ok _ => false | .error why => why == "borrowed import result")
/-! An object that was built in place, or its copy, enters a join that goes on:
the shape of `List.reverse`. -/
def y : FVarId := ⟨`y⟩
def z : FVarId := ⟨`z⟩
def c : FVarId := ⟨`c⟩
def yes : LCNF.CtorInfo := ⟨`true,1,0,0,0⟩
def twoFields : LCNF.CtorInfo := ⟨`cons,1,2,0,0⟩
def flag (x : FVarId) (no yesArm : Code) : Code :=
  .cases ⟨`Bool,tobject,x,#[.ctorAlt noFields no,.ctorAlt yes yesArm]⟩
def second (x y : FVarId) (rest : Code) : Code := bind x (.oproj 1 y) rest
/-- The tail is an owned field on both paths, because the exclusive path replaces it. -/
def slow : Code := inc t (inc h (dec k (.jmp f #[.erased,.fvar c])))
/-- `body` receives the new cell as `p`; the old tail is `t`. -/
def turn (body : Code) (fast : Code := .oset y 1 (.fvar q) (.jmp g #[.fvar y])) (copied : Code := slow) : Decl :=
  fn `turn #[own k,own q] (split k (.return q) (info := twoFields)
    (field h k (second t k
      (.jp ⟨f,`f,#[own y,⟨z,`z,LCNF.ImpureType.uint8,false⟩],tobject,
          .jp ⟨g,`g,#[{own p with type := object}],tobject,body⟩
            (flag z fast (.let ⟨o,`o,object,.ctor twoFields #[.fvar h,.fvar q]⟩ (.jmp g #[.fvar o])))⟩
        (.let ⟨c,`c,LCNF.ImpureType.uint8,.isShared k⟩
          (flag c (.jmp f #[.fvar k,.fvar c]) copied))))))
def onward (x y : FVarId) : Code := bind r (.fap `turn #[.fvar x,.fvar y]) (.return r)
#guard verdicts (turn (onward t p)) == ("outstanding shares","ok")
#guard verdicts (turn (dec t (dec p done))) == ("outstanding shares","ok")
-- Each share is used once: the new cell and the old tail are both owned.
#guard wideAlone (turn (onward t t)) == "call arguments"
#guard wideAlone (turn (onward p p)) == "call arguments"
#guard wideAlone (turn (dec t done)) == "outstanding shares"
#guard wideAlone (turn (dec p done)) == "outstanding shares"
#guard wideAlone (turn (dec t (dec p (dec p done)))) == "release without ownership"
-- The head stays in the cell, so the join does not own it.
#guard wideAlone (turn (dec h (onward t p))) == "release without ownership"
-- The cell that enters the join must have its field back, and the copy must own the tail.
#guard wideAlone (turn (onward t p) (fast := .jmp g #[.fvar y])) == "call arguments"
#guard wideAlone (turn (onward t p) (fast := .oset y 0 (.fvar q) (.jmp g #[.fvar y]))) == "call arguments"
#guard wideAlone (turn (onward t p) (copied := inc h (dec k (.jmp f #[.erased,.fvar c])))) == "call arguments"
-- The checks without closures reject the program as before.
#guard (match checkTier1Ownership .bits32 (Module.ofProgram ⟨#[turn (onward t p)]⟩) `turn with
  | .ok _ => false | .error _ => true)
/-! A constant that is only read. Lean retains it nowhere and releases it nowhere. -/
def constantsOf (ds : Array Decl) : Module :=
  Module.ofProgram ⟨#[cell,reads,takes] ++ ds⟩ fun f => if f == `cell then {initClass := .closedLazy} else {}
def getCell (x : FVarId) (rest : Code) : Code := .let ⟨x,x.name,object,.fap `cell #[]⟩ rest
def looks (ps : Array Param) (body : Code) : Decl := fn `looks ps body
def looked (ps : Array Param) (body : Code) : String × String :=
  let m := constantsOf #[looks ps body]
  (before m `looks,wide m `looks)
def unpaid : String × String := ("outstanding shares","ok")
#guard looked #[lend q] (getCell k (ask v k (.return v))) == unpaid
-- Read again after a call of a declared function.
#guard looked #[own q] (getCell k (ask v k (dec v (bind r (.fap `looks #[.fvar q]) (dec r (ask t k (.return t))))))) == unpaid
-- Read in a join that is entered from two arms, one of which retains and stores the constant.
#guard looked #[own xs] (getCell k (.jp ⟨h,`h,#[own p],tobject,dec p (ask v k (.return v))⟩
  (split xs (.jmp h #[.fvar k]) (dec xs (.inc k 1 true true (.jmp h #[.fvar k])))))) == ("call arguments","ok")
-- Returned after a read.
#guard looked #[lend q] (getCell k (ask v k (dec v (.return k)))) == ("ok","ok")
-- A parameter or a new object is not permanent: its share must be released, once.
#guard (looked #[own q] (ask v q (.return v))).2 == "outstanding shares"
#guard (looked #[own q] (inc q (inc q (ask v q (.return v))))).2 == "outstanding shares"
#guard (looked #[own q] (dec q (dec q (.return q)))).2 == "release without ownership"
def lookedAlone (ps : Array Param) (body : Code) : String :=
  match RC.certifyClosures true .bits32 (constantsOf #[looks ps body]) `looks with
  | .ok _ => "ok"
  | .error why => why
#guard lookedAlone #[own q] (getCell k (ask v k (.let ⟨k,`k,object,.ctor pairInfo #[.fvar q,.erased]⟩ (.return v)))) ==
  "outstanding shares"
-- What the constant went into is not permanent either.
#guard lookedAlone #[lend q] (getCell k (.let ⟨o,`o,object,.ctor pairInfo #[.fvar k,.fvar k]⟩ (ask v k (.return v)))) ==
  "outstanding shares"
-- More shares than an exact count can hold.
#guard decide (maxExactRC ≤ RC.plenty)
-- The public check rejects the program as before.
#guard (match checkTier1Ownership .bits32 (constantsOf #[looks #[lend q] (getCell k (ask v k (.return v)))]) `looks with
  | .ok _ => false | .error why => why == "outstanding shares")
end WideCheck

/-! A case distinction checks the representation both ways. Lean omits the
release of a value without fields, so a cell in that arm would be lost. -/
namespace TypedCases
open ClosureCheck
def bare : LCNF.CtorInfo := {name := `bare,cidx := 0,size := 0,usize := 0,ssize := 0}
def full : LCNF.CtorInfo := {name := `full,cidx := 0,size := 1,usize := 0,ssize := 0}
def pick (info : LCNF.CtorInfo) : Decl := fn `pick #[own xs]
  (.cases ⟨`pick,tobject,xs,#[.ctorAlt info (bind r .erased (.return r))]⟩)
def cell : Heap .bits32 := #[{object := .ctor ⟨0,#[.erased],#[],#[]⟩}]
def wrong (info : LCNF.CtorInfo) (x : Value .bits32) : Bool :=
  let m := Module.ofProgram ⟨#[pick info]⟩
  match atTime m (stickyRcPolicy .bits32) (fun _ _ _ => .refuse "") (start m `pick #[x] {heap := cell}) 9 with
  | .inl (.goesWrong _) => true
  | _ => false
#guard wrong bare (.object (.heap 0))
#guard !wrong full (.object (.heap 0))
#guard !wrong bare (.object (.tagged 0 (by decide)))
#guard wrong full (.object (.tagged 0 (by decide)))
end TypedCases

/-! ## Arguments of private primitives -/

namespace TypedArguments

private def cells : Heap .bits32 :=
  #[{object := .string "abc"},{object := .natural (2^40)},{object := .array #[.object (.tagged 7 (by decide))]},
    {object := .byteArray ⟨#[1,2]⟩},{object := .string "é"}]
private def num (n : Nat) (h : n ≤ WordSize.bits32.maxTaggedPayload := by decide) : Value .bits32 :=
  .object (.tagged n h)
private def asked (f : Name) (args : List (Value .bits32)) (pub := false) : Bool :=
  Request.typed ⟨f,#[],.object,args.toArray,pub,⟨[]⟩,.owned⟩ cells

#guard asked ``Nat.add [num 1,ptr 1]
#guard !asked ``Nat.add [num 1,ptr 0]
#guard !asked ``Nat.add [num 1,.erased]
#guard !asked ``Nat.add [num 1]
#guard asked ``Nat.add [num 1,ptr 0] (pub := true)
#guard asked `unknown [ptr 0]
#guard asked ``String.length [ptr 0]
#guard !asked ``String.length [num 3]
#guard asked `Array.size [.erased,ptr 2]
#guard !asked `Array.size [.erased,ptr 0]
-- The erased proof of the bound still holds.
#guard asked `Array.getInternal [.erased,ptr 2,num 0,.erased]
#guard !asked `Array.getInternal [.erased,ptr 2,num 1,.erased]
#guard !asked `Array.getInternal [.erased,ptr 2,ptr 1,.erased]
#guard asked `Array.uget [.erased,ptr 2,.scalar (.usize 0),.erased]
#guard !asked `Array.uget [.erased,ptr 2,.scalar (.usize 1),.erased]
#guard asked ``ByteArray.get [ptr 3,num 1,.erased]
#guard !asked ``ByteArray.get [ptr 3,num 2,.erased]
#guard asked ``String.getUTF8Byte [ptr 0,num 2,.erased]
#guard !asked ``String.getUTF8Byte [ptr 0,num 3,.erased]
#guard asked ``UInt8.ofNatLT [num 255,.erased]
#guard !asked ``UInt8.ofNatLT [num 256,.erased]
#guard asked ``UInt64.ofBitVec [ptr 1]
#guard !asked ``UInt32.ofBitVec [ptr 1]
#guard asked ``Int.add [num 1,num 2]
#guard !asked ``Int.add [num 1,ptr 1]
#guard !asked ``USize.ofNat [ptr 0]
#guard !asked ``String.decodeChar [ptr 1,num 0,.erased]
-- A character must start at the position. Cell 4 holds "é", which has two bytes.
#guard asked ``String.decodeChar [ptr 0,num 2,.erased]
#guard !asked ``String.decodeChar [ptr 0,num 3,.erased]
#guard asked ``String.decodeChar [ptr 4,num 0,.erased]
#guard !asked ``String.decodeChar [ptr 4,num 1,.erased]
-- The checked read is defined for every index.
#guard asked `Array.get!Internal [.erased,num 0,ptr 2,num 9]

/-- A host that would answer is not asked. -/
example : external (fun _ h w => .ok (num 0) h w)
    ⟨``Nat.add,#[],.object,#[num 1,ptr 0],false,⟨[]⟩,.owned⟩ {heap := cells} = .error .invalid :=
  external_untyped (by decide)

end TypedArguments

end Fir.LeanIR.Spec.SoundnessTests

/-! ## States that are not calls of the machine

A caller without shares lends cell 0 and gives its only share to the call. The
ownership of such a state is consistent, so without `CallState.backed` no host
could free or change the argument. -/
namespace Fir.LeanIR.Spec.SoundnessTests.LentAndGiven
open Lean Lean.Compiler
open Lean.Compiler.LCNF.ImpureType (object)

private def lender : Roots := {borrowed := [0]}

private theorem lent (q : Request .bits32) : 0 ∈ (requestRoots lender q).borrowed := by
  unfold requestRoots
  rw [← Array.foldl_toList]
  suffices ∀ (ps : List (Param × Value .bits32)) (r : Roots), 0 ∈ r.borrowed →
      0 ∈ (ps.foldl (fun acc (p,v) => acc.add v p.borrow) r).borrowed from
    this _ _ List.mem_cons_self
  intro ps
  induction ps with
  | nil => exact fun _ mem => mem
  | cons p ps ih =>
    intro r mem
    refine ih _ ?_
    cases e : p.2.loc? <;> cases b : p.1.borrow <;> simp [Roots.add,e,b,mem]

private theorem unbacked {m : Module} {q : Request .bits32} {o : OpenSlots} {obj : HeapObject .bits32} :
    ¬ CallState m {heap := #[{object := obj}]} lender q o := by
  intro call
  have path := call.backed 0 (lent q)
  generalize eq : 0 = l at path
  clear eq
  induction path with
  | own mem => cases mem
  | @permanent l _ cell _ perm =>
    cases l with
    | zero => cases cell; rcases perm with p | p <;> cases p
    | succ => simp at cell
  | field _ _ _ _ _ _ ih => exact ih

/-- An exclusive heap natural, as for `Int.ofNat`. -/
example (m : Module) (q : Request .bits32) (o : OpenSlots) :
    ¬ CallState m {heap := #[{object := .natural (2^31)}]} lender q o := unbacked

/-- An exclusive array, as for `Array.push`. -/
example (m : Module) (q : Request .bits32) (o : OpenSlots) :
    ¬ CallState m {heap := #[{object := .array #[]}]} lender q o := unbacked

/-- Ownership of a heap without open fields, permanent or dead cells, where
fields point to older cells. -/
private theorem consistent {m : Module} {h : Heap .bits32} {r : Roots}
    (roots : ∀ l ∈ r.owned ++ r.borrowed, l < h.size)
    (cells : ∀ l c, h[l]? = some c → ObjectWF m c.object ∧ c.live = true ∧ c.persistent = false ∧
      c.frozen = false ∧ 0 < c.rc ∧ c.rc ≤ maxExactRC ∧ c.rc = r.owned.count l + slotCount h noSlots l)
    (older : ∀ (l : Location) (c : HeapCell .bits32) (j : Nat) v k, h[l]? = some c →
      c.object.fields[j]? = some v → pointsTo v k → k < l) :
    Ownership m {heap := h} r noSlots := by
  have at_ (l) (lt : l < h.size) : ∃ c, h[l]? = some c ∧ c.live = true :=
    ⟨_,Array.getElem?_eq_getElem lt,(cells l _ (Array.getElem?_eq_getElem lt)).2.1⟩
  refine ⟨fun l mem => at_ l (roots l mem),fun l mem => ?_,nofun,fun l c cell _ => ?_,nofun,
    ⟨id,fun l c j v k cell _ field _ pt => ?_⟩⟩
  · obtain ⟨c,cell,_⟩ := at_ l (roots l (List.mem_append_right _ mem))
    obtain ⟨_,_,_,_,pos,_,eq⟩ := cells l c cell
    refine ⟨c,cell,?_⟩
    by_cases own : l ∈ r.owned
    · exact .inl own
    · rw [List.count_eq_zero.mpr own] at eq
      exact .inr (.inl (show 0 < slotCount h noSlots l by omega))
  · obtain ⟨wf,_,per,fr,pos,le,eq⟩ := cells l c cell
    exact ⟨wf,.inr (.inr ⟨per,fr,pos,le,eq⟩)⟩
  · have lt := older l c j v k cell field pt
    obtain ⟨d,child,live⟩ := at_ k (Nat.lt_trans lt (Array.getElem?_eq_some_iff.mp cell).choose)
    exact ⟨d,child,live,lt,fun p => by rw [(cells l c cell).2.2.1] at p; cases p⟩

/-- A call with the given arguments; the flag says that the argument is lent. -/
private def call (xs : List (Bool × Value .bits32)) : Request .bits32 :=
  ⟨`f,(xs.map fun a => (⟨x,`x,object,a.1⟩ : Param)).toArray,.object,(xs.map (·.2)).toArray,true,⟨[]⟩,.owned⟩

private def natHeap : Heap .bits32 := #[{object := .natural (2^31)}]
private def byteHeap : Heap .bits32 := #[{object := .string "s"},{object := .natural (2^31)}]
/-- A child in cell 0 and its parent in cell 1, with their counts. -/
private def family (child parent : Nat) : Heap .bits32 :=
  #[{object := .string "child",rc := child},{object := .array #[ptr 0],rc := parent}]

/-- The shape of `String.getUTF8Byte`: a lent string, an owned position and an
erased proof. -/
private def byteAt : Request .bits32 := call [(true,ptr 0),(false,ptr 1),(false,.erased)]
/-- A call that takes the parent. -/
private def taking : Request .bits32 := call [(false,ptr 1)]

local macro "roots" : tactic => `(tactic|
  simp [requestRoots,← Array.foldl_toList,call,byteAt,taking,lender,ptr,Roots.add,Value.loc?])

/-- `consistent` for one of the heaps above. -/
local macro "consistently" h:ident : tactic => `(tactic| (
  refine consistent (by simp [$h:ident]) ?_ ?_
  · intro l c cell
    unfold $h at cell
    match l, cell with
    | 0, cell | 1, cell =>
      simp at cell
      try subst cell
      try simp [ObjectWF,ptr,Value.matchesType,WordSize.maxTaggedPayload,WordSize.bits,maxExactRC,
        slotCount,outgoing,HeapObject.fields,Value.loc?,noSlots,List.range_succ,$h:ident]
      try exact .inr rfl
    | _+2, cell => simp at cell
  · intro l c j v k cell field pt
    unfold $h at cell
    match l, cell with
    | 0, cell | 1, cell =>
      simp at cell
      try subst cell
      try (rcases j with _ | j <;> simp [HeapObject.fields] at field)
      try (subst field; cases pt; decide)
    | _+2, cell => simp at cell))

/-- A caller that gives its only share and keeps no loan. -/
example (m : Module) : CallState m {heap := natHeap} {} (call [(false,ptr 0)]) noSlots := by
  have eq : requestRoots {} (call [(false,ptr 0)]) = {owned := [0]} := by roots
  refine ⟨?_,fun _ _ _ => rfl,fun l mem => ?_⟩
  · rw [eq]; consistently natHeap
  · rw [eq] at mem; cases mem

example (m : Module) : CallState m {heap := byteHeap} {owned := [0]} byteAt noSlots := by
  have eq : requestRoots {owned := [0]} byteAt = {owned := [1,0],borrowed := [0]} := by roots
  refine ⟨?_,fun _ _ _ => rfl,fun l mem => ?_⟩
  · rw [eq]; consistently byteHeap
  · rw [eq] at mem; exact .own mem

/-- With a loan of the position the ownership is still consistent. -/
example (m : Module) : let caller : Roots := {owned := [0],borrowed := [1]}
    Ownership m {heap := byteHeap} (requestRoots caller byteAt) noSlots ∧
      ¬ CallerBacked byteHeap noSlots caller byteAt := by
  have eq : requestRoots {owned := [0],borrowed := [1]} byteAt =
      {owned := [1,0],borrowed := [0,1]} := by roots
  refine ⟨?_,fun back => ?_⟩
  · rw [eq]; consistently byteHeap
  suffices ∀ l, CallerOwned byteHeap noSlots {owned := [0],borrowed := [1]} l → l = 0 by
    cases this 1 (back 1 (by rw [eq]; simp))
  intro l path
  induction path with
  | own mem => simpa using mem
  | @permanent l _ cell _ perm =>
    match l with
    | 0 | 1 => cases cell; rcases perm with p | p <;> cases p
    | _+2 => simp [byteHeap] at cell
  | @field l _ _ _ _ _ cell _ edge _ _ _ =>
    match l with
    | 0 | 1 => cases cell; simp [byteHeap,HeapObject.fields] at edge
    | _+2 => simp [byteHeap] at cell

/-- The caller lends the child, and the parent that it gives holds the only
share of the child. -/
example (m : Module) :
    Ownership m {heap := family 1 1} (requestRoots lender taking) noSlots ∧
      ¬ CallerBacked (family 1 1) noSlots lender taking := by
  have eq : requestRoots lender taking = {owned := [1],borrowed := [0]} := by roots
  refine ⟨?_,fun back => ?_⟩
  · rw [eq]; consistently family
  have path := back 0 (lent _)
  generalize 0 = l at path
  induction path with
  | own mem => cases mem
  | @permanent l _ cell _ perm =>
    match l with
    | 0 | 1 => cases cell; rcases perm with p | p <;> cases p
    | _+2 => simp [family] at cell
  | field _ _ _ _ _ _ ih => exact ih

/-- The caller keeps its own share of the child. -/
example (m : Module) :
    CallState m {heap := family 2 1} {owned := [0],borrowed := [0]} taking noSlots := by
  have eq : requestRoots {owned := [0],borrowed := [0]} taking =
      {owned := [1,0],borrowed := [0]} := by roots
  refine ⟨?_,fun _ _ _ => rfl,fun l mem => ?_⟩
  · rw [eq]; consistently family
  · rw [eq] at mem; exact .own mem

/-- The caller keeps a share of the parent. -/
example (m : Module) :
    CallState m {heap := family 1 2} {owned := [1],borrowed := [0]} taking noSlots := by
  have eq : requestRoots {owned := [1],borrowed := [0]} taking =
      {owned := [1,1],borrowed := [0]} := by roots
  refine ⟨?_,fun _ _ _ => rfl,fun l mem => ?_⟩
  · rw [eq]; consistently family
  · rw [eq] at mem; cases List.mem_singleton.mp mem
    exact .field (l := 1) (i := 0) (.own (by simp)) rfl rfl rfl rfl rfl

end Fir.LeanIR.Spec.SoundnessTests.LentAndGiven
