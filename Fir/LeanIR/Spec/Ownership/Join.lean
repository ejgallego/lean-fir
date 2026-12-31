module

public import Fir.LeanIR.Spec.Ownership.Flow

/-! Check a lexical join at each jump using the residual ownership of
its captures. The body of a join can only jump to earlier declarations. -/

@[expose] public section
namespace Fir.LeanIR.Spec.RC
open Lean Lean.Compiler
variable {a : WordSize} {m : Module} {tier clo lax : Bool} {R : Assumptions a tier clo lax} {hold : List Location}
  {F G : Cells a} {Φ : Facts} {base : List Location} {γ : Locals a} {J L : Sites} {Γ Δ : Context}
  {result : ImpureType} {j : FVarId} {k : Code} {d : LCNF.FunDecl .impure} {n : Nat}

def site (x : FVarId) : Sites → Option (LCNF.FunDecl .impure × Nat × Sites)
  | [] => none
  | (f,len) :: js => if x == f.fvarId then some (f,len,js) else site x js

theorem Captured.find {js e} (cap : Captured (a := a) J js e)
    (ev : site j J = some (d,n,L)) :
    ∃ b old front, js.lookup j = some ⟨d,b,old⟩ ∧ b.length = n ∧ e = front ++ b ∧
      Captured L old b := by
  induction cap with
  | nil => contradiction
  | @cons J js b f front saved ih =>
    by_cases eq : j = f.fvarId
    · subst j
      simp [site] at ev
      obtain ⟨rfl,rfl,rfl⟩ := ev
      exact ⟨b,js,front,by simp,rfl,rfl,saved⟩
    · simp [site,eq] at ev
      obtain ⟨e,old,pre,whereAt,len,decomp,ok⟩ := ih ev
      exact ⟨e,old,front ++ pre,by simp only [List.lookup,beq_eq_false_iff_ne.mpr eq,whereAt],len,
        by rw [List.append_assoc,← decomp],ok⟩

theorem Models.discard (ok : Models base Γ γ) (n : Nat) (done : spent (Γ.take n)) :
    Models base (Γ.drop n) (γ.drop n) ∧ env (γ.drop n) = (env γ).drop n ∧
      (locals (γ.drop n) base).owned = (locals γ base).owned := by
  induction ok generalizing n with
  | nil => simp [env,Models.nil]
  | @cons x v t r Γ γ ty loan tail ih =>
    cases n with
    | zero => exact ⟨.cons ty loan tail,rfl,rfl⟩
    | succ n =>
      rw [List.take_succ_cons] at done
      change (_ && spent (Γ.take n)) = true at done
      obtain ⟨small,rest⟩ := Bool.and_eq_true_iff.mp done
      obtain ⟨valid,eq,same⟩ := ih n rest
      refine ⟨valid,eq,?_⟩
      rw [List.drop_succ_cons,same]
      rcases r with _ | (_ | k) | k | js | f
      case flag => obtain rfl : v = shareFlag f := loan; simp [locals,shareFlag,Value.loc?]
      all_goals cases h : v.loc? <;> simp [locals,h] <;>
        (simp at small; rw [ty.noLoc small] at h; contradiction)

theorem declareJoin (tail : Body R m result Γ k ((d,Γ.length) :: J) Φ) :
    Body R m result Γ (.jp d k) J Φ := by
  intro base fr σ F hold stack cont rt sc γ G here
  have eq := here.names
  apply ready
  intro _ p
  refine ⟨cut (γ ++ σ),controlStep rfl (.jp ⟨stack.align (sc := extendJoin sc d) eq,
    .refl _,fun _ mem => .inl mem⟩),?_⟩
  intro o _ next e
  have run := code_step e
  cases run
  apply tail stack cont rt (extendJoin sc d) γ G
  have len : sc.env.length = Γ.length := by rw [eq,here.model.length]
  rw [← len]
  exact ⟨here.model,eq,here.res,.cons d [] here.joins,here.more,here.kept,here.facts,here.loans⟩

theorem borrowedDrop (γ : Locals a) (l : List Location) (n : Nat) :
    ∀ i ∈ (locals (γ.drop n) l).borrowed, i ∈ (locals γ l).borrowed := by
  induction γ generalizing n with
  | nil => simp
  | cons b γ ih =>
    cases n with
    | zero => exact fun _ h => h
    | succ n =>
      intro i mem
      have := ih n i (by simpa using mem)
      obtain ⟨y,w,r⟩ := b
      cases r <;> cases e : w.loc? <;> simp [locals,e,this]

/-! ### Facts at a jump

A jump gives each parameter the value of its argument, and it removes the bindings that are newer than the join. The
facts follow the values to their new names. -/

/-- The names that hold a value after the jump. -/
abbrev Moves := FVarId → List FVarId

def Origin.follow (to : Moves) : Origin → List Origin
  | .frame => [.frame]
  | .alias p => (to p).map .alias
  | .slot p j => (to p).map (.slot · j)
  | .built p n => (to p).map (.built · n)
  | .element p none => (to p).map (.element · none)
  | .element p (some y) => (to p).flatMap fun p => (to y).map fun y => .element p (some y)

def Facts.follow (to : Moves) (fs : Facts) : Facts := fs.flatMap fun f =>
  (f.origin.follow to).flatMap fun o => (to f.name).map (⟨·,o⟩)

theorem Facts.Hold.follow {to : Moves} {low : Location → Prop} {E E' : Env a} {fs : Facts} (facts : fs.Hold F low E)
    (moves : ∀ y, ∀ z ∈ to y, ∀ w, E.lookup y = some w → E'.lookup z = some w) : (fs.follow to).Hold F low E' := by
  intro f mem
  obtain ⟨g,old,mem⟩ := List.mem_flatMap.mp mem
  obtain ⟨q,o,mem⟩ := List.mem_flatMap.mp mem
  obtain ⟨z,to_,rfl⟩ := List.mem_map.mp mem
  obtain ⟨w,look,holds⟩ := facts g old
  refine ⟨w,moves _ _ to_ _ look,?_⟩
  clear look to_ old mem
  revert holds o
  cases g.origin with
  | frame => intro o holds; cases List.mem_singleton.mp o; exact holds
  | «alias» p =>
    intro o holds
    obtain ⟨p',e,rfl⟩ := List.mem_map.mp o
    exact moves _ _ e _ holds
  | slot p j =>
    intro o holds
    obtain ⟨p',e,rfl⟩ := List.mem_map.mp o
    obtain ⟨c,mem,get,rest⟩ := holds
    exact ⟨c,mem,moves _ _ e _ get,rest⟩
  | built p n =>
    intro o holds
    obtain ⟨p',e,rfl⟩ := List.mem_map.mp o
    obtain ⟨c,mem,get,rest⟩ := holds
    exact ⟨c,mem,moves _ _ e _ get,rest⟩
  | element p d =>
    cases d with
    | none =>
      intro o holds
      obtain ⟨p',e,rfl⟩ := List.mem_map.mp o
      rcases holds with none | ⟨_,bad,_⟩ | ⟨c,mem,j,get,rest⟩
      · exact .inl none
      · contradiction
      · exact .inr (.inr ⟨c,mem,j,moves _ _ e _ get,rest⟩)
    | some y =>
      intro o holds
      obtain ⟨p',e,o⟩ := List.mem_flatMap.mp o
      obtain ⟨y',e',rfl⟩ := List.mem_map.mp o
      rcases holds with none | ⟨_,same,get⟩ | ⟨c,mem,j,get,rest⟩
      · exact .inl none
      · cases same; exact .inr (.inl ⟨y',rfl,moves _ _ e' _ get⟩)
      · exact .inr (.inr ⟨c,mem,j,moves _ _ e _ get,rest⟩)

def passes (ps : List Param) (xs : List Arg) : List (FVarId × Param) := (xs.zip ps).filterMap fun
  | (.fvar y,p) => some (y,p)
  | _ => none

def distinct : List FVarId → Bool
  | [] => true
  | x :: xs => !xs.contains x && distinct xs

def jumpMoves (front : List FVarId) (ps : List Param) (xs : List Arg) : Moves := fun y =>
  (if front.contains y || (ps.map (·.fvarId)).contains y then [] else [y]) ++
  if distinct (ps.map (·.fvarId)) then (passes ps xs).filterMap fun (z,p) => if z == y then some p.fvarId else none else []

/-- A borrowed parameter is another name of its argument. -/
def jumpFacts (front : List FVarId) (ps : List Param) (xs : List Arg) (fs : Facts) : Facts :=
  Facts.follow (jumpMoves front ps xs) ((passes ps xs).map (fun (y,_) => ⟨y,.alias y⟩) ++ fs)

private theorem lookup_none {x : FVarId} {xs : Env a} (free : (xs.map (·.1)).contains x = false) : xs.lookup x = none := by
  induction xs with
  | nil => rfl
  | cons h xs ih =>
    simp only [List.map_cons,List.contains_cons,Bool.or_eq_false_iff] at free
    simp [List.lookup,free.1,ih free.2]

private theorem lookup_skip {x : FVarId} {xs ys : Env a} (free : (xs.map (·.1)).contains x = false) :
    (xs ++ ys).lookup x = ys.lookup x := by simp [List.lookup_append,lookup_none free]

private theorem pairs_free {ps : List Param} {vs : List (Value a)} {x : FVarId}
    (free : (ps.map (·.fvarId)).contains x = false) : ((pairs ps vs).reverse.map (·.1)).contains x = false := by
  simp only [List.contains_eq_mem,decide_eq_false_iff_not] at free ⊢
  intro mem
  apply free
  simp only [pairs,List.map_reverse,List.mem_reverse,List.map_map] at mem
  obtain ⟨⟨p,v⟩,here,rfl⟩ := List.mem_map.mp mem
  exact List.mem_map.mpr ⟨p,(List.of_mem_zip here).1,rfl⟩

theorem passed_lookup {ps : List Param} {xs : List Arg} {vs : List (Value a)} {sc : Scope a} {b : Env a}
    (act : xs.mapM sc.arg = .ok vs) {y : FVarId} {p : Param}
    (mem : (y,p) ∈ passes ps xs) : ∃ v, sc.env.lookup y = some v ∧
      (distinct (ps.map (·.fvarId)) → ((pairs ps vs).reverse ++ b).lookup p.fvarId = some v) := by
  induction xs generalizing ps vs b with
  | nil => simp [passes] at mem
  | cons x xs ih =>
    cases ps with
    | nil => simp [passes] at mem
    | cons q ps =>
      rw [List.mapM_cons] at act
      obtain ⟨v,get,act⟩ := bind_ok act
      obtain ⟨vs,rest,act⟩ := bind_ok act
      cases act
      have tail : ((pairs (q::ps) (v::vs)).reverse ++ b) = (pairs ps vs).reverse ++ ((q.fvarId,v) :: b) := by
        simp [pairs]
      rw [tail]
      have old (mem : (y,p) ∈ passes ps xs) : ∃ w, sc.env.lookup y = some w ∧
          (distinct ((q::ps).map (·.fvarId)) → ((pairs ps vs).reverse ++ ((q.fvarId,v) :: b)).lookup p.fvarId = some w) :=
        (ih (b := (q.fvarId,v) :: b) rest mem).imp fun _ => .imp_right fun h once => h (by
          simp only [List.map_cons,distinct,Bool.and_eq_true] at once; exact once.2)
      cases x with
      | type | erased => exact old (by simpa [passes] using mem)
      | fvar z =>
        have mem : (y,p) = (z,q) ∨ (y,p) ∈ passes ps xs := by simpa [passes] using mem
        rcases mem with e | mem
        · cases e
          refine ⟨v,need_ok get,fun once => ?_⟩
          simp only [List.map_cons,distinct,Bool.and_eq_true,Bool.not_eq_true'] at once
          rw [lookup_skip (pairs_free once.1)]
          simp
        · exact old mem

theorem jumpFacts_hold {ps : List Param} {xs : List Arg} {vs : List (Value a)} {sc : Scope a} {front b : Env a}
    {names : List FVarId} {low : Location → Prop}
    (act : xs.mapM sc.arg = .ok vs) (parts : sc.env = front ++ b) (namesEq : front.map (·.1) = names)
    (facts : Φ.Hold F low sc.env) : (jumpFacts names ps xs Φ).Hold F low ((pairs ps vs).reverse ++ b) := by
  refine Facts.Hold.follow (E := sc.env) (fun f mem => ?_) fun y z to w look => ?_
  · rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨⟨y,p⟩,here,rfl⟩ := List.mem_map.mp mem
      obtain ⟨v,look,_⟩ := passed_lookup (b := b) act here
      exact ⟨v,look,look⟩
    · exact facts f mem
  · unfold jumpMoves at to
    rcases List.mem_append.mp to with stay | pass
    · split at stay
      · contradiction
      next free =>
        simp only [Bool.or_eq_true,not_or,Bool.not_eq_true] at free
        obtain rfl := List.mem_singleton.mp stay
        rw [lookup_skip (pairs_free free.2)]
        rwa [parts,lookup_skip (by rw [namesEq]; exact free.1)] at look
    · split at pass
      next once =>
        obtain ⟨⟨x,p⟩,mem,hit⟩ := List.mem_filterMap.mp pass
        dsimp only at hit
        split at hit
        next eq =>
          cases hit
          obtain rfl := beq_iff_eq.mp eq
          obtain ⟨v,at_,out⟩ := passed_lookup (b := b) act mem
          rw [at_] at look; cases look
          exact out once
        · contradiction
      · contradiction

/-- A tobj join parameter can receive an explicitly erased argument.
Keep that precision for this invocation, including at an outer jump. -/
def specializeParams : List Param → List Arg → List Param
  | p :: ps, .erased :: xs =>
    (if ImpureType.ofExpr? p.type = some .tobject then
      {p with type := LCNF.ImpureType.erased} else p) :: specializeParams ps xs
  | p :: ps, _ :: xs => p :: specializeParams ps xs
  | ps, _ => ps

/-- The parameters that get a constant take a share of it. The machine does not look at the borrow flag of a join. -/
def takeParams (big : FVarId → Bool) : List Param → List Arg → List Param
  | p :: ps, .fvar x :: xs => {p with borrow := p.borrow && !big x} :: takeParams big ps xs
  | p :: ps, _ :: xs => p :: takeParams big ps xs
  | ps, _ => ps

theorem takeParams_ids (big : FVarId → Bool) (ps : List Param) (xs : List Arg) :
    (takeParams big ps xs).map (·.fvarId) = ps.map (·.fvarId) ∧ ∀ vs : List (Value a), pairs (takeParams big ps xs) vs = pairs ps vs := by
  induction ps generalizing xs with
  | nil => cases xs <;> exact ⟨rfl,fun _ => rfl⟩
  | cons p ps ih =>
    cases xs with
    | nil => exact ⟨rfl,fun _ => rfl⟩
    | cons x xs =>
      obtain ⟨ids,same⟩ := ih xs
      cases x <;> refine ⟨by simp [takeParams,ids],fun vs => ?_⟩ <;> cases vs <;> simp [takeParams,pairs] <;>
        simpa [pairs] using same _

theorem takeParams_inputs {big : FVarId → Bool} {ps : List Param} {xs : List Arg} {vs : List (Value a)} :
    Inputs (takeParams big ps xs) vs ↔ Inputs ps vs := by
  induction ps generalizing xs vs with
  | nil => cases xs <;> exact Iff.rfl
  | cons p ps ih =>
    cases xs with
    | nil => exact Iff.rfl
    | cons x xs =>
      constructor <;> intro ok
      · cases x <;> cases ok with | cons ty val rest => exact .cons ty val (ih.mp rest)
      · cases x <;> cases ok with | cons ty val rest => exact .cons ty val (ih.mpr rest)

theorem takeParams_mismatch {big : FVarId → Bool} {ps : List Param} {xs : List Arg} {vs : List (Value a)}
    (bad : Mismatch (takeParams big ps xs) vs) : Mismatch ps vs := by
  induction ps generalizing xs vs with
  | nil => cases xs <;> exact bad
  | cons p ps ih =>
    cases xs with
    | nil => exact bad
    | cons x xs =>
      cases x <;> cases bad with
        | here ty kind orig wrong => exact .here ty kind orig wrong
        | there ty val fail => exact .there ty val (ih fail)

theorem specialize_sound {ps : List Param} {xs : List Arg} {vs : List (Value a)}
    (inputs : Inputs (specializeParams ps xs) vs) :
    Inputs ps vs ∧ pairs ps vs = pairs (specializeParams ps xs) vs := by
  induction ps generalizing xs vs with
  | nil => cases xs <;> exact ⟨inputs,rfl⟩
  | cons p ps ih =>
    cases xs with
    | nil => exact ⟨inputs,rfl⟩
    | cons x xs =>
      have keep (ok : Inputs (p :: specializeParams ps xs) vs) :
          Inputs (p :: ps) vs ∧ pairs (p :: ps) vs = pairs (p :: specializeParams ps xs) vs := by
        cases ok with
        | cons ty val rest =>
          obtain ⟨next,same⟩ := ih rest
          exact ⟨.cons ty val next,by simpa [pairs] using same⟩
      cases x with
      | type => contradiction
      | fvar => exact keep inputs
      | erased =>
        by_cases tagged : ImpureType.ofExpr? p.type = some .tobject
        · simp only [specializeParams,tagged,↓reduceIte] at inputs ⊢
          cases inputs with
          | @cons _ v t _ vs ty val rest =>
            obtain ⟨next,same⟩ := ih rest
            have e : some ImpureType.erased = some t := ty
            cases e
            exact ⟨.cons tagged (val.widen (.inr ⟨rfl,rfl⟩)) next,by simpa [pairs] using same⟩
        · simp only [specializeParams,tagged,↓reduceIte] at inputs ⊢
          exact keep inputs

theorem specialize_mismatch {ps : List Param} {xs : List Arg} {vs : List (Value a)}
    {used : List Location} (pass : Passed (callSignature tier (specializeParams ps xs)) vs used)
    (bad : Mismatch (specializeParams ps xs) vs) : Mismatch ps vs := by
  induction ps generalizing xs vs used with
  | nil => cases xs <;> exact bad
  | cons p ps ih =>
    cases xs with
    | nil => exact bad
    | cons x xs =>
      have keep (pass : Passed (callSignature tier (p :: specializeParams ps xs)) vs used)
          (h : Mismatch (p :: specializeParams ps xs) vs) : Mismatch (p :: ps) vs := by
        cases h with
        | here ty kind orig wrong => exact .here ty kind orig wrong
        | there ty val fail => exact .there ty val (ih pass.head.2.choose_spec fail)
      cases x with
      | type => contradiction
      | fvar => exact keep pass bad
      | erased =>
        by_cases tagged : ImpureType.ofExpr? p.type = some .tobject
        · simp only [specializeParams,tagged,↓reduceIte] at bad pass
          cases bad with
          | @here _ v t _ _ ty kind _ wrong =>
            have val : HasType v .erased := by
              have h := pass.head.1 .erased rfl
              cases tier <;> exact h
            have e : some ImpureType.erased = some t := ty
            cases e; unfold HasType at val; rw [val] at wrong; cases wrong
          | @there _ v _ t _ _ ty val fail =>
            have val : HasType v .erased := by
              have h := pass.head.1 .erased rfl
              cases tier <;> exact h
            exact .there tagged (val.widen (.inr ⟨rfl,rfl⟩)) (ih pass.head.2.choose_spec fail)
        · simp only [specializeParams,tagged,↓reduceIte] at bad pass
          exact keep pass bad

theorem Models.names (ok : Models base Γ γ) : (env γ).map (·.1) = Γ.map (·.name) := by
  induction ok <;> simp_all [env]

theorem takeParams_passed {big : FVarId → Bool} {ps : List Param} {xs : List Arg} {vs : List (Value a)} {used : List Location}
    (pass : Passed (callSignature tier (takeParams big ps xs)) vs used) : ∃ used', Passed (callSignature tier ps) vs used' := by
  induction ps generalizing xs vs used with
  | nil => cases xs <;> exact ⟨_,pass⟩
  | cons p ps ih =>
    cases xs with
    | nil => exact ⟨_,pass⟩
    | cons x xs =>
      have head (q : Param) (same : q.type = p.type)
          (pass : Passed (callSignature tier (q :: takeParams big ps xs)) vs used) :
          ∃ used', Passed (callSignature tier (p :: ps)) vs used' := by
        simp only [callSignature,List.map_cons,same] at pass ⊢
        generalize (ImpureType.ofExpr? p.type).map (expected tier) = e at pass ⊢
        cases pass with
        | cons ty rest =>
          obtain ⟨_,next⟩ := ih rest
          exact ⟨_,.cons ty next⟩
      cases x with
      | fvar x => exact head {p with borrow := p.borrow && !big x} rfl pass
      | _ => exact head p rfl pass

/-- The step of a jump, for one state. The parameters `ps` may own what the join only borrows. -/
theorem jumpStep {args : Array Arg} {Θ : Context} {Ψ : Facts} {ps : List Param} (ev : site j J = some (d,n,L))
    (arg : arguments Γ (callSignature tier (ps)) args.toList = some Δ)
    (lent : held Δ (ps) args.toList)
    (drop : spent (Δ.take (Δ.length - n)))
    (ctx : Θ = parameters (ps) (Δ.drop (Δ.length - n)))
    (after : Ψ = jumpFacts ((Δ.take (Δ.length - n)).map (·.name)) (ps)
      args.toList Φ)
    (ok : steady Ψ Θ)
    (good : ∀ {vs : List (Value a)}, Inputs ps vs → Inputs d.params.toList vs ∧ pairs d.params.toList vs = pairs ps vs)
    (wrong : ∀ {vs : List (Value a)} {used : List Location}, Passed (callSignature tier ps) vs used → Mismatch ps vs →
      Mismatch d.params.toList vs)
    (stack : Stack m base fr σ F hold) (model : Models (locals σ base).owned Γ γ) (names : sc.env = env γ)
    (res : sc.result = some result) (joins : Captured J sc.joins sc.env) :
    JumpInputs sc j args ∧
      ((tier = true ∧ ShapeGuard m (⟨.code sc (.jmp j args),fr,rt⟩ : State a) ∧ ∀ (o : ExternalOracle a) (next : State a) p, step m p o ⟨.code sc (.jmp j args),fr,rt⟩ ≠ .inr next) ∨
      ∃ out scope vs, args.toList.mapM sc.arg = .ok vs ∧
        (∃ b, scope.env = (pairs ps vs).reverse ++ b) ∧ holes out = holes γ ∧
        (∀ o p, step m p o ⟨.code sc (.jmp j args),fr,rt⟩ = .inr ⟨.code scope d.value,fr,rt⟩) ∧
        (Ownership m rt (codeRoots m fr (γ ++ σ) base) (holes (γ ++ σ)) → ∀ {F G}, Stack m base fr σ F hold →
          Here J result Φ F base σ rt.heap sc Γ γ G →
          Instruction m base ⟨.code sc (.jmp j args),fr,rt⟩ (cut (γ ++ σ)) (cut (out ++ σ)) ∧
          Here L result Ψ F base σ rt.heap scope Θ out G)) := by
  subst ctx
  obtain ⟨b,old,front,whereAt,len,decomp,saved⟩ := joins.find ev
  obtain ⟨vs,δ,ls,ops,pass,post,same,move⟩ := arguments_sound model names arg
  have act : args.toList.mapM sc.arg = .ok vs.toList := by
    have act := ops.1
    rw [Array.mapM_eq_mapM_toList] at act
    cases e : args.toList.mapM sc.arg with
    | error => rw [e] at act; contradiction
    | ok vals => rw [e] at act; cases act; rfl
  obtain ⟨valid,align,paid⟩ := post.discard _ drop
  have parts : env δ = front ++ b := same.trans (names.symm.trans decomp)
  have size := post.length
  rw [parts,List.length_append,len] at size
  have len' : Δ.length - n = front.length := by omega
  rw [parts,len',List.drop_left] at align
  have frontNames : front.map (·.1) = (Δ.take (Δ.length - n)).map (·.name) := by
    rw [List.map_take,← post.names,parts,List.map_append,len',← List.length_map (f := (·.1)),List.take_left]
  obtain ⟨inputs,perm⟩ := pass.edge (locals (δ.drop (Δ.length - n)) (locals σ base).owned)
  obtain inputs | ⟨soft,bad⟩ := inputs
  case inr =>
    have mismatch := wrong pass bad
    refine ⟨jumpInputs_of_check whereAt ops.1 (.inr mismatch),.inl ⟨soft,.jump whereAt ops.1 mismatch,fun o next p h => ?_⟩⟩
    have e := code_step h
    simp [runCode,whereAt,need,ops.1,mismatch.bindAt b,Bind.bind,Except.bind] at e
  obtain ⟨out,new,envEq,roots⟩ := inputs.enter valid
  let scope : Scope a := ⟨(pairs (ps) vs.toList).reverse ++ b,old,sc.result⟩
  obtain ⟨original,sameArgs⟩ := good inputs
  have bound := original.bindAt b
  rw [sameArgs] at bound
  have al : scope.env = env out := by rw [envEq,len',align]
  have still : holes out = holes γ := by
    obtain ⟨Ψ,shape,solid⟩ := parameters_front (ps) (Δ.drop (Δ.length - n))
    rw [shape] at new
    exact (new.holesUnder solid valid envEq).trans ((post.holesDrop _ drop).trans (arguments_holes model arg post same))
  have shares : (codeRoots m fr (out ++ σ) base).owned.Perm (codeRoots m fr (γ ++ σ) base).owned := by
    refine stack.same ?_
    rw [roots]
    rw [paid] at perm
    exact perm.trans move.symm
  /- A new loan is an old one, or its argument is still an owner. -/
  have loans : ∀ i ∈ (locals out (locals σ base).owned).borrowed,
      i ∈ (locals γ (locals σ base).owned).borrowed ∨
        i ∈ (locals out (locals σ base).owned).owned ∧ ∃ y v, Reads y v γ ∧ v.loc? = some i := by
    intro i mem
    rw [roots] at mem ⊢
    rcases held_spec post (names.trans same.symm) act lent _ i mem with old | loan | ⟨own,y,v,read,e⟩
    · exact .inl (arguments_loans model arg post same i (borrowedDrop _ _ _ i old))
    · exact .inl (arguments_loans model arg post same i loan)
    · refine .inr ⟨perm.mem_iff.mpr (List.mem_append_right _ (by rw [paid]; exact own)),y,v,?_,e⟩
      exact arguments_sub model arg post same y v read
  refine ⟨jumpInputs_of_check whereAt ops.1 (.inl original),.inr ⟨out,scope,vs.toList,act,⟨b,rfl⟩,still,fun o p => ?_,fun pre F G stack here => ?_⟩⟩
  · simp [step,advance,runCode,whereAt,need,ops.1,bound,Bind.bind,Except.bind,pure,Except.pure,scope]
  have facts : Ψ.Hold G (Anchored F (locals σ base).owned (holes σ)) (env out) := by
    rw [← al,after]; exact jumpFacts_hold act decomp frontNames here.facts
  have reads : ∀ i ∈ (codeRoots m fr (out ++ σ) base).borrowed,
      i ∈ (codeRoots m fr (γ ++ σ) base).borrowed ∨
        i ∈ (codeRoots m fr (out ++ σ) base).owned ∧ Closed (holes (γ ++ σ)) i := by
    intro i mem
    rw [stack.lenders] at mem ⊢
    rcases List.mem_append.mp mem with new | old
    · rcases loans i new with old | ⟨own,y,v,read,e⟩
      · exact .inl (List.mem_append_left _ old)
      · refine .inr ⟨by rw [stack.owners]; exact List.mem_append_right _ own,fun j => ?_⟩
        exact Bool.eq_false_iff.mpr fun opened => stack.apart pre.permissions (extend read σ) opened e
    · exact .inl (List.mem_append_right _ old)
  have next : Here L result Ψ F base σ rt.heap scope
      (parameters (ps) (Δ.drop (Δ.length - n))) out G := by
    refine ⟨new,al,res,saved.prepend _,here.more,here.kept,al ▸ facts,fun i mem => ?_⟩
    have below : ∀ i, Anchored F (locals σ base).owned (holes σ) i →
        Anchored G (locals (out ++ σ) base).owned (holes (out ++ σ)) i := fun i path =>
      ((stack.lift pre (fun c mem => here.kept c (here.more c mem)) path still).1).mono here.more fun _ h => h
    rw [(splitRoots _ _ _).2] at mem
    rcases List.mem_append.mp mem with own | old
    · refine steady_anchored new ok facts (frame := (locals σ base).owned) ?_ ?_ below i own
      · rw [(splitRoots _ _ _).1]; exact fun _ h => h
      · intro f _ p _ u read i pt j
        refine Bool.eq_false_iff.mpr fun opened => ?_
        have before := opened
        rw [holes_under still] at before
        have perms := pre.permissions.openSlot i j before
        refine stack.sealed (by rw [shares.count_eq]; exact perms.1) (fun mem => ?_) (extend read σ) opened pt
        rcases reads i mem with old | ⟨_,closed⟩
        · exact perms.2.2.1 old
        · rw [closed j] at before; contradiction
    · exact below i (stack.loans i old)
  refine ⟨controlStep still (.jump whereAt ops.1 bound
    ⟨stack.align (sc := scope) al,shares,fun i mem => (reads i mem).imp_right fun ⟨own,shut⟩ => ⟨own,shut⟩⟩),next⟩

theorem jump {args : Array Arg} {Θ : Context} {Ψ : Facts} (ev : site j J = some (d,n,L))
    (arg : arguments Γ (callSignature tier (specializeParams d.params.toList args.toList)) args.toList = some Δ)
    (lent : held Δ (specializeParams d.params.toList args.toList) args.toList)
    (drop : spent (Δ.take (Δ.length - n)))
    (ctx : Θ = parameters (specializeParams d.params.toList args.toList) (Δ.drop (Δ.length - n)))
    (after : Ψ = jumpFacts ((Δ.take (Δ.length - n)).map (·.name)) (specializeParams d.params.toList args.toList)
      args.toList Φ)
    (ok : steady Ψ Θ) (tail : Body R m result Θ d.value L Ψ) :
    Body R m result Γ (.jmp j args) J Φ := by
  intro base fr σ F hold stack cont rt sc γ G here
  obtain ⟨inputs,⟨soft,guard,stop⟩ | ⟨out,scope,_,_,_,_,go,post⟩⟩ :=
    jumpStep ev arg lent drop ctx after ok specialize_sound specialize_mismatch stack here.model here.names here.res here.joins
  · exact readyWith ⟨inputs,fun _ p => stopped soft guard fun o next => stop o next p⟩
  apply ready
  refine ⟨inputs,fun pre p => ?_⟩
  obtain ⟨rule,next⟩ := post pre.heap stack here
  refine ⟨cut (out ++ σ),rule,fun o _ next' e => ?_⟩
  rw [go] at e; cases e
  exact tail stack cont rt scope out G next

end Fir.LeanIR.Spec.RC
