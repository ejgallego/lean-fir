import Fir.LeanIR.Spec.Control

/-! A nullary entry either returns a permanent cached value or evaluates
under a cache frame. Persistence walks the same ranked graph used
by observation. Changing a header preserves every live payload. -/
namespace Fir.LeanIR.Spec
open Lean
variable {a : WordSize} {m : Module} {base : List Location} {rt : Runtime a}
  {h g : Heap a} {r : Shares} {v : Value a} {f : Name} {d : Decl} {t : ImpureType}
  {k : Code} {p : ExclusivityPolicy a} {o : ExternalOracle a}

private def PreservesPayload (h g : Heap a) :=
  ∀ (i : Nat) (c : HeapCell a), h[i]? = some c → c.live →
    ∃ d : HeapCell a, g[i]? = some d ∧ d.live ∧ d.object = c.object

private theorem markProgress {depth : Nat} {rank : Nat → Nat} {ω : OpenSlots}
    (ok : Maintained m h ω r) (ord : Ordered h ω rank) (cells : OpenCells h ω)
    (keep : PreservesPayload h g)
    (safe : ∀ i, pointsTo v i → (LiveAt h i ∧ rank i < depth) ∧ Closed ω i) :
    ∃ out, persistAt depth g v = .ok out ∧ PreservesPayload h out := by
  induction depth generalizing g v with
  | zero =>
    cases v with
    | erased | scalar => exact ⟨_,rfl,keep⟩
    | object ref =>
      cases ref with
      | tagged => exact ⟨_,rfl,keep⟩
      | heap i => exact False.elim (Nat.not_lt_zero _ (safe i rfl).1.2)
  | succ n ih =>
    cases v with
    | erased | scalar => exact ⟨_,rfl,keep⟩
    | object ref =>
      cases ref with
      | tagged => exact ⟨_,rfl,keep⟩
      | heap i =>
        obtain ⟨⟨⟨c,cell,lc⟩,lt⟩,shut⟩ := safe i rfl
        obtain ⟨d,get,ld,eq⟩ := keep i c cell lc
        rw [persistAt,live_of get ld]
        by_cases perm : d.persistent
        · simp only [Bind.bind,Except.bind,perm,↓reduceIte]; exact ⟨_,rfl,keep⟩
        have children (xs : List (Value a)) (sub : ∀ x ∈ xs, x ∈ c.object.fields.toList)
            (g' : Heap a) (same : PreservesPayload h g') :
            ∃ out, xs.foldlM (persistAt n) g' = .ok out ∧ PreservesPayload h out := by
          induction xs generalizing g' with
          | nil => exact ⟨_,rfl,same⟩
          | cons x xs more =>
            obtain ⟨j,field⟩ := List.mem_iff_getElem?.mp (sub x List.mem_cons_self)
            rw [Array.getElem?_toList] at field
            have child (l) (pt : pointsTo x l) : (LiveAt h l ∧ rank l < n) ∧ Closed ω l :=
              ⟨⟨ok.account.liveAt (Nat.add_pos_right _ (edge_count cell lc field (shut j) pt)),
                Nat.lt_of_lt_of_le (ord i c j x l cell lc field (shut j) pt).1 (Nat.le_of_lt_succ lt)⟩,
                fun q => Bool.eq_false_iff.mpr fun opened => Nat.lt_irrefl 0
                  ((cells l q opened).1 ▸ edge_count cell lc field (shut j) pt)⟩
            obtain ⟨mid,run,next⟩ := ih same child
            obtain ⟨out,rest,post⟩ := more (fun x mem => sub x (List.mem_cons_of_mem _ mem)) mid next
            exact ⟨out,by rw [List.foldlM_cons,run]; exact rest,post⟩
        simp only [Bind.bind,Except.bind,perm,eq,← Array.foldlM_toList]
        apply children _ (fun _ mem => mem)
        intro j b old live
        by_cases same : i = j
        · subst j
          rw [cell] at old; cases old
          rw [Array.getElem?_setIfInBounds,ite_eq_left rfl,ite_eq_left (Array.getElem?_eq_some_iff.mp get).choose]
          exact ⟨_,rfl,ld,rfl⟩
        · rw [Array.getElem?_setIfInBounds,ite_eq_right same]
          exact keep _ _ old live

theorem Maintained.persist_progressAt {ω : OpenSlots} (ok : Maintained m h ω r) (cells : OpenCells h ω)
    (safe : ∀ i, pointsTo v i → LiveAt h i ∧ Closed ω i) : ∃ out, persistAt h.size h v = .ok out := by
  obtain ⟨rank,ord,lt⟩ := ok.bounded
  obtain ⟨out,act,_⟩ := markProgress ok ord cells (g := h) (v := v) (depth := h.size)
    (fun _ _ e live => ⟨_,e,live,rfl⟩) (fun i pt => ⟨⟨(safe i pt).1,lt i (safe i pt).1⟩,(safe i pt).2⟩)
  exact ⟨_,act⟩

theorem Maintained.persist_progress (ok : Maintained m h noSlots r)
    (safe : ∀ i, pointsTo v i → LiveAt h i) : ∃ out, persistAt h.size h v = .ok out :=
  ok.persist_progressAt (by simp [OpenCells,noSlots]) fun i pt => ⟨safe i pt,fun _ => rfl⟩

inductive GroundFrame (m : Module) (rt : Runtime a) (f : Name) : Frame a → Prop where
  | ground : (m.metaOf f).initClass = .simpleGround →
      rt.globals.lookup f = none → GroundFrame m rt f (.cache f)
  | load : (m.metaOf f).initClass = .closedLazy → (m.metaOf f).eager = false →
      rt.globals.lookup f = none → GroundFrame m rt f (.cache f)

inductive GroundRule (m : Module) (rt : Runtime a) : Control a → List (Frame a) → Prop where
  | enter {f d t k frame : _} : m.program.findDecl? f = some d → d.params = #[] →
      ImpureType.ofExpr? d.type = some t → d.value = .code k → GroundFrame m rt f frame →
      GroundRule m rt (.call f #[]) []
  | hit {f d t k v : _} : m.program.findDecl? f = some d → d.params = #[] →
      ImpureType.ofExpr? d.type = some t → d.value = .code k →
      ((m.metaOf f).initClass = .simpleGround ∨ (m.metaOf f).initClass = .closedLazy) →
      rt.globals.lookup f = some v →
      GroundRule m rt (.call f #[]) []
  | ground {v : _} : GroundRule m rt (.ret v) [.ground]
  | cache {v f : _} : GroundRule m rt (.ret v) [.cache f]


theorem GroundFrame.enter {fr : List (Frame a)} {frame : Frame a}
    (found : m.program.findDecl? f = some d) (empty : d.params = #[])
    (ty : ImpureType.ofExpr? d.type = some t) (body : d.value = .code k)
    (plan : GroundFrame m rt f frame) :
    advance m p o ⟨.call f #[],fr,rt⟩ =
      .ok (.inr ⟨.code {result := some t} k,frame :: fr,rt⟩) := by
  cases plan with
  | ground kind miss =>
    simp [advance,invoke,found,empty,ty,kind,body,miss,need,ensure,Bind.bind,Except.bind]; rfl
  | load kind eager miss =>
    simp [advance,invoke,found,empty,ty,kind,body,eager,miss,need,ensure,Bind.bind,Except.bind]; rfl

theorem ground_hit {fr : List (Frame a)} (found : m.program.findDecl? f = some d) (empty : d.params = #[])
    (ty : ImpureType.ofExpr? d.type = some t) (kind : (m.metaOf f).initClass = .simpleGround ∨ (m.metaOf f).initClass = .closedLazy)
    (hit : rt.globals.lookup f = some v) :
    advance m p o ⟨.call f #[],fr,rt⟩ = .ok (.inr ⟨.ret v,fr,rt⟩) := by
  rcases kind with kind | kind <;>
    simp [advance,invoke,found,empty,ty,kind,hit,need,ensure,Bind.bind,Except.bind] <;> rfl

private theorem final_rights :
    Permissions h noSlots (State.roots ⟨.ret v,[],rt⟩ m (locals (a := a) [] base)) := by
  change Permissions _ _ (({owned := base} : Roots).add v false)
  cases e : v.loc? <;> constructor <;> simp [Roots.add,e,noSlots]

theorem GroundRule.progress {ctrl : Control a} {fr : List (Frame a)}
    (wf : m.WF a) (adm : ExternalOracle.Admissible m o)
    (pre : Owned m ⟨ctrl,fr,rt⟩ [] noSlots base) (rule : GroundRule m rt ctrl fr) :
    Progress m base p o ⟨ctrl,fr,rt⟩ [] [] noSlots noSlots := by
  cases rule with
  | @enter f d t k frame found empty ty body plan =>
    refine progress_more wf adm pre (plan.enter found empty ty body) ?_ ?_ ?_
    · cases plan <;> rfl
    · refine ⟨rfl,fun _ => ?_,fun q w disp ret => by cases ret⟩
      cases plan <;> simp [State.roots,Roots.arguments,found,empty,savedRoots]
    · cases plan <;> constructor <;> simp [State.roots,savedRoots,locals,noSlots]
  | @hit f d t k v found empty ty body kind hit =>
    let out : State a := ⟨.ret v,[],rt⟩
    let st : State a := ⟨.call f #[],[],rt⟩
    have run : step m p o st = .inr out := by rw [step,ground_hit found empty ty kind hit]
    have use : StepUse m st out noSlots noSlots (locals (a := a) [] base) (locals (a := a) [] base) := by
      refine ⟨⟨_,_,_,_,.refl,⟨rfl,fun _ => rfl,?_⟩,.rebind ?_⟩,final_rights⟩
      · rintro q w ⟨_,d',find,attr,_⟩ _
        change m.program.findDecl? f = some d' at find
        rw [found] at find; cases find; rw [body] at attr; contradiction
      · intro i
        have roots : st.roots m (locals (a := a) [] base) = {owned := base} := by
          simp [st,State.roots,savedRoots,locals,Roots.arguments,found,empty]
        rw [roots]
        change _ = (({owned := base} : Roots).add v false).shares i ∨ _
        by_cases pt : pointsTo v i
        · obtain ⟨l₁,l₂,eq,_⟩ := List.lookup_eq_some_iff.mp hit
          obtain ⟨c,cell,live,perm⟩ := pre.heap.global (f,v) (by simp [eq]) _ pt
          exact .inr ⟨c,cell,live,.inl perm⟩
        · left
          unfold pointsTo at pt
          cases e : v.loc? with
          | none => simp [Roots.add,e]
          | some l =>
            have ne : l ≠ i := by simpa [e] using pt
            simp [Roots.add,e,Roots.shares,ne]
    exact .more run use ⟨rfl,step_ownership wf adm pre.heap use run⟩
  | @ground v =>
    obtain ⟨g,act⟩ := pre.heap.maintained.persist_progress (v := v)
      (fun i pt => pre.heap.rootsLive i (Roots.add_live pt))
    refine progress_more (next := ⟨.ret v,[],{rt with heap := g}⟩)
      wf adm pre ?_ rfl ⟨rfl,rfl⟩ final_rights
    simp [advance,act,Bind.bind,Except.bind]; rfl
  | @cache v f =>
    obtain ⟨g,act⟩ := pre.heap.maintained.persist_progress (v := v)
      (fun i pt => pre.heap.rootsLive i (Roots.add_live pt))
    refine progress_more (next := ⟨.ret v,[],{rt with heap := g, globals := (f,v)::rt.globals}⟩)
      wf adm pre ?_ rfl ⟨rfl,rfl⟩ final_rights
    simp [advance,Spec.cache,act,Bind.bind,Except.bind,pure,Except.pure]

end Fir.LeanIR.Spec
