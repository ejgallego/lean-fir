import Fir.Compiler.LinkCoverage.CoreSource
import Fir.Compiler.LinkCoverage.CoreBuilders

/-!
# Runtime calls produced by argument lowering
-/

namespace Fir.Compiler.LinkCoverageGeneral.CoreCoverage
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.Contract Fir.Compiler.GeneralCoverage Fir.Compiler.LinkCoverage Internal

/-- Size checks which can depend on the input. All other operations have no
residual check. The per-descriptor bound is derived from the capture allocation. -/
def Fits : RuntimeOp → Prop
  | .literal (.str s) _ => StringFits s
  | .literal (.nat n) _ => NaturalFits n
  | .closureMatches _ arity _ => arity < UInt32.size
  | .closureProj _ _ _ index _ => CapturesFit index
  | .partialApply _ arity _ fields _ => arity < UInt32.size ∧ CapturesFit fields.size
  | _ => True

/-- All generated closure rows refer to actual declarations. -/
def Target (p : ImpureProgram) (name : Name) (arity : Nat) : Prop :=
  ∃ d ∈ p.decls, d.name = name ∧ d.params.size = arity

def Origin (p : ImpureProgram) : RuntimeOp → Prop
  | .partialApply name arity .. | .closureMatches name arity .. | .closureProj name arity .. =>
      Target p name arity
  | _ => True

/-- The lowering proof reuses the established ABI theorem for the raw operation table. -/
def Checked (p : ImpureProgram) (op : RuntimeOp) : Prop :=
  Origin p op ∧ (op.abiWellFormed = true → Fits op → CoreLinkableRuntimeOp op)

theorem opsAppend {P : RuntimeOp → Prop} {xs ys : List Instruction} :
    InstrsOps P (xs ++ ys) ↔ InstrsOps P xs ∧ InstrsOps P ys := by
  induction xs with
  | nil => simp [InstrsOps]
  | cons x rest ih => simp only [List.cons_append, InstrsOps, ih, and_assoc]

theorem opsFlatMap {α : Type} {P : RuntimeOp → Prop} {xs : List α} {f : α → List Instruction}
    (h : ∀ x ∈ xs, InstrsOps P (f x)) : InstrsOps P (xs.flatMap f) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    rw [List.flatMap_cons]
    exact opsAppend.mpr ⟨h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

theorem opsMap {α : Type} {P : RuntimeOp → Prop} {xs : List α} {f : α → Instruction}
    (h : ∀ x ∈ xs, InstrOps P (f x)) : InstrsOps P (xs.map f) := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

theorem foldPreserves {α β ε : Type} (p : β → Prop) (xs : Array α)
    (step : β → α → Except ε β) (start stop : β)
    (init : p start)
    (next : ∀ a x b, p a → step a x = .ok b → p b)
    (ok : xs.foldlM step start = .ok stop) : p stop := by
  rw [← Array.foldlM_toList] at ok
  generalize xs.toList = items at ok
  induction items generalizing start with
  | nil => cases ok; exact init
  | cons x rest ih =>
    rw [List.foldlM_cons] at ok
    cases hx : step start x with
    | error _ => simp [hx, Bind.bind, Except.bind] at ok
    | ok b => rw [hx] at ok; exact ih b (next start x b init hx) ok


theorem bindSuccess {α β ε : Type} {x : Except ε α} {next : α → Except ε β} {b : β}
    (h : x >>= next = .ok b) : ∃ a, x = .ok a ∧ next a = .ok b := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

variable {P : RuntimeOp → Prop}

theorem arg (ctx : Fir.Wasm.Context) (a : LCNF.Arg .impure)
    {p : List Instruction × AbiKind} (h : compileArg ctx a = .ok p) : InstrsOps P p.1 := by
  cases a with
  | type _ h => nomatch h
  | erased => cases h; exact ⟨trivial,trivial⟩
  | fvar v =>
    simp only [compileArg] at h
    split at h
    · cases h; exact ⟨trivial,trivial⟩
    · cases h

private theorem declArg (ctx : Fir.Wasm.Context) (prm : LCNF.Param .impure) (a : LCNF.Arg .impure)
    {p : List Instruction × AbiKind} (h : compileDeclarationArgument ctx prm a = .ok p) :
    InstrsOps P p.1 := by
  unfold compileDeclarationArgument at h
  obtain ⟨⟨xs,k⟩, hx, h⟩ := bindSuccess h
  obtain ⟨r, _, h⟩ := bindSuccess h
  cases r <;> cases h
  · exact ⟨trivial,trivial⟩
  · exact arg ctx a hx

private theorem partialArg (ctx : Fir.Wasm.Context) (prm : LCNF.Param .impure) (k : AbiKind)
    (a : LCNF.Arg .impure) {p : List Instruction × AbiKind}
    (h : compilePartialArgument ctx prm k a = .ok p) : InstrsOps P p.1 := by
  unfold compilePartialArgument at h
  obtain ⟨⟨xs,t⟩, hx, h⟩ := bindSuccess h
  dsimp only at h
  split at h
  · cases h
  · cases h; exact declArg ctx prm a hx

private def emitted (p : List Instruction × Array AbiKind) : Prop := InstrsOps P p.1

theorem args (ctx : Fir.Wasm.Context) (as : Array (LCNF.Arg .impure))
    {p : List Instruction × Array AbiKind} (h : compileArgs ctx as = .ok p) : InstrsOps P p.1 := by
  unfold compileArgs at h
  refine foldPreserves (emitted (P := P)) _ _ ([],#[]) _ (by exact True.intro) ?_ h
  rintro ⟨xs,ks⟩ a out ok step
  obtain ⟨⟨ys,k⟩, hy, step⟩ := bindSuccess step
  cases step
  exact opsAppend.mpr ⟨ok, arg ctx a hy⟩

theorem declArgs (ctx : Fir.Wasm.Context) (d : LCNF.Decl .impure)
    (as : Array (LCNF.Arg .impure)) {p : List Instruction × Array AbiKind}
    (h : compileDeclarationArguments ctx d as = .ok p) : InstrsOps P p.1 := by
  unfold compileDeclarationArguments at h
  split at h
  · cases h
  refine foldPreserves (emitted (P := P)) _ _ ([],#[]) _ (by exact True.intro) ?_ h
  rintro ⟨xs,ks⟩ a out ok step
  obtain ⟨k, _, step⟩ := bindSuccess step
  obtain ⟨⟨ys,t⟩, hy, step⟩ := bindSuccess step
  dsimp only at step
  split at step
  · cases step
    exact opsAppend.mpr ⟨ok, declArg ctx _ _ hy⟩
  · cases step

theorem partialArgs (ctx : Fir.Wasm.Context) (d : LCNF.Decl .impure)
    (as : Array (LCNF.Arg .impure)) {p : List Instruction × Array AbiKind}
    (h : compilePartialArguments ctx d as = .ok p) : InstrsOps P p.1 := by
  unfold compilePartialArguments at h
  split at h
  · cases h
  obtain ⟨ks, _, h⟩ := bindSuccess h
  refine foldPreserves (emitted (P := P)) _ _ ([],#[]) _ (by exact True.intro) ?_ h
  rintro ⟨xs,ks⟩ a out ok step
  obtain ⟨⟨ys,t⟩, hy, step⟩ := bindSuccess step
  cases step
  exact opsAppend.mpr ⟨ok, partialArg ctx _ _ _ hy⟩

theorem listMapM {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) : ys.length = xs.length ∧ ∀ y ∈ ys, ∃ x ∈ xs, f x = some y := by
  induction xs generalizing ys with
  | nil => cases h; simp
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some y =>
      cases ht : xs.mapM f with
      | none => simp [hx,ht] at h
      | some zs =>
        simp [hx,ht] at h
        subst ys
        obtain ⟨len,mem⟩ := ih ht
        refine ⟨by simp [len], fun v hv => ?_⟩
        rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨x, List.mem_cons_self, hx⟩
        · obtain ⟨a,ma,eq⟩ := mem v hv
          exact ⟨a, List.mem_cons_of_mem _ ma, eq⟩

open Lean Elab Command in
local elab "op_priv " mod:ident decl:ident " as " localName:ident : command => do
  let env ← getEnv
  let full := mkPrivateNameCore mod.getId decl.getId
  unless env.contains full do
    throwError "private declaration not found: {full}"
  let ns ← getCurrNamespace
  modifyEnv fun e => addAlias e (ns ++ localName.getId) full

op_priv Fir.Wasm.ABI Fir.Wasm.canonicalAbiKind? as canonicalKind

private theorem abiNoToken (e : Expr) : abiKind? e ≠ .ok (some .reuseToken) := by
  intro h
  unfold abiKind? at h
  split at h
  · rename_i k canonical
    cases h
    unfold canonicalKind at canonical
    split at canonical <;> cases canonical
  · have step {c : Prop} [Decidable c] {a b : Except AbiError (Option AbiKind)}
        (eq : (if c then a else b) = .ok (some .reuseToken))
        (no : a = .ok (some .reuseToken) → False) : b = .ok (some .reuseToken) := by
      split at eq
      · exact (no eq).elim
      · exact eq
    repeat have h := step h (by intro bad; cases bad)
    cases h

theorem parameters {p : ImpureProgram} {d : LCNF.Decl .impure} {ks : Array AbiKind}
    (h : declarationParameterKinds? p d = some ks) :
    ks.size = d.params.size ∧ ∀ k ∈ ks, k ≠ .reuseToken := by
  have mapped : d.params.toList.mapM (declarationParamKind? p d) = some ks.toList := by
    unfold declarationParameterKinds? at h
    simpa [← Array.toList_mapM] using congrArg (Option.map Array.toList) h
  obtain ⟨len, mem⟩ := listMapM mapped
  refine ⟨by simpa using len, fun k hk e => ?_⟩
  subst k
  obtain ⟨param,_,kind⟩ := mem _ (Array.mem_toList_iff.mpr hk)
  unfold declarationParamKind? at kind
  cases hAbi : abiKind? param.type with
  | error _ => simp [hAbi] at kind
  | ok k =>
    cases k with
    | none => simp [hAbi] at kind
    | some k =>
      simp only [hAbi] at kind
      split at kind
      · cases kind
      · cases kind; exact abiNoToken _ hAbi

theorem target_of_find {p : ImpureProgram} {name : Name} {d : LCNF.Decl .impure}
    (found : p.findDecl? name = some d) : Target p name d.params.size := by
  unfold Program.findDecl? at found
  rw [← Array.find?_toList] at found
  exact ⟨d, Array.mem_toList_iff.mp (List.mem_of_find?_eq_some found),
    eq_of_beq (List.find?_some (p := fun v : LCNF.Decl .impure => v.name == name) found), rfl⟩

end Fir.Compiler.LinkCoverageGeneral.CoreCoverage
