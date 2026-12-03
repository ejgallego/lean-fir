import FirBlueprint.Targets.ScalarFragmentUniversalLowering

open Fir.Wasm
open FirBlueprint.Targets.ScalarFragment
open private FirBlueprint.Targets.ScalarFragment.ScalarPhysicalPrefix FirBlueprint.Targets.ScalarFragment.ScalarPhysicalBody
  FirBlueprint.Targets.ScalarFragment.ScalarPhysicalRef FirBlueprint.Targets.ScalarFragment.ScalarPhysicalRef.call FirBlueprint.Targets.ScalarFragment.ScalarPhysicalRef.iff FirBlueprint.Targets.ScalarFragment.scalarCheckState
  FirBlueprint.Targets.ScalarFragment.ScalarPhysicalPrefix.checked FirBlueprint.Targets.ScalarFragment.ScalarPhysicalPrefix.depth
  FirBlueprint.Targets.ScalarFragment.ScalarPhysicalPrefix.references FirBlueprint.Targets.ScalarFragment.ScalarPhysicalBody.checked
  FirBlueprint.Targets.ScalarFragment.ScalarPhysicalBody.depth FirBlueprint.Targets.ScalarFragment.ScalarPhysicalBody.references
  FirBlueprint.Targets.ScalarFragment.scalarTapeAppend from FirBlueprint.Targets.ScalarFragmentUniversalLowering
open private FirBlueprint.Targets.CoreFragment.emptyResultTypes FirBlueprint.Targets.CoreFragment.numericTape
  from FirBlueprint.Targets.CoreFragmentAcceptance

namespace FirBlueprint.Targets.UnifiedFragment

/-- Type evidence for translated instructions. The depth counts real Wasm
control frames, including the anonymous frames introduced by conditionals. -/
inductive PhysicalBody (sigs : Nat → Option Wasm.FuncType) (locals : List AbiKind) (result : AbiKind) :
    Nat → Wasm.Program → Bool → Prop where
  | plain {d body ends} (code : FirBlueprint.Targets.ScalarFragment.ScalarPhysicalBody sigs locals result body ends) :
      PhysicalBody sigs locals result d body ends
  | letBind {d p tail ends} (before : FirBlueprint.Targets.ScalarFragment.ScalarPhysicalPrefix sigs locals [] [] p)
      (rest : PhysicalBody sigs locals result d tail ends) : PhysicalBody sigs locals result d (p ++ tail) ends
  | effect {d p i tail ends} (read : FirBlueprint.Targets.ScalarFragment.ScalarPhysicalPrefix sigs locals [] [.i32] p)
      (call : sigs i = some ⟨[.i32], []⟩) (rest : PhysicalBody sigs locals result d tail ends) :
      PhysicalBody sigs locals result d (p ++ .call i :: tail) ends
  | branch {d p yes no endYes endNo} (test : FirBlueprint.Targets.ScalarFragment.ScalarPhysicalPrefix sigs locals [] [.i32] p)
      (y : PhysicalBody sigs locals result (d+1) yes endYes) (n : PhysicalBody sigs locals result (d+1) no endNo) :
      PhysicalBody sigs locals result d (p ++ [.iff 0 0 yes no]) false
  | joinPoint {d entry dest endEntry ends} (inside : PhysicalBody sigs locals result (d+1) entry endEntry)
      (rest : PhysicalBody sigs locals result d dest ends) : PhysicalBody sigs locals result d (.block 0 0 entry :: dest) ends
  | jump {d p i} (args : FirBlueprint.Targets.ScalarFragment.ScalarPhysicalPrefix sigs locals [] [] p) (inside : i < d) :
      PhysicalBody sigs locals result d (p ++ [.br i]) true

private abbrev TargetsFit (d : Nat) (labels : List Wasm.LabelType) :=
  ∀ i < d, labels[i]? = some (0, some [])

private theorem innerTargets {d labels} (targets : TargetsFit d labels) : TargetsFit (d+1) ((0, some []) :: labels) := by
  intro i bound
  cases i with
  | zero => rfl
  | succ i => exact targets i (by omega)

theorem PhysicalBody.checked {m : Wasm.Module} {locals : List AbiKind}
    {kind : AbiKind} {d : Nat} {body : Wasm.Program} {ends : Bool}
    (code : PhysicalBody m.funcSig? locals kind d body ends)
    (labels : List Wasm.LabelType) (targets : TargetsFit d labels) (initialized transfers : List Nat) :
    ∃ final : Wasm.CheckState, final.stack = [] ∧ final.unreachable = ends ∧ ∀ rest,
      Wasm.Program.checkTypes m (locals.map FirTalos.abiKind) [FirTalos.abiKind kind] labels (body ++ rest)
        (FirBlueprint.Targets.ScalarFragment.scalarCheckState [] initialized transfers) =
      Wasm.Program.checkTypes m (locals.map FirTalos.abiKind) [FirTalos.abiKind kind] labels rest final := by
  induction code generalizing labels initialized transfers with
  | plain code => exact code.checked labels initialized transfers
  | letBind before _ ih =>
    obtain ⟨updated, typed⟩ := before.checked [FirTalos.abiKind kind] labels initialized transfers
    obtain ⟨final, empty, ending, later⟩ := ih labels targets updated transfers
    exact ⟨final, empty, ending, fun rest => by rw [List.append_assoc, typed, later]⟩
  | @branch _ prefixCode yes no _ _ before _ _ ihYes ihNo =>
    obtain ⟨updated, tested⟩ := before.checked [FirTalos.abiKind kind] labels initialized transfers
    obtain ⟨y, yEmpty, _, yChecked⟩ := ihYes ((0, some []) :: labels) (innerTargets targets) updated []
    obtain ⟨n, nEmpty, _, nChecked⟩ := ihNo ((0, some []) :: labels) (innerTargets targets) updated []
    have yBody : Wasm.Program.checkTypes m (locals.map FirTalos.abiKind) [FirTalos.abiKind kind]
        ((0, some []) :: labels) yes (FirBlueprint.Targets.ScalarFragment.scalarCheckState [] updated []) = .ok (some y) := by
      simpa [Wasm.Program.checkTypes, pure, Except.pure] using yChecked []
    have nBody : Wasm.Program.checkTypes m (locals.map FirTalos.abiKind) [FirTalos.abiKind kind]
        ((0, some []) :: labels) no (FirBlueprint.Targets.ScalarFragment.scalarCheckState [] updated []) = .ok (some n) := by
      simpa [Wasm.Program.checkTypes, pure, Except.pure] using nChecked []
    refine ⟨{ stack := [], initialized := updated, transfers := Wasm.lowerTransfers y.transfers ++
      Wasm.lowerTransfers n.transfers ++ transfers }, rfl, rfl, ?_⟩
    intro rest
    rw [List.append_assoc, tested, List.cons_append, List.nil_append, Wasm.Program.checkTypes]
    simp only [FirBlueprint.Targets.ScalarFragment.scalarCheckState, List.map_nil] at yBody nBody
    simp [FirBlueprint.Targets.ScalarFragment.scalarCheckState, Wasm.CheckState.applySig, Wasm.CheckState.popExpected, Wasm.checkedCompat,
      Wasm.Module.vtCompat, Wasm.declaredTypes?, yBody, nBody,
      FirBlueprint.Targets.CoreFragment.emptyResultTypes _ _ yEmpty,
      FirBlueprint.Targets.CoreFragment.emptyResultTypes _ _ nEmpty, Bind.bind, Except.bind, pure, Except.pure]
  | @effect _ p i tail ends read call _ ih =>
    obtain ⟨updated, fetched⟩ := read.checked [FirTalos.abiKind kind] labels initialized transfers
    obtain ⟨final, empty, ending, later⟩ := ih labels targets updated transfers
    refine ⟨final, empty, ending, fun rest => ?_⟩
    rw [List.append_assoc, fetched, List.cons_append, Wasm.Program.checkTypes.eq_def]
    simpa [Wasm.Instruction.straightSig, call, FirBlueprint.Targets.ScalarFragment.scalarCheckState, Wasm.CheckState.applySig,
      Wasm.CheckState.popExpected, Wasm.checkedCompat, Wasm.Module.vtCompat, Functor.map,
      Except.map, Bind.bind, Except.bind, pure, Except.pure] using later rest
  | @jump _ p i args bound =>
    obtain ⟨updated, stored⟩ := args.checked [FirTalos.abiKind kind] labels initialized transfers
    refine ⟨{ stack := [], initialized := updated, transfers := i :: transfers, unreachable := true }, rfl, rfl, ?_⟩
    intro rest
    rw [List.append_assoc, stored, List.cons_append, List.nil_append, Wasm.Program.checkTypes]
    simp [Wasm.CheckState.branchTo, targets i bound, Wasm.CheckState.applySig, FirBlueprint.Targets.ScalarFragment.scalarCheckState,
      Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
  | @joinPoint _ entry dest _ _ _ _ inner outer =>
    obtain ⟨out, empty, _, innerCheck⟩ := inner _ (innerTargets targets) initialized []
    have bodyCheck : Wasm.Program.checkTypes m (locals.map FirTalos.abiKind) [FirTalos.abiKind kind]
        ((0, some []) :: labels) entry (FirBlueprint.Targets.ScalarFragment.scalarCheckState [] initialized []) = .ok (some out) := by
      simpa [Wasm.Program.checkTypes, pure, Except.pure] using innerCheck []
    obtain ⟨final, noStack, endEq, tail⟩ := outer labels targets initialized (Wasm.lowerTransfers out.transfers ++ transfers)
    refine ⟨final, noStack, endEq, ?_⟩
    intro rest
    rw [List.cons_append, Wasm.Program.checkTypes.eq_def]
    simp only [FirBlueprint.Targets.ScalarFragment.scalarCheckState, List.map_nil] at bodyCheck
    simpa [FirBlueprint.Targets.ScalarFragment.scalarCheckState, Wasm.CheckState.applySig, Wasm.declaredTypes?, bodyCheck,
      FirBlueprint.Targets.CoreFragment.emptyResultTypes _ _ empty, Bind.bind, Except.bind, pure, Except.pure] using tail rest

private theorem nilDepth (d : Nat) : Wasm.Program.checkBranchDepth d [] = .ok () := by
  rw [Wasm.Program.checkBranchDepth.eq_def]
  rfl

theorem PhysicalBody.depth {sigs locals result d body ends} (code : PhysicalBody sigs locals result d body ends)
    (rest : Wasm.Program) (ok : rest.checkBranchDepth d = .ok ()) : Wasm.Program.checkBranchDepth d (body ++ rest) = .ok () := by
  induction code generalizing rest with
  | plain code => exact code.depth _ rest ok
  | letBind before _ ih => rw [List.append_assoc]; exact before.depth _ (ih _ ok)
  | effect read _ _ ih =>
    rw [List.append_assoc]
    apply read.depth
    have tail := ih _ ok
    rw [Wasm.Program.checkBranchDepth.eq_def] at tail
    rw [List.cons_append, Wasm.Program.checkBranchDepth.eq_def]
    simpa only [List.forIn'_cons, Bind.bind, Except.bind, pure, Except.pure] using tail
  | @jump d p i args bound =>
    rw [List.append_assoc]
    apply args.depth
    rw [Wasm.Program.checkBranchDepth.eq_def] at ok
    rw [List.cons_append, List.nil_append, Wasm.Program.checkBranchDepth.eq_def]
    simpa only [List.forIn'_cons, ite_eq_right (by omega : ¬ i > d), Bind.bind, Except.bind, pure, Except.pure] using ok
  | @branch d _ yes no _ _ before _ _ iy ino =>
    have y : yes.checkBranchDepth (d+1) = .ok () := by simpa using iy [] (nilDepth _)
    have n : no.checkBranchDepth (d+1) = .ok () := by simpa using ino [] (nilDepth _)
    rw [List.append_assoc]
    apply before.depth
    rw [Wasm.Program.checkBranchDepth.eq_def] at ok
    rw [List.cons_append, List.nil_append, Wasm.Program.checkBranchDepth.eq_def]
    simpa only [List.forIn'_cons, y, n, Bind.bind, Except.bind, pure, Except.pure] using ok
  | @joinPoint d entry dest _ _ _ _ inner outer =>
    have e : entry.checkBranchDepth (d+1) = .ok () := by simpa using inner [] (nilDepth _)
    have tail := outer _ ok
    rw [Wasm.Program.checkBranchDepth.eq_def] at tail
    rw [List.cons_append, Wasm.Program.checkBranchDepth.eq_def]
    simpa only [List.forIn'_cons, e, Bind.bind, Except.bind, pure, Except.pure] using tail

inductive PhysicalReference (m : Wasm.Module) (n : Nat) : Wasm.Instruction → Prop where
  | scalar {i} (ref : FirBlueprint.Targets.ScalarFragment.ScalarPhysicalRef m n i) : PhysicalReference m n i
  | block (body : Wasm.Program) : PhysicalReference m n (.block 0 0 body)
  | br (i : Nat) : PhysicalReference m n (.br i)

theorem PhysicalBody.references {m locals result d body ends}
    (code : PhysicalBody m.funcSig? locals result d body ends) :
    ∀ i ∈ body.allInstrs, PhysicalReference m locals.length i := by
  induction code with
  | plain code => exact fun i h => .scalar (code.references i h)
  | letBind before _ ih =>
    intro i mem
    rw [FirBlueprint.Targets.ScalarFragment.scalarTapeAppend] at mem
    exact (List.mem_append.mp mem).elim (fun h => .scalar (before.references i h)) (ih i)
  | effect read call _ ih =>
    intro i mem
    rw [FirBlueprint.Targets.ScalarFragment.scalarTapeAppend] at mem
    rcases List.mem_append.mp mem with h | h
    · exact .scalar (read.references i h)
    · rw [FirBlueprint.Targets.CoreFragment.numericTape, List.flatMap_cons, ← FirBlueprint.Targets.CoreFragment.numericTape] at h
      rcases List.mem_cons.mp h with rfl | m
      · exact .scalar (FirBlueprint.Targets.ScalarFragment.ScalarPhysicalRef.call call)
      · exact ih i m
  | jump args bound =>
    intro i mem
    rw [FirBlueprint.Targets.ScalarFragment.scalarTapeAppend] at mem
    rcases List.mem_append.mp mem with h | h
    · exact .scalar (args.references i h)
    · rw [FirBlueprint.Targets.CoreFragment.numericTape] at h
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_singleton] at h
      exact h ▸ .br _
  | branch test _ _ y n =>
    intro i mem
    rw [FirBlueprint.Targets.ScalarFragment.scalarTapeAppend] at mem
    rcases List.mem_append.mp mem with h | h
    · exact .scalar (test.references i h)
    · rw [FirBlueprint.Targets.CoreFragment.numericTape] at h
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.mem_append] at h
      rcases h with rfl | h | h
      · exact .scalar (FirBlueprint.Targets.ScalarFragment.ScalarPhysicalRef.iff _ _)
      · exact y i h
      · exact n i h
  | joinPoint _ _ inner outer =>
    intro i mem
    rw [FirBlueprint.Targets.CoreFragment.numericTape, List.flatMap_cons, ← FirBlueprint.Targets.CoreFragment.numericTape] at mem
    simp only [List.cons_append, List.mem_cons, List.mem_append] at mem
    rcases mem with rfl | h | h
    · exact .block _
    · exact inner i h
    · exact outer i h

end FirBlueprint.Targets.UnifiedFragment
