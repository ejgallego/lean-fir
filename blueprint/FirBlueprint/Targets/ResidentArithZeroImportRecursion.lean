import FirBlueprint.Targets.ResidentArithZeroImportExecution

open FirBlueprint.Contracts.ArithFragment Fir.Wasm.Concrete

namespace FirBlueprint.Targets.ResidentArithZeroImport

/-- Pre-link index order for the two recursive examples. First-use ordering
places the threshold literal first, followed by the base literal. -/
def recursiveEntry (oneSlot : Nat) : Wasm.Function :=
  { params := [.i32], locals := List.replicate 7 .i32, results := [.i32]
    body := [.call 0, .localSet 1, .localGet 0, .localGet 1, .call 2, .localSet 2,
      .localGet 2, .const 1, .eq,
      .iff 0 0 [.call 1, .localSet 3, .localGet 3, .ret]
        [.call oneSlot, .localSet 4, .localGet 0, .localGet 4, .call 3, .localSet 5,
         .localGet 5, .call 5, .localSet 6, .localGet 0, .localGet 6, .call 4,
         .localSet 7, .localGet 7, .ret]] }

def recursiveTable (test combine : NatOperation) (threshold base oneSlot : Nat) : List CallRow :=
  [.literal threshold, .literal base, .arithmetic test 1, .arithmetic .sub 2,
   .arithmetic combine 3, .localFunction (recursiveEntry oneSlot) 0]

private abbrev entryLocals (oneSlot n : Nat) :=
  (recursiveEntry oneSlot).toLocals [.i32 (word n)]

private theorem recursiveExecution (test combine : NatOperation) (threshold base oneSlot : Nat)
    (spec : Nat → Nat) (testSmall : threshold ≤ maxImmediatePayload)
    (testFits : ∀ n, resultFits test n threshold)
    (testWord : ∀ n, resultWord test n threshold = if n = 0 then 1 else 0)
    (baseWord : spec 0 = base)
    (combineFits : ∀ n, spec (n+1) ≤ maxImmediatePayload → resultFits combine (n+1) (spec n))
    (combineWord : ∀ n, resultWord combine (n+1) (spec n) = word (spec (n+1)))
    (one : (recursiveTable test combine threshold base oneSlot)[oneSlot]? = some (.literal 1))
    (n : Nat) (small : ∀ j ≤ n, j ≤ maxImmediatePayload ∧ spec j ≤ maxImmediatePayload) :
    ImmediateExecution (recursiveTable test combine threshold base oneSlot)
      (recursiveEntry oneSlot).body (entryLocals oneSlot n) [.i32 (word (spec n))] := by
  induction n with
  | zero =>
    apply ImmediateExecution.literal (i := 0) rfl testSmall
    apply ImmediateExecution.set rfl rfl
    apply ImmediateExecution.get rfl
    apply ImmediateExecution.get rfl
    apply ImmediateExecution.arithmetic (i := 2) rfl rfl (small 0 (by omega)).1 testSmall (testFits 0)
    rw [testWord]
    apply ImmediateExecution.set rfl rfl
    apply ImmediateExecution.get rfl
    apply ImmediateExecution.const
    apply ImmediateExecution.eq rfl
    apply ImmediateExecution.branch rfl
    apply ImmediateExecution.literal (i := 1) rfl (baseWord ▸ (small 0 (by omega)).2)
    apply ImmediateExecution.set rfl rfl
    apply ImmediateExecution.get rfl
    rw [baseWord]
    exact .ret
  | succ n ih =>
    have prev := ih (fun j hj => small j (by omega))
    have atN := small n (by omega)
    have atSucc := small (n+1) (by omega)
    apply ImmediateExecution.literal (i := 0) rfl testSmall
    apply ImmediateExecution.set rfl rfl
    apply ImmediateExecution.get rfl
    apply ImmediateExecution.get rfl
    apply ImmediateExecution.arithmetic (i := 2) rfl rfl atSucc.1 testSmall (testFits (n+1))
    rw [testWord, ite_eq_right (Nat.succ_ne_zero n)]
    apply ImmediateExecution.set rfl rfl
    apply ImmediateExecution.get rfl
    apply ImmediateExecution.const
    apply ImmediateExecution.eq rfl
    apply ImmediateExecution.branch rfl
    apply ImmediateExecution.literal one (by decide)
    apply ImmediateExecution.set rfl rfl
    apply ImmediateExecution.get rfl
    apply ImmediateExecution.get rfl
    apply ImmediateExecution.arithmetic (i := 3) (op := .sub) (b := 1) rfl rfl atSucc.1 (by decide) trivial
    apply ImmediateExecution.set rfl rfl
    apply ImmediateExecution.get rfl
    apply ImmediateExecution.localCall (i := 5) rfl prev
    apply ImmediateExecution.set rfl rfl
    apply ImmediateExecution.get rfl
    apply ImmediateExecution.get rfl
    apply ImmediateExecution.arithmetic (i := 4) rfl rfl atSucc.1 atN.2 (combineFits n atSucc.2)
    rw [combineWord]
    apply ImmediateExecution.set rfl rfl
    apply ImmediateExecution.get rfl
    exact .ret

def factorialTable := recursiveTable .eq .mul 0 1 1
def triangularTable := recursiveTable .lt .add 1 0 0

theorem factorialExecution (n : Nat) (fits : n.factorial ≤ maxImmediatePayload) :
    ImmediateExecution factorialTable (recursiveEntry 1).body (entryLocals 1 n)
      [.i32 (word n.factorial)] := by
  apply recursiveExecution .eq .mul 0 1 1 Nat.factorial (by decide) (fun _ => trivial)
    (fun _ => rfl) rfl (fun _ h => by simpa [resultFits, Nat.factorial_succ] using h)
    (fun _ => rfl) rfl
  intro j hj
  have fac := (Nat.factorial_le hj).trans fits
  exact ⟨(Nat.self_le_factorial j).trans fac, fac⟩

def triangular (n : Nat) := n * (n + 1) / 2

private theorem triangularSucc (n : Nat) : triangular (n+1) = n+1 + triangular n := by
  unfold triangular
  have product : (n+1)*(n+1+1) = 2*(n+1) + n*(n+1) := by ring
  rw [product]
  omega

theorem triangularExecution (n : Nat) (fits : triangular n ≤ maxImmediatePayload) :
    ImmediateExecution triangularTable (recursiveEntry 0).body (entryLocals 0 n)
      [.i32 (word (triangular n))] := by
  apply recursiveExecution .lt .add 1 0 0 triangular (by decide) (fun _ => trivial)
    (fun n => by cases n <;> rfl) rfl
    (fun n h => by simpa [resultFits, triangularSucc] using h)
    (fun n => by rw [triangularSucc, resultWord]) rfl
  intro j hj
  have mono : Monotone triangular := monotone_nat_of_le_succ (fun i => by rw [triangularSucc]; omega)
  have bound := (mono hj).trans fits
  refine ⟨?_, bound⟩
  cases j with
  | zero => omega
  | succ j => rw [triangularSucc] at bound; omega

end FirBlueprint.Targets.ResidentArithZeroImport
