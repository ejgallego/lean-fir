import FirBlueprint.Targets.ResidentArithZeroImportHelpers

open FirBlueprint.Contracts.ArithFragment Fir.Wasm.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.ResidentArithZeroImport

/-- Rows use the original adapter's index space. Each surviving call records
its linked index. Local rows retain the original body, including recursive calls. -/
inductive CallRow where
  | literal (n : Nat)
  | arithmetic (op : NatOperation) (dst : Nat)
  | localFunction (fn : Wasm.Function) (dst : Nat)

def relocate (table : List CallRow) : Wasm.Program → Wasm.Program
  | [] => []
  | .call i :: rest =>
    (match table[i]? with
     | some (.literal n) => if n ≤ maxImmediatePayload then .const (word n) else .unreachable
     | some (.arithmetic _ dst) | some (.localFunction _ dst) => .call dst
     | none => .call i) :: relocate table rest
  | .iff ps rs yes no :: rest =>
    .iff ps rs (relocate table yes) (relocate table no) :: relocate table rest
  | i :: rest => i :: relocate table rest
termination_by p => sizeOf p

/-- Successful finite executions before relocation. A recursive call requires
a smaller execution of its body. Only the taken case arm needs a derivation.
The arithmetic premises are on the executed operands and result. -/
inductive ImmediateExecution (table : List CallRow) :
    Wasm.Program → Wasm.Locals → List Wasm.Value → Prop where
  | ret : ImmediateExecution table (.ret :: tail) l l.values
  | get (read : l.get i = some v)
      (next : ImmediateExecution table tail { l with values := v :: l.values } out) :
      ImmediateExecution table (.localGet i :: tail) l out
  | set (stack : l.values = v :: vs) (write : l.set? i v = some u)
      (next : ImmediateExecution table tail { u with values := vs } out) :
      ImmediateExecution table (.localSet i :: tail) l out
  | const (next : ImmediateExecution table tail { l with values := .i32 w :: l.values } out) :
      ImmediateExecution table (.const w :: tail) l out
  | eq (stack : l.values = .i32 b :: .i32 a :: vs)
      (next : ImmediateExecution table tail { l with values := .i32 (if a = b then 1 else 0) :: vs } out) :
      ImmediateExecution table (.eq :: tail) l out
  | branch (stack : l.values = .i32 c :: vs)
      (arm : ImmediateExecution table (if c ≠ 0 then yes else no) { l with values := vs } out) :
      ImmediateExecution table (.iff ps rs yes no :: tail) l out
  | literal (row : table[i]? = some (.literal n)) (small : n ≤ maxImmediatePayload)
      (next : ImmediateExecution table tail { l with values := .i32 (word n) :: l.values } out) :
      ImmediateExecution table (.call i :: tail) l out
  | arithmetic (row : table[i]? = some (.arithmetic op dst))
      (stack : l.values = .i32 (word b) :: .i32 (word a) :: rest)
      (left : a ≤ maxImmediatePayload) (right : b ≤ maxImmediatePayload) (fits : resultFits op a b)
      (next : ImmediateExecution table tail { l with values := .i32 (resultWord op a b) :: rest } out) :
      ImmediateExecution table (.call i :: tail) l out
  | localCall (row : table[i]? = some (.localFunction fn dst))
      (callee : ImmediateExecution table fn.body (fn.toLocals (l.values.take fn.numParams).reverse) calleeOut)
      (next : ImmediateExecution table tail
        { l with values := calleeOut.take fn.results.length ++ l.values.drop fn.numParams } out) :
      ImmediateExecution table (.call i :: tail) l out

structure Installed (table : List CallRow) (m : Wasm.Module) : Prop where
  closed : m.imports = []
  helper : ∀ {i : Nat} {op : NatOperation} {dst : Nat}, table[i]? = some (.arithmetic op dst) →
    ∃ ti suffix, m.funcs[dst]? = some (helperFunction op ti suffix)
  user : ∀ {i : Nat} {fn : Wasm.Function} {dst : Nat}, table[i]? = some (.localFunction fn dst) →
    ∃ ti suffix, m.funcs[dst]? = some { fn with typeIdx := ti, body := relocate table fn.body ++ suffix }

/-- Eliminate an entire table in one induction. Returns pass through case
joins and ignore any terminal marker inserted by the byte encoder. -/
theorem wp_replaceHostImportsWithDefined {host : Type} {table : List CallRow} {m : Wasm.Module}
    (installed : Installed table m) {p : Wasm.Program} {l : Wasm.Locals} {out : List Wasm.Value}
    (run : ImmediateExecution table p l out) (s : Wasm.Store host)
    (Q : Wasm.Assertion host) (returned : Q (.Return s out)) (suffix : Wasm.Program) :
    Wasm.wp m (relocate table p ++ suffix) Q s l Wasm.HostEnv.empty := by
  induction run generalizing Q suffix with
  | ret => simp [relocate, returned]
  | get read _ ih => simpa only [relocate, List.cons_append, Wasm.wp_localGet_cons, read] using ih Q returned suffix
  | set stack write _ ih => simpa only [relocate, List.cons_append, Wasm.wp_localSet_cons, stack, write] using ih Q returned suffix
  | const _ ih => simpa [relocate] using ih Q returned suffix
  | eq stack _ ih => simpa [relocate, stack] using ih Q returned suffix
  | branch stack _ ih =>
    simp only [relocate, List.cons_append]
    apply Wasm.wp_iff_cons stack
    split <;> rename_i h
    all_goals
      try simp only [not_not] at h
      simp [h] at ih
      have useIH := fun post hpost => ih post hpost []
      simp only [List.append_nil] at useIH
      apply useIH
      exact returned
  | literal row small _ ih => simpa [relocate, row, small] using ih Q returned suffix
  | @arithmetic _ rest _ _ _ _ _ _ _ row stack left right fits _ ih =>
    obtain ⟨ti, dead, found⟩ := installed.helper row
    have tw := helperTerminates Wasm.HostEnv.empty s _ installed.closed found _ _ left right fits rest
    rw [← stack] at tw
    simp only [relocate, row, List.cons_append]
    apply Wasm.wp_call_tw tw
    rintro _ _ ⟨rfl, rfl⟩
    exact ih Q returned suffix
  | @localCall i calleeOut tail l out fn dst row _ _ bodyIH nextIH =>
    obtain ⟨ti, dead, found⟩ := installed.user row
    let linked := { fn with typeIdx := ti, body := relocate table fn.body ++ dead }
    let post := fun (final : Wasm.Store host) values =>
      final = s ∧ values = calleeOut.take fn.results.length ++ l.values.drop fn.numParams
    have tw : Wasm.TerminatesWith Wasm.HostEnv.empty m dst s l.values post := by
      apply terminatesWith_of_wp_body_at (function := linked) (by simp [installed.closed])
        (by simpa [installed.closed] using found)
      exact bodyIH (FunctionBodyPost linked l.values post) ⟨rfl, rfl⟩ dead
    simp only [relocate, row, List.cons_append]
    apply Wasm.wp_call_tw tw
    rintro _ _ ⟨rfl, rfl⟩
    exact nextIH Q returned suffix

theorem terminatesWith_replaceHostImportsWithDefined {host : Type} {table : List CallRow}
    {m : Wasm.Module} (installed : Installed table m) {i dst : Nat} {fn : Wasm.Function}
    (row : table[i]? = some (.localFunction fn dst)) (s : Wasm.Store host) (args out : List Wasm.Value)
    (run : ImmediateExecution table fn.body (fn.toLocals (args.take fn.numParams).reverse) out) :
    Wasm.TerminatesWith Wasm.HostEnv.empty m dst s args (fun final vs =>
      final = s ∧ vs = out.take fn.results.length ++ args.drop fn.numParams) := by
  obtain ⟨ti, dead, found⟩ := installed.user row
  apply terminatesWith_of_wp_body_at (by simp [installed.closed])
    (by simpa [installed.closed] using found)
  exact wp_replaceHostImportsWithDefined installed run s _ ⟨rfl, rfl⟩ dead

end FirBlueprint.Targets.ResidentArithZeroImport
