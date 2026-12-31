module

public import Fir.LeanIR.Runtime.HeapLaws
public import Fir.LeanIR.Runtime.Laws

/-!
# Runtime of the earlier machine

It belongs to `Fir.LeanIR.Interpreter`. The semantics of the compiler theorems is
`Fir.LeanIR.Spec`, which has its own state in `Fir.LeanIR.Spec.Model`.

This public import includes the executable operations and their laws.
Use `Runtime.Model` for observations and `Runtime.External` for external
contracts. Clients executing the interpreter only need `Runtime.Execution`.
-/

@[expose] public section
