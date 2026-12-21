import Fir.LeanIR.Runtime.HeapLaws
import Fir.LeanIR.Runtime.Laws

/-!
# Reference runtime for final LCNF

This public import includes the executable operations and their laws.
Use `Runtime.Model` for observations and `Runtime.External` for external
contracts. Clients executing the interpreter only need `Runtime.Execution`.
-/
