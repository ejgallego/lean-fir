import Lean.Data.Json

namespace FirExamples.JsonRoundtrip

/-- Parse a JSON string via `Lean.Json.parse` (Parsec + `Std.TreeMap`) and
re-serialize via `Lean.Json.compress`. Returns `"ok:" ++ compressed` or
`"err:" ++ message`. -/
def roundtripJson (input : String) : String :=
  match Lean.Json.parse input with
  | .ok j => "ok:" ++ Lean.Json.compress j
  | .error e => "err:" ++ e

end FirExamples.JsonRoundtrip
