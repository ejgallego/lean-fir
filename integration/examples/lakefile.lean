import Lake

open System Lake DSL

package «FirExamples»

require Fir from "../.."

lean_lib «Slices»

lean_lib «ModuleLink»

@[default_target]
lean_exe «moduleLink» where
  root := `ModuleLink
  supportInterpreter := true
