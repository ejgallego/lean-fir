import VersoBlueprint.PreviewManifest
import FirBlueprint.Status.Current

/-! Write the computed status next to the Blueprint manifest, for `scripts/proof_swarm.py`. -/

namespace FirBlueprint.Status
open Informal.PreviewManifest

def emit : BlueprintExtraStep := fun prepared => do
  let mode := match prepared.mode with
    | .single => "html-single"
    | .multi => "html-multi"
  let directory := prepared.config.destination / mode / "-verso-data"
  IO.FS.createDirAll directory
  IO.FS.writeFile (directory / "fir-status.json") (current.export.pretty ++ "\n")

end FirBlueprint.Status
