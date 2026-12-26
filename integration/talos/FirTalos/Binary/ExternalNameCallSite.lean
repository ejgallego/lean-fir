import FirTalos.Binary.ExternalNameGrowth
import FirTalos.Binary.LinkerKeep

/-! # Names through the common call-site rewriter -/

set_option autoImplicit false
namespace FirTalos.Binary.ExternalNames

open Fir.Wasm Fir.Wasm.Emit
open FirTalos.Linker (bind_ok refineLocals_keeps reserveLocals_keeps)
open private rewriteFunction from Fir.Wasm.Emit.ResidentCallSite

theorem callSiteRewrite_grows {r : Array ResidentCallSite.Rewrite}
    {m : Fir.Wasm.Module} {fs : Array Function}
    (ok : ResidentCallSite.rewriteModuleFunctions r m = .ok fs) :
    Growth m.functions fs := by
  unfold ResidentCallSite.rewriteModuleFunctions at ok
  obtain ⟨_, _, mapped⟩ := bind_ok ok
  refine (Growth.refl _).mapM _ ?_ mapped
  intro f _ g step
  unfold rewriteFunction at step
  obtain ⟨_, reserve, result⟩ := bind_ok step
  cases result
  exact (reserveLocals_keeps reserve).name.trans (refineLocals_keeps r f).name

end FirTalos.Binary.ExternalNames
