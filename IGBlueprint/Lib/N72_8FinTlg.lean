import IGBlueprint.Lib.N72_8FinTlgInn
import IGBlueprint.Lib.N72_8FinTlgCon
import IGBlueprint.Lib.N72_8FinTlgStr

/-!
# Node 72.8: `Tsn.LocalGo` is proved

One full set of samples in which two paths whose fields agree in a chart start together at a common root and go on together at each time: over the half-plane by the restarts at
almost every time (`Tlg.inner_go`), at a contact with the line by the restarts at the landings (`Tlg.contact_go`), at the root by rigidity (`Tlg.start_go`).
-/

set_option autoImplicit false
noncomputable section

open Set
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N72_8Fin.Tsn

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_8Fin.Tlg

/-- **Two samples go on together.** -/
theorem localGo : LocalGo := by
  intro k hk
  obtain ⟨C, U, hCU, hU, hC, hR, hrd⟩ := exists_both hk
  obtain ⟨E, hE, hS⟩ := exists_smp hk hC
  refine ⟨E, hE, fun w v X Y g h hp hq Φ α W J M => ?_⟩
  have hX := hS _ _ _ hp
  have hY := hS _ _ _ hq
  refine ⟨fun h0 h00 ho => start_go hR hX hY M h0 h00 ho, fun o ho o₁ ho₁ σ hF => ?_⟩
  have rX := hX.base.reg
  have rY := hY.base.reg
  obtain ⟨τ, A, hr⟩ := N62_8Fin.stage_clock rX hX.base.life 0
  obtain ⟨τ', A', hr'⟩ := N62_8Fin.stage_clock rY hY.base.life 0
  obtain ⟨μ, a, R, hμ⟩ := exists_runs rX rY M.cont M.inj A A' hr hr' ho ho₁ hF
  refine glue rX rY M.cont M.inj A A' hr hr' ho ho₁ hF ?_
  rw [← hμ]
  rcases (R.run _ ⟨R.lt.le, le_rfl⟩).1 with h1 | ⟨x, hx, h1⟩
  · exact inner_go hR hrd hX hY R M.opn subset_union_left M.up M.diff (M.inj.mono subset_union_left) M.maps M.lift M.fld h1
  · exact contact_go hU hCU M hX hY R h1.symm hx

end IGBlueprint.Lib.N72_8Fin.Tsn
