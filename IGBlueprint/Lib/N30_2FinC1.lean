import IGBlueprint.Lib.N30_2FinC1Far
import IGBlueprint.Lib.N30_2FinC1Reg

/-!
# Node 30.2, step C1: the conditional mean in the plane

`plane_mean`: almost surely the conditional mean has a finite local Sobolev norm (`Pl.reg`), a logarithmic bound in
every bank chart (`Pl.log`) and grows sublogarithmically along the circles of radius `2^(2^k)` (`Pl.far`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory

namespace IGBlueprint.Lib.N30_2FinC1
open IGBlueprint

/-- **The mean in the plane.** -/
theorem plane_mean : N30_2Fin.PlaneMean := by
  intro Ω G mΩ P _ r h M A K hr hG hh hA hs hK ζ
  have H : Pl G P r h M A := ⟨hr, hG, hh, hA, hs⟩
  filter_upwards [hK, ae_all_iff.2 fun k => H.reg (ε := 1/8) (by norm_num) (ζ k), H.log hK, H.far hK] with x h1 h2 h3 h4
  exact ⟨h1.2, h2, h3, h4⟩

end IGBlueprint.Lib.N30_2FinC1
