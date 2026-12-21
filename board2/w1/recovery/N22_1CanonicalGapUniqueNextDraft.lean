import IGBlueprint.Lib.N20_0GapAllCuts
import IGBlueprint.Lib.N22_1SigmaGoodGap

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 OneRad OneLaw RadTransfer RMk QuantumZipper.RS

/-- Any actual good gap driven by the same zero-started Brownian
sample agrees at all times with the canonical good solution. -/
theorem canonical_gap_unique {q ρ μ x : ℝ} (hρ : -2<ρ) {w : CPath} {X : Angle}
    (hX : GoodGap q ρ μ x (fun t=>canonBM0 t w) X)
    (hY : GoodGap q ρ μ x (fun t=>canonBM0 t w) (gapPath q ρ μ x canonBM0 w)) :
    X=gapPath q ρ μ x canonBM0 w := by
  have h0 : canonBM0 0 w=0 := canonBM0_zero _
  have hx0 : X 0=x := by simpa [h0,cotInt_zero] using hX.2.2.2 0
  have hy0 : gapPath q ρ μ x canonBM0 w 0=x := by simpa [h0,cotInt_zero] using hY.2.2.2 0
  have hx := OneRad.gapEq_of_goodGap hX h0
  have hy := OneRad.gapEq_of_goodGap hY h0
  funext t
  have hc := GapContraction.gapContraction q ρ μ hρ.le _ _ _ hx hy 0 t bot_le
  rw [hx0,hy0,sub_self,abs_zero,mul_zero] at hc
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm hc (abs_nonneg _)))

end IGBlueprint.Lib.N22_1
