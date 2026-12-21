import InteractingSLE.Spec.Sec2.Assembly2Shift
import InteractingSLE.Spec.Supplement.G12Max
import IGBlueprint.Lib.N2_7Run

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N62_4
open InteractingSLE

/-- Coalescence at an arbitrary time before the lifetime follows from
restarting the integrated equation and equality of equal initial marks. -/
theorem coalesce_right_before_life {q : ℝ} {ζ : ℝ≥0∞} {nL nR : ℕ}
    {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
    {W : ℝ≥0 → ℝ} {vL : Fin nL → ℝ≥0 → ℝ} {vR : Fin nR → ℝ≥0 → ℝ} {b : ℝ≥0 → ℝ}
    (hp : IsIntegratedSLEPath q xL xR ρL ρR W vL vR b ζ)
    {i j : Fin nR} {σ u : ℝ≥0} (hσ : vR i σ = vR j σ) (hu : σ ≤ u)
    (huζ : (u : ℝ≥0∞) < ζ) : vR i u = vR j u := by
  have hσζ := (ENNReal.coe_le_coe.2 hu).trans_lt huζ
  have hshift := hp.shift hσζ
  have ht : ((u-σ : ℝ≥0) : ℝ≥0∞) < ζ-(σ:ℝ≥0∞) :=
    Sec2.Assembly2.coe_lt_sub_iff.2 (by rwa [add_tsub_cancel_of_le hu])
  have he := Supp7.G12.eq_of_forceEq_right hshift.isForcePath
    (show vR i σ-W σ=vR j σ-W σ by rw [hσ]) ht
  simpa only [Sec2.Assembly2.shiftAt,add_tsub_cancel_of_le hu,sub_left_inj] using he

/-- The same group equality holds through the closed finite lifetime by
continuity of the actual force coordinates. -/
theorem coalesce_right_closed {q : ℝ} {ζ : ℝ≥0∞} {nL nR : ℕ}
    {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
    {W : ℝ≥0 → ℝ} {vL : Fin nL → ℝ≥0 → ℝ} {vR : Fin nR → ℝ≥0 → ℝ} {b : ℝ≥0 → ℝ}
    (hp : IsIntegratedSLEPath q xL xR ρL ρR W vL vR b ζ)
    {i j : Fin nR} (hc : ∀ j, Continuous (vR j)) {σ u : ℝ≥0}
    (hσ : vR i σ = vR j σ) (hu : σ ≤ u) (huζ : (u : ℝ≥0∞) ≤ ζ) : vR i u=vR j u := by
  rcases hu.eq_or_lt with rfl|hlt
  · exact hσ
  have hclosed : IsClosed {t : ℝ≥0 | vR i t=vR j t} := isClosed_eq (hc i) (hc j)
  have hs : Ioo σ u ⊆ {t : ℝ≥0 | vR i t=vR j t} := fun t ht =>
    coalesce_right_before_life hp hσ ht.1.le ((ENNReal.coe_lt_coe.2 ht.2).trans_le huζ)
  have hu' : u ∈ closure (Ioo σ u) := by rw [closure_Ioo hlt.ne]; exact ⟨hlt.le,le_rfl⟩
  exact hclosed.closure_subset_iff.2 hs hu'

end IGBlueprint.Lib.N62_4
