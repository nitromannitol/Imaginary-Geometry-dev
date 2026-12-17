import IGBlueprint.Lib.N20_0ExteriorPullback
import IGBlueprint.Lib.ArcFlow

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N20_0

/-- The radial geometry depends only on the circle-valued driver. -/
theorem radial_geometry_of_cis {W V : Angle} (h : ∀ t, cis (W t) = cis (V t)) :
    radialDomain W = radialDomain V ∧ radialMap W = radialMap V ∧
      radialInv W = radialInv V ∧ radialTip W = radialTip V := by
  have hn (t : ℝ≥0) : cis (-W t) = cis (-V t) := by
    have he (x : ℝ) : cis (-x) = (cis x)⁻¹ := by
      simp [cis, Complex.exp_neg]
    rw [he, he, h]
  have hs : DiskSol W = DiskSol V := by
    funext t z y
    simp only [DiskSol, hn]
  have hd : radialDomain W = radialDomain V := by
    funext t
    unfold radialDomain
    rw [hs]
  have hm : radialMap W = radialMap V := by
    funext t z
    unfold radialMap
    rw [hs]
  have hi : radialInv W = radialInv V := by
    funext t z
    unfold radialInv
    rw [hd, hm]
  have ht : radialTip W = radialTip V := by
    funext t
    simp only [radialTip, hi, h]
  exact ⟨hd, hm, hi, ht⟩

theorem diskGenerated_of_cis {W V : Angle} (h : ∀ t, cis (W t) = cis (V t)) (t : ℝ≥0) :
    diskGenerated W t ↔ diskGenerated V t := by
  obtain ⟨hd, hm, hi, ht⟩ := radial_geometry_of_cis h
  simp only [diskGenerated, hd, hm, hi, ht]

private theorem cis_fracTurn (w : ℝ) : cis (fracTurn w) = cis w := by
  have h := Complex.norm_mul_exp_arg_mul_I (cis w)
  rw [norm_cis, Complex.ofReal_one, one_mul] at h
  exact h

/-- The normalized reciprocal driver and the negative real lift trace the same
circle evolution at every cut. -/
theorem inward_cis_exteriorDriver (a : PlaneRay) (s : ℝ) (u : ℝ≥0) :
    cis ((a.inward s).W u) = cis (exteriorDriver a.U s u) := by
  have h₀ : (a.inward s).W u = -fracTurn (a.U s) - (a.U (s + u) - a.U s) := rfl
  have he : ∀ x : ℝ, cis (-x) = (cis x)⁻¹ := fun x => by simp [cis, Complex.exp_neg]
  rw [h₀, sub_eq_add_neg, ← cis_mul_cis, he, cis_fracTurn, ← he, cis_mul_cis]
  rw [show -a.U s + -(a.U (s + u) - a.U s) = -a.U (s + u) by ring]
  rfl

end IGBlueprint.Lib.N20_0
