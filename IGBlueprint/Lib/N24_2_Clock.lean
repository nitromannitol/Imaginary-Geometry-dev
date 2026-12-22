import IGBlueprint.S24WindowData
import IGBlueprint.Lib.N21_1PairCoincidence
import IGBlueprint.Lib.N21_1PairCode
import IGBlueprint.Lib.N21_1DiskCovariance
import IGBlueprint.Lib.N24_5J
import IGBlueprint.Lib.N23_1SmallCaps
import IGBlueprint.Lib.N23_1AccessAtCut
import IGBlueprint.Lib.N37_3Uniq
import IGBlueprint.Lib.N22_1FiberUniqueRead
import Mathlib.Analysis.Complex.Schwarz
import IGBlueprint.Lib.N21_1PairCodeAtom
import Mathlib.Probability.Kernel.CompProdEqIff

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N24_2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair

private theorem transition {W V : Angle} (hc : Continuous W) (hd : Continuous V)
    {s t : ℝ≥0} (hs : diskGenerated W s) (ht : diskGenerated V t)
    (he : radialDomain W s = radialDomain V t) :
    DifferentiableOn ℂ (radialMap V t ∘ radialInv W s) (ball (0:ℂ) 1) ∧
      MapsTo (radialMap V t ∘ radialInv W s) (ball (0:ℂ) 1)
        (closedBall ((radialMap V t ∘ radialInv W s) 0) 1) ∧
      (radialMap V t ∘ radialInv W s) 0 = 0 ∧
      HasDerivAt (radialMap V t ∘ radialInv W s)
        ((Real.exp t : ℂ) * Complex.exp (-(((s:ℝ)):ℂ))) 0 := by
  have hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (s:ℝ)) :=
    (hc.comp continuous_real_toNNReal).continuousOn
  have hV : ContinuousOn (fun r : ℝ => V r.toNNReal) (Icc 0 (t:ℝ)) :=
    (hd.comp continuous_real_toNNReal).continuousOn
  have hconf := N21_1Pair.radialMap_conformal hV
  have hf : MapsTo (radialInv W s) D (radialDomain V t) := he ▸ hs.2.2.1.mapsTo
  have h00 : (radialMap V t ∘ radialInv W s) 0 = 0 := by
    simp only [Function.comp_apply]
    rw [radialInv_zero hW, RadGen.radialMap_zero hV]
  refine ⟨?_, ?_, h00, ?_⟩
  · exact hconf.1.comp hs.2.1 hf
  · intro z hz
    rw [h00]
    exact ball_subset_closedBall (hconf.2.mapsTo (hf hz))
  · have h1 : HasDerivAt (radialMap V t) (Real.exp t : ℂ) (radialInv W s 0) := by
      rw [radialInv_zero hW]
      exact RadGen.hasDerivAt_radialMap_zero hV
    exact h1.comp 0 (radialInv_hasDerivAt_zero hW)

theorem clock {W V : Angle} (hc : Continuous W) (hd : Continuous V)
    {s t : ℝ≥0} (hs : diskGenerated W s) (ht : diskGenerated V t)
    (he : radialDomain W s = radialDomain V t) :
    s = t ∧ EqOn (radialInv W s) (radialInv V t) D := by
  have hle : ∀ {W V : Angle}, Continuous W → Continuous V → ∀ {s t : ℝ≥0},
      diskGenerated W s → diskGenerated V t → radialDomain W s = radialDomain V t → t ≤ s := by
    intro W V hc hd s t hs ht he
    obtain ⟨h1, h2, _, h4⟩ := transition hc hd hs ht he
    have h := Complex.norm_deriv_le_one_of_mapsTo_ball h1 h2 one_pos
    rw [h4.deriv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, ← Real.exp_add,
      Real.exp_le_one_iff] at h
    exact NNReal.coe_le_coe.1 (by linarith)
  have hst : s = t := le_antisymm (hle hd hc ht hs he.symm) (hle hc hd hs ht he)
  refine ⟨hst, fun z hz => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := transition hc hd hs ht he
  have hder : deriv (radialMap V t ∘ radialInv W s) 0 = 1 := by
    rw [h4.deriv, hst, Complex.ofReal_exp, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hds : dslope (radialMap V t ∘ radialInv W s) 0 0 = 1 := by
    rw [dslope_same, hder]
  have haff := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div (z₀ := (0:ℂ)) h1 h2
    (mem_ball_self one_pos) (by rw [hds]; simp)
  have hφz : radialMap V t (radialInv W s z) = z := by
    have h := haff hz
    rw [h3, hds] at h
    simpa using h
  have hmem : radialInv W s z ∈ radialDomain V t := he ▸ hs.2.2.1.mapsTo hz
  have h := ht.2.2.2.1.2 hmem
  rw [hφz] at h
  exact h.symm

end IGBlueprint.Lib.N24_2
