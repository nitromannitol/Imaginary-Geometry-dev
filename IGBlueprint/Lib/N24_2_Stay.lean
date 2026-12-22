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

import IGBlueprint.Lib.N24_2_Run

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N24_2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair

theorem stay {q μ : ℝ} {o : Opening} (ho : o.valid) (hR : o.R = 1/16)
    (hz : ‖o.z‖ ≤ 2) (hd : 1 ≤ ‖o.poleImage - cis o.a.w‖)
    {r : Radial} (hr : clean q μ o.a r) {t : ℝ≥0} (ht : slow r.W 0 t) :
    t < o.time r := by
  obtain ⟨hval, hlife, hW0, B, hsol⟩ := hr
  have hc : Continuous r.W := hsol.1.1
  have hRpos : 0 < o.R := by rw [hR]; norm_num
  have him : 0 < o.z.im := by linarith [ho.2.2.1]
  have hzne : o.z ≠ 0 := fun h => by
    rw [h] at him
    simp at him
  by_contra h
  have hTt : o.time r ≤ t := not_lt.1 h
  have hex := (N24_1.opening_exit_norm hRpos ho.2.2.1 hval hlife hc hW0).1
  set T := o.time r with hT
  have hg : diskGenerated r.W T := hval.2 T (by rw [hlife]; exact ENNReal.coe_lt_top)
  have hTsmall : (T:ℝ) < (1/128 : ℝ)^2/64 := lt_of_le_of_lt (NNReal.coe_le_coe.2 hTt) ht.1
  have hcap := N23_1.radialTip_small_cap hg (δ := 1/128) (by norm_num) hTsmall (fun u hu => by
    have h := ht.2 u.toNNReal ((Real.toNNReal_le_iff_le_coe.2 hu.2).trans hTt)
    rwa [zero_add] at h)
  rw [dist_eq_norm, hW0] at hcap
  have hv : ‖r.tip T - cis o.a.w‖ < 1/128 := hcap
  set v := r.tip T with hvdef
  have hden : 127/128 ≤ ‖v - o.poleImage‖ := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub o.poleImage v (cis o.a.w)
    rw [norm_sub_rev o.poleImage v] at h1
    linarith
  have hnum : v * star o.z - o.poleImage * o.z = (v - cis o.a.w) * star o.z := by
    unfold Opening.poleImage
    rw [div_mul_cancel₀ _ hzne]
    ring
  unfold Opening.inv at hex
  rw [hnum, norm_div, norm_mul, norm_star, div_eq_iff (by positivity), hR] at hex
  have h2 : ‖v - cis o.a.w‖ * ‖o.z‖ ≤ (1/128) * 2 :=
    mul_le_mul hv.le hz (norm_nonneg _) (by norm_num)
  linarith

end IGBlueprint.Lib.N24_2
