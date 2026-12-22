import IGBlueprint.Lib.N27_2Lift
import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N27_3_RealWindow
import IGBlueprint.Lib.N27_1WallGap

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem StrictSide {K : Set ℂ} {g : ℂ → ℂ} {f : Flattening} {e : Side}
    {a : Passage} {T : ℝ} (hv : Convex ℝ K) (hI : Complex.I ∈ K)
    (hc : ContinuousOn g K) (hs : e.sign * (f.F (g Complex.I)).im < 0)
    (hw : ∀ z ∈ K, g z ∈ a.earlier T ↔ (f.F (g z)).im = 0)
    (hd : ∀ z ∈ K, 0 < z.im → g z ∉ a.earlier T) :
    ∀ z ∈ K, 0 < z.im → 0 < e.sign * (-f.F (g z)).im := by
  intro z hz hzim
  by_contra hcon
  have hcon' : 0 ≤ e.sign * (f.F (g z)).im := by
    rw [Complex.neg_im, mul_neg] at hcon
    linarith
  have hD : Convex ℝ (K ∩ {z : ℂ | 0 < z.im}) := hv.inter (convex_halfSpace_im_gt 0)
  have hcont : ContinuousOn (fun z => e.sign * (f.F (g z)).im) (K ∩ {z : ℂ | 0 < z.im}) :=
    continuousOn_const.mul (Complex.continuous_im.comp_continuousOn
      (f.F.continuous.comp_continuousOn (hc.mono inter_subset_left)))
  have hI' : Complex.I ∈ K ∩ {z : ℂ | 0 < z.im} := ⟨hI, by simp⟩
  have hz' : z ∈ K ∩ {z : ℂ | 0 < z.im} := ⟨hz, hzim⟩
  have h0 : (0 : ℝ) ∈ Icc (e.sign * (f.F (g Complex.I)).im) (e.sign * (f.F (g z)).im) :=
    ⟨hs.le, hcon'⟩
  obtain ⟨y, hy, h⟩ := hD.isPreconnected.intermediate_value hI' hz' hcont h0
  have he : e.sign ≠ 0 := by cases e <;> norm_num [Side.sign]
  have him : (f.F (g y)).im = 0 := (mul_eq_zero.1 h).resolve_left he
  exact hd y hy.1 hy.2 ((hw y hy.1).2 him)

end IGBlueprint.Lib.N27_1
