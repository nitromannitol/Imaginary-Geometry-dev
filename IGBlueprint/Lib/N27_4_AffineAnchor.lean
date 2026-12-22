import IGBlueprint.Lib.N27_4LandingAngle
import IGBlueprint.Lib.N4_2Reflect
import IGBlueprint.Lib.N6_4FieldMob
import IGBlueprint.Lib.N27_4_VerticalSlope
import IGBlueprint.Lib.N4_6RestartActual
import InteractingSLE.Foundations.Loewner.HullKernel

/-!
# Node 27.4: the anchor on a vertical ray for a chart normalized at infinity

A chart onto the complement of a hull whose mapping-out function is affine in the chart coordinate
satisfies the bound of `vertical_slope` at arbitrarily high points above each real tip.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem vertical_anchor {K B : Set ℂ} {f : ℂ → ℂ} {L : ℂ → ℂ → ℝ}
    {x a b : ℝ} (ha : 0 < a) (hB : InteractingSLE.IsHPHull B)
    (hH : H ⊆ K) (hx : (x : ℂ) ∈ K)
    (hf : ContinuousOn f K) (hd : DifferentiableOn ℂ f H) (hp : PairLift K f L)
    (hc : ContinuousOn (Function.uncurry L) {p | p.1 ∈ K ∧ p.2 ∈ K ∧ (p.1 = p.2 → p.1 ∈ H)})
    (harg : ∀ z ∈ H, ∀ w ∈ H, ArgOf (L z w) (N4_2.dd f z w))
    (hm : MapsTo f H (H \ B))
    (hmo : ∀ z ∈ H, ConformalImage.mapOut B (f z) = (a : ℂ) * z + (b : ℂ))
    (hα : ∀ z ∈ H, L z z = -(InteractingSLE.Restart.canonDerivLog B (f z)).im)
    (R : ℝ) :
    ∃ Y : ℝ, 0 < Y ∧ R < ‖f ((x : ℂ) + (Y : ℂ) * Complex.I)‖ ∧
      |L x ((x : ℂ) + (Y : ℂ) * Complex.I)| ≤ Real.pi / 2 := by
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  obtain ⟨M, hM⟩ := (ConformalImage.isMapOut_mapOut hB).exists_norm_sub_le hB
  let m : ℝ := max M 0
  have hfz : ∀ z ∈ H, ‖f z - ((a : ℂ) * z + (b : ℂ))‖ ≤ m := fun z hz => by
    have h := hM (f z) (hm hz)
    rw [hmo z hz, norm_sub_rev] at h
    exact h.trans (le_max_left _ _)
  let d : ℂ := (a : ℂ) * (x : ℂ) + (b : ℂ) - f x
  have hsh : ∀ z ∈ H, (x : ℂ) + z ∈ H := fun z hz => by
    show 0 < ((x : ℂ) + z).im
    rw [Complex.add_im, Complex.ofReal_im, zero_add]
    exact hz
  have hb : ∀ z ∈ H, ‖(f ((x : ℂ) + z) - f x) / (a : ℂ) - z‖ ≤ (m + ‖d‖) / a := fun z hz => by
    have e : (f ((x : ℂ) + z) - f x) / (a : ℂ) - z =
        ((f ((x : ℂ) + z) - ((a : ℂ) * ((x : ℂ) + z) + (b : ℂ))) + d) / (a : ℂ) := by
      simp only [d]
      field_simp
      ring
    rw [e, norm_div, Complex.norm_real, Real.norm_of_nonneg ha.le]
    refine div_le_div_of_nonneg_right ?_ ha.le
    have h1 := norm_add_le (f ((x : ℂ) + z) - ((a : ℂ) * ((x : ℂ) + z) + (b : ℂ))) d
    have h2 := hfz _ (hsh z hz)
    linarith
  obtain ⟨-, T, hT⟩ := InteractingSLE.Restart.isCanonicalDerivLog_canonDerivLog hB
  let Y : ℝ := max 0 (max (8 * ((m + ‖d‖) / a) + 1) ((max R T + m + 1) / a)) + 1
  have hY0 : 0 < Y := by
    have := le_max_left (0 : ℝ) (max (8 * ((m + ‖d‖) / a) + 1) ((max R T + m + 1) / a))
    show 0 < max 0 (max (8 * ((m + ‖d‖) / a) + 1) ((max R T + m + 1) / a)) + 1
    linarith
  have hYm : max (8 * ((m + ‖d‖) / a) + 1) ((max R T + m + 1) / a) ≤ Y := by
    have := le_max_right (0 : ℝ) (max (8 * ((m + ‖d‖) / a) + 1) ((max R T + m + 1) / a))
    show _ ≤ max 0 (max (8 * ((m + ‖d‖) / a) + 1) ((max R T + m + 1) / a)) + 1
    linarith
  have hYC : 8 * ((m + ‖d‖) / a) + 1 ≤ Y := (le_max_left _ _).trans hYm
  have hYa : max R T + m + 1 ≤ Y * a := (div_le_iff₀ ha).1 ((le_max_right _ _).trans hYm)
  let Z : ℂ := (x : ℂ) + (Y : ℂ) * Complex.I
  have hZ : Z ∈ H := hsh _ (by
    show 0 < ((Y : ℂ) * Complex.I).im
    rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]
    exact hY0)
  have hZi : ((a : ℂ) * Z + (b : ℂ)).im = a * Y := by
    show ((a : ℂ) * ((x : ℂ) + (Y : ℂ) * Complex.I) + (b : ℂ)).im = a * Y
    rw [Complex.add_im, Complex.ofReal_im, add_zero, Complex.im_ofReal_mul, Complex.add_im,
      Complex.ofReal_im, zero_add, Complex.im_ofReal_mul, Complex.I_im, mul_one]
  have hfi : max R T < (f Z).im := by
    have h1 := (Complex.abs_im_le_norm _).trans (hfz Z hZ)
    rw [Complex.sub_im, hZi, abs_le] at h1
    have h2 : a * Y = Y * a := mul_comm _ _
    linarith [h1.1]
  have hRf : R < ‖f Z‖ :=
    ((le_max_left _ _).trans_lt hfi).trans_le ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  have hdiag : |L Z Z| ≤ Real.pi := by
    rw [hα Z hZ, hT (f Z) ((le_max_right _ _).trans_lt hfi), Complex.log_im, abs_neg]
    exact Complex.abs_arg_le_pi _
  exact ⟨Y, hY0, hRf, vertical_slope ha hY0 hYC hH hx hf hd hp hc harg hb hdiag⟩

end IGBlueprint.Lib.N27_4
