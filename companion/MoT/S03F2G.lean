import MoT.S03F1D
import MoT.S03F2A

/-!
# F2, part G: the even part in the half-plane determines the even parts of the local fields

`G` is the plane field with a symmetric pin, `H = (G + G ∘ conj)/√2` on `ℍ`, `Y` the local field of `G` in
a symmetric set. Then `(Y + Y ∘ conj)/√2` on `ℍ` is a function of `H` (`read_even`): tests are cut off near
`ℝ`, with small variance, and `Y` is an `L²` limit of pairings of `G`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open LQGMetric LQGMetric.MarkovZB
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F2

open MoT.S03F1

theorem evenTest_apply (φ : HTest) (z : ℂ) :
    evenTest (⊤ : Window) φ z = (√2)⁻¹ * (φ z + φ (star z)) := by
  change (√2)⁻¹ * (asTest ⊤ φ z + asTest ⊤ (fun z => φ (star z)) z) = _
  rw [asTest_apply le_top, exists_flip top_star le_top]

/-! ## The cut-off near the real line -/

/-- `0` for `Im z ≤ 1/(n+1)`, `1` for `Im z ≥ 2/(n+1)` -/
def cut (n : ℕ) (z : ℂ) : ℝ := Real.smoothTransition (((n : ℝ) + 1) * z.im - 1)

theorem contDiff_cut (n : ℕ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cut n) := by
  refine Real.smoothTransition.contDiff.comp ?_
  exact (contDiff_const.mul Complex.imCLM.contDiff).sub contDiff_const

theorem cut_zero {n : ℕ} {z : ℂ} (h : ((n : ℝ) + 1) * z.im ≤ 1) : cut n z = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem cut_sum (n : ℕ) (z : ℂ) : 0 ≤ cut n z + cut n (star z) ∧ cut n z + cut n (star z) ≤ 1 := by
  have h0 : ∀ w, 0 ≤ cut n w := fun w => Real.smoothTransition.nonneg _
  have h1 : ∀ w, cut n w ≤ 1 := fun w => Real.smoothTransition.le_one _
  refine ⟨add_nonneg (h0 _) (h0 _), ?_⟩
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rcases le_total z.im 0 with h | h
  · rw [cut_zero (z := z) (by nlinarith), zero_add]; exact h1 _
  · rw [cut_zero (z := star z) (by
      have : (star z).im = -z.im := by simp
      rw [this]; nlinarith), add_zero]
    exact h1 _

theorem cut_lim {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun n => cut n z + cut n (star z)) atTop (𝓝 1) := by
  have key : ∀ w : ℂ, 0 < w.im → ∀ᶠ n : ℕ in atTop, cut n w = 1 ∧ cut n (star w) = 0 := by
    intro w hw
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * w.im) atTop atTop :=
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_mul_const hw
    filter_upwards [h1.eventually_ge_atTop 2] with n hn
    refine ⟨Real.smoothTransition.one_of_one_le (by linarith), cut_zero ?_⟩
    have : (star w).im = -w.im := by simp
    rw [this]; linarith
  refine tendsto_const_nhds.congr' ?_
  rcases lt_or_gt_of_ne hz with h | h
  · filter_upwards [key (star z) (by simpa using h)] with n ⟨h1, h2⟩
    rw [star_star] at h2; rw [h1, h2, zero_add]
  · filter_upwards [key z h] with n ⟨h1, h2⟩
    rw [h1, h2, add_zero]

/-- the test of `ℍ` which approximates the even test `χ + χ ∘ conj` -/
def cutTest (n : ℕ) (χ : PlaneTest) : HTest where
  toFun z := cut n z * (χ + cj χ) z
  contDiff' := (contDiff_cut n).mul (χ + cj χ).contDiff
  hasCompactSupport' := (χ + cj χ).hasCompactSupport.mul_left
  tsupport_subset' := by
    have hc : IsClosed {z : ℂ | 1 ≤ ((n : ℝ) + 1) * z.im} :=
      isClosed_le continuous_const (continuous_const.mul Complex.continuous_im)
    have hs : (Function.support fun z => cut n z * (χ + cj χ) z) ⊆
        {z : ℂ | 1 ≤ ((n : ℝ) + 1) * z.im} := fun z hz => by
      by_contra h
      have h' : ((n : ℝ) + 1) * z.im ≤ 1 := (not_le.1 h).le
      exact hz (by simp only [cut_zero h', zero_mul])
    intro z hz
    have h1 : 1 ≤ ((n : ℝ) + 1) * z.im := closure_minimal hs hc hz
    change 0 < z.im
    by_contra h
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    nlinarith [not_lt.1 h]

theorem cutTest_apply (n : ℕ) (χ : PlaneTest) (z : ℂ) :
    cutTest n χ z = cut n z * (χ z + χ (star z)) := rfl

/-- what is cut off -/
def cutOff (n : ℕ) (χ : PlaneTest) : PlaneTest :=
  χ + cj χ - √2 • evenTest (⊤ : Window) (cutTest n χ)

theorem cutOff_apply (n : ℕ) (χ : PlaneTest) (z : ℂ) :
    cutOff n χ z = (1 - (cut n z + cut n (star z))) * (χ z + χ (star z)) := by
  change χ z + χ (star z) - √2 * evenTest (⊤ : Window) (cutTest n χ) z = _
  rw [evenTest_apply, ← mul_assoc, mul_inv_cancel₀ (by positivity), cutTest_apply, cutTest_apply,
    star_star]
  ring

theorem ae_im : ∀ᵐ z : ℂ, z.im ≠ 0 := by
  have h1 : MeasurePreserving Complex.measurableEquivRealProd volume volume :=
    Complex.volume_preserving_equiv_real_prod
  have h2 : ∀ᵐ p : ℝ × ℝ, p.2 ≠ 0 := by
    have h3 : ∀ᵐ y : ℝ, y ≠ 0 := by simp [ae_iff]
    exact Measure.quasiMeasurePreserving_snd.ae h3
  exact h1.quasiMeasurePreserving.ae h2

theorem pair_cutOff {K : ℂ → ℂ → ℝ} (hK : Ker (⊤ : Window) K) (χ : PlaneTest) :
    Tendsto (fun n => pair K (cutOff n χ) (cutOff n χ)) atTop (𝓝 0) := by
  simp only [pair_prod hK]
  set ψ : PlaneTest := χ + cj χ
  have h0 : ∫ p : ℂ × ℂ, (0 : ℝ) ∂(volume.prod volume) = 0 := by simp
  rw [← h0]
  refine tendsto_integral_of_dominated_convergence (fun p => ‖K p.1 p.2 * ψ p.1 * ψ p.2‖)
    (fun n => (hK.int _ _).aestronglyMeasurable) (hK.int ψ ψ).norm (fun n => ?_) ?_
  · refine Eventually.of_forall fun p => ?_
    have hb : ∀ z, |cutOff n χ z| ≤ |ψ z| := fun z => by
      rw [cutOff_apply, abs_mul]
      refine mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩) <;>
        linarith [(cut_sum n z).1, (cut_sum n z).2]
    simp only [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)) (hb _) (abs_nonneg _)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  · have h1 : ∀ᵐ p : ℂ × ℂ ∂(volume.prod volume), p.1.im ≠ 0 :=
      Measure.quasiMeasurePreserving_fst.ae ae_im
    filter_upwards [h1] with p hp
    have h2 : Tendsto (fun n => cutOff n χ p.1) atTop (𝓝 0) := by
      simp only [cutOff_apply]
      have := ((cut_lim hp).const_sub 1).mul_const (χ p.1 + χ (star p.1))
      simpa using this
    have hb : ∀ n z, ‖cutOff n χ z‖ ≤ |ψ z| := fun n z => by
      rw [Real.norm_eq_abs, cutOff_apply, abs_mul]
      refine mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩) <;>
        linarith [(cut_sum n z).1, (cut_sum n z).2]
    refine squeeze_zero_norm (a := fun n => |K p.1 p.2| * ‖cutOff n χ p.1‖ * |ψ p.2|) (fun n => ?_) ?_
    · rw [norm_mul, norm_mul, Real.norm_eq_abs]
      gcongr; exact hb n p.2
    · have := (h2.norm.const_mul |K p.1 p.2|).mul_const |ψ p.2|
      simpa using this

end MoT.S03F2
