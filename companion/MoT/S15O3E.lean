import IGBlueprint.Lib.N48_4FinInv
import IGBlueprint.Lib.N34_2_WholeRegular
import MoT.S15O3A
import MoT.SRO3A
import MoT.S03F1

/-!
# 15.O3, part E: radial functions are in `L²_loc`, also at `0`; the free field on `ℂ` and its even part on `ℍ`

* `l2_path`: `X(log|z|)` is square integrable on bounded sets if `X` is a path of cubic growth.
* `free_plane`, `free_half`: the pinned free fields on `ℂ` and on `ℍ` are almost surely in `H^{-1/8}_loc`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15O3

open MoT.S06O2 MoT.S03F1

variable {U : Window}

theorem l2_path {X : ℝ → ℝ} (h : GoodPath X) : L2On U fun z => X (Real.log ‖z‖) := by
  obtain ⟨hX, C, hC, hb⟩ := h
  have hm : Measurable fun z : ℂ => X (Real.log ‖z‖) := hX.measurable.comp (Real.measurable_log.comp measurable_norm)
  have hg : LocallyIntegrable fun z : ℂ => (C * 216) ^ 2 * (‖z‖ + ‖z‖⁻¹) :=
    ((continuous_norm (E := ℂ)).locallyIntegrable (μ := volume) |>.add SRO3.locInt_inv).smul ((C * 216) ^ 2)
  intro K _ hKc
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  refine (hg.integrableOn_isCompact hKc).mono' (hm.pow_const 2).aestronglyMeasurable (ae_restrict_of_ae ?_)
  have h0 : ∀ᵐ z : ℂ, z ≠ 0 := by simp [ae_iff]
  filter_upwards [h0] with z hz
  have hr := norm_pos_iff.2 hz
  set x := Real.log ‖z‖
  have ha := abs_nonneg x
  have h1 : (1 + |x|) ^ 3 ≤ 216 * Real.exp (|x| / 2) := by
    have h2 := SRO3.cube_le_exp (x := |x| / 2) (by positivity)
    have h3 : (1 + |x|) ^ 3 ≤ (2 * (1 + |x| / 2)) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    rw [mul_pow] at h3; linarith
  have h2 : |X x| ≤ C * 216 * Real.exp (|x| / 2) := (hb x).trans (by rw [mul_assoc]; gcongr)
  have h3 : Real.exp (|x| / 2) ^ 2 = Real.exp |x| := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  calc |X x| ^ 2 ≤ (C * 216 * Real.exp (|x| / 2)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    _ = (C * 216) ^ 2 * Real.exp |x| := by rw [mul_pow, h3]
    _ ≤ _ := by gcongr; exact SRO3.exp_abs_log_le hr

theorem good_sub_log {X : ℝ → ℝ} (h : GoodPath X) (q : ℝ) : GoodPath fun x => X x - q * x := by
  obtain ⟨hX, C, hC, hb⟩ := h
  refine ⟨by fun_prop, C + |q|, by positivity, fun x => (abs_sub _ _).trans ?_⟩
  have ha := abs_nonneg x
  have h1 : |x| ≤ (1 + |x|) ^ 3 := by nlinarith [pow_nonneg ha 3, pow_nonneg ha 2]
  rw [abs_mul, add_mul]
  exact add_le_add (hb x) (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))

/-- Adding a radial part of cubic growth keeps the class, `0` included. -/
theorem radField_neg (γ : ℝ) {X : ℝ → ℝ} (h : GoodPath X) {Y : Fld U} (hY : NegSobolev (1 / 8) Y) : NegSobolev (1 / 8) (radField γ X Y) :=
  Lib.N9_5Fin.neg_add hY (neg_l2 (l2_path (good_sub_log h (Q γ))) (by norm_num))

/-! ## Reflection -/

theorem sob_star (φ : ℂ → ℝ) (s : ℝ) : sobolevSq s (fun z => φ (star z)) = sobolevSq s φ := by
  have emb : MeasurableEmbedding (star : ℂ → ℂ) := Complex.conjLIE.toHomeomorph.measurableEmbedding
  have h1 : ∀ ξ : ℂ, (∫ z : ℂ, (φ (star z) : ℂ) * cis (-(ξ.re*z.re + ξ.im*z.im))) =
      ∫ z : ℂ, (φ z : ℂ) * cis (-((star ξ).re*z.re + (star ξ).im*z.im)) := fun ξ => by
    rw [← measurePreserving_star.integral_comp emb (fun z : ℂ => (φ z : ℂ) * cis (-((star ξ).re*z.re + (star ξ).im*z.im)))]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp
  unfold sobolevSq
  simp only [h1]
  rw [← measurePreserving_star.integral_comp emb (fun ξ : ℂ => (1 + ‖ξ‖^2)^s * ‖∫ z : ℂ, (φ z : ℂ) * cis (-(ξ.re*z.re + ξ.im*z.im))‖^2)]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [norm_star]

theorem star_top : MapsTo star (points (⊤ : Window)) (points (⊤ : Window)) := fun _ _ => trivial

theorem conj_neg {s : ℝ} {h : PlaneField} (hh : NegSobolev s h) : NegSobolev s (conjFld U h) := by
  intro K hK hKc
  obtain ⟨C, hC, h1⟩ := hh (star '' K) (fun _ _ => trivial) (hKc.image continuous_star)
  refine ⟨C, hC, fun φ hφ => ?_⟩
  have e : (⇑(asTest ⊤ fun z => φ (star z)) : ℂ → ℝ) = fun z => φ (star z) := funext (exists_flip star_top le_top φ)
  have h2 := h1 (asTest ⊤ fun z => φ (star z)) (by
    rw [e]
    refine closure_minimal (fun z hz => ⟨star z, hφ (subset_tsupport _ hz), star_star z⟩) (hKc.image continuous_star).isClosed)
  rw [e, sob_star] at h2
  rw [conjFld_eval star_top le_top]
  exact h2

theorem smul_neg {s : ℝ} {h : Fld U} (hh : NegSobolev s h) (c : ℝ) : NegSobolev s (c • h) := by
  intro K hK hKc
  obtain ⟨C, hC, h1⟩ := hh K hK hKc
  refine ⟨(c ^ 2 + 1) * C, by positivity, fun φ hφ => ?_⟩
  have h0 : 0 ≤ sobolevSq s φ := integral_nonneg fun ξ => by positivity
  show (c * h φ) ^ 2 ≤ _
  rw [mul_pow]
  nlinarith [h1 φ hφ, mul_le_mul_of_nonneg_left (h1 φ hφ) (sq_nonneg c), mul_nonneg hC.le h0]

/-- The even part of a plane field of the class. -/
theorem even_neg {s : ℝ} {h : PlaneField} (hh : NegSobolev s h) : NegSobolev s (evenFld U h) :=
  smul_neg (Lib.N9_5Fin.neg_add (Lib.N31_7Fin.sob_restrict le_top hh) (conj_neg hh)) _

/-! ## The free fields -/

/-- The pinned free field on `ℂ`. -/
theorem free_plane : ∀ᵐ h ∂gaussField ⊤ (pinKer kerC circ), NegSobolev (1 / 8) h := by
  have hG := isGaussField_pin .plane circ_isPin
  have : IsProbabilityMeasure (gaussField ⊤ (pinKer kerC circ)) := hG.1
  have h1 : IsGauss ⊤ (pinKer kerC circ) (gaussField ⊤ (pinKer kerC circ)) id :=
    (isGauss_iff_law aemeasurable_id).2 (by rw [Measure.map_id]; exact hG)
  have h2 := (gauss_circ_iff measurable_id).1 h1
  obtain ⟨ζ, hζ⟩ := Lib.N4_7Reg.exists_cutoffs (⊤ : Window)
  have h3 := ae_all_iff.2 fun n => Lib.N34_2.ae_negSobolevSq_wholePlane_lt_top h2 (ε := 1 / 8) (by norm_num) (ζ n)
  filter_upwards [h3] with h hh
  exact Lib.N4_7Reg.negSob_of_cutoffs (by norm_num) hζ hh

/-- The pinned free field on `ℍ`. -/
theorem free_half : ∀ᵐ h ∂gaussField hWin (pinKer kerH semi), NegSobolev (1 / 8) h := by
  have hG := isGaussField_pin .plane circ_isPin
  set P := gaussField ⊤ (pinKer kerC circ)
  have : IsProbabilityMeasure P := hG.1
  have h1 : IsGauss ⊤ (pinKer kerC circ) P id := (isGauss_iff_law aemeasurable_id).2 (by rw [Measure.map_id]; exact hG)
  have h2 : IsFree ⊤ kerC P (id : PlaneField → PlaneField) := (free_plane_iff measurable_id).2 ((gauss_circ_iff measurable_id).1 h1).1
  obtain ⟨-, X, -, hX⟩ := free_pin .half semi_isPin (free_even h2)
  have h3 := (isGauss_iff_law hX.meas).1 hX
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have h4 := ae_map_law hX.meas (p := NegSobolev (1 / 8)) (free_plane.mono fun h hh =>
    Lib.N48_4Fin.sob_shift (by norm_num) (even_neg hh) _)
  rwa [hX.map_eq] at h4

end MoT.S15O3
