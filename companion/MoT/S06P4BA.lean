import MoT.Sk06Def
import MoT.S03A2F
import MoT.S03F5F
import MoT.S06P4Def

/-!
# 6.P4b, part A: one field beyond a cut (text 09-marks 104 to 149, deterministic part)

* `area_beyond`: beyond the cut the area of `H` is `e^{γ (a_0(0) + d x + P_0)}` times the area of the fresh part. Only the area limit of `H` itself is
  used, not that of the mixed field.
* `P_0` is harmonic, of period `2πi`, even, with mean zero on the circles.
* `band_mass`: the packing estimate for one field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical ComplexConjugate

namespace MoT.S06P4B

open Anc6 Sk06 S03A2 S03F5 S06P4

/-! ## The area beyond the cut -/

theorem known_cont {H : Fld quantumStrip} (hH : GoodModes H) (d : ℝ) : ContinuousOn (known d H) (points rightStrip) := by
  unfold known
  refine ContinuousOn.add (by fun_prop) ((decay_cont hH).mono ?_)
  rw [points_right]; exact fun z hz => hz.2

theorem vg_add {γ : ℝ} {U : Window} {h : Fld U} {μ : Measure ℂ} (H : Vg (points U) (areaSeq γ h) μ) {u : ℂ → ℝ} (hu : ContinuousOn u (points U)) :
    Vg (points U) (areaSeq γ (h + regular U u)) (μ.withDensity fun z => ENNReal.ofReal (Real.exp (γ * u z))) :=
  Rep.weyl (areaS_fits γ U) (area_u hu) (area_rep γ h) (area_rep γ _) H

/-- Beyond the cut the area of `H` is `e^{γ known}` times the area of the fresh part, whose limit exists too. -/
theorem area_beyond {γ : ℝ} {H : Fld quantumStrip} (hH : GoodModes H)
    (hl : QuantumZipper.IsVagueLimitOn (points quantumStrip) (areaSeq γ H) (qArea γ H)) (d : ℝ) :
    qArea γ (fresh d H) (points rightStrip)ᶜ = 0 ∧
    (qArea γ H).restrict (points rightStrip) =
      (qArea γ (fresh d H)).withDensity fun z => ENNReal.ofReal (Real.exp (γ * known d H z)) := by
  have h1 : Vg (points rightStrip) (areaSeq γ (restrictField rightStrip H)) ((qArea γ H).restrict (points rightStrip)) :=
    (Vg.restrict hl rightStrip.isOpen right_le).congr
      (Rep.window right_le (areaS_fits γ rightStrip) right_le (area_rep γ H) (area_rep γ _))
  have hc := known_cont hH d
  have hc' : ContinuousOn (fun z => -known d H z) (points rightStrip) := hc.neg
  have h2 := vg_add h1 hc'
  have e : restrictField rightStrip H + regular rightStrip (fun z => -known d H z) = fresh d H := by
    refine DFunLike.ext _ _ fun φ => ?_
    show restrictField rightStrip H φ + regular rightStrip (fun z => -known d H z) φ = restrictField rightStrip H φ - regular rightStrip (known d H) φ
    rw [Lib.N25_2.regular_apply (known_loc hH d), Lib.N25_2.regular_apply (hc'.locallyIntegrableOn rightStrip.2.measurableSet), sub_eq_add_neg,
      ← integral_neg]
    simp only [neg_mul]
  rw [e] at h2
  have h3 : Vg (points rightStrip) (areaSeq γ (fresh d H)) (qArea γ (fresh d H)) := qArea_eq h2
  have h4 := vg_add h3 hc
  rw [show fresh d H + regular rightStrip (known d H) = restrictField rightStrip H from sub_add_cancel _ _] at h4
  exact ⟨h3.1, h1.unique rightStrip.isOpen h4⟩

/-! ## The function `P_0` -/

theorem decay_harm {H : Fld quantumStrip} (hH : GoodModes H) : InnerProductSpace.HarmonicOnNhd (decay H 0) cBand := fun z hz =>
  hH.harm 0 z (show (0 : ℝ) < z.re by linarith [hz.1])

theorem decay_period (H : Fld quantumStrip) (z : ℂ) : decay H 0 (z + (2 * π : ℝ) * Complex.I) = decay H 0 z := by
  rw [decay_eq, decay_eq]
  refine tsum_congr fun m => ?_
  have h1 : (z + (2 * π : ℝ) * Complex.I).re = z.re := by simp
  have h2 : (z + (2 * π : ℝ) * Complex.I).im = z.im + 2 * π := by simp
  rw [h1, h2, mul_add, Real.cos_add_nat_mul_two_pi]

theorem decay_star (H : Fld quantumStrip) (z : ℂ) : decay H 0 (star z) = decay H 0 z := by
  rw [decay_eq, decay_eq]
  refine tsum_congr fun m => ?_
  have h1 : (star z).re = z.re := Complex.conj_re z
  have h2 : (star z).im = -z.im := Complex.conj_im z
  rw [h1, h2, mul_neg, Real.cos_neg]

theorem decay_mean {H : Fld quantumStrip} (hH : GoodModes H) : (∫ y in (0 : ℝ)..2 * π, decay H 0 ((3 / 2 : ℝ) + y * Complex.I)) = 0 := by
  obtain ⟨C, hC0, hC⟩ := cut_growth hH
  have h1 : ∀ y : ℝ, (((3 / 2 : ℝ) : ℂ) + y * Complex.I).re = 3 / 2 := fun y => by simp
  have h2 : ∀ y : ℝ, (((3 / 2 : ℝ) : ℂ) + y * Complex.I).im = y := fun y => by simp
  have h3 := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := 0) (b := 2 * π)
    (F := fun (m : ℕ) (y : ℝ) => dec H m (3 / 2) * Real.cos (((m + 1 : ℕ) : ℝ) * y))
    (f := fun y => decay H 0 ((3 / 2 : ℝ) + y * Complex.I)) (fun m _ => bdC C (3 / 2) m)
    (fun m => (by fun_prop : Continuous fun y : ℝ => dec H m (3 / 2) * Real.cos (((m + 1 : ℕ) : ℝ) * y)).aestronglyMeasurable)
    (fun m => Eventually.of_forall fun y _ => by
      have := term_le hC0 hC (δ := 3 / 2) (z := ((3 / 2 : ℝ) : ℂ) + y * Complex.I) (h1 y).ge m
      rwa [h1, h2] at this)
    (Eventually.of_forall fun y _ => bdC_sum C (by norm_num)) (by simp)
    (Eventually.of_forall fun y _ => by
      have := ((bdC_sum C (δ := 3 / 2) (by norm_num)).of_norm_bounded fun m =>
        term_le hC0 hC (z := ((3 / 2 : ℝ) : ℂ) + y * Complex.I) (h1 y).ge m).hasSum
      rw [← decay_eq] at this
      simpa only [h1, h2] using this)
  have h4 : ∀ m : ℕ, (∫ y in (0 : ℝ)..2 * π, dec H m (3 / 2) * Real.cos (((m + 1 : ℕ) : ℝ) * y)) = 0 := fun m => by
    have h5 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left (fun y => Real.cos y) h5, integral_cos, mul_zero, Real.sin_zero,
      show ((m + 1 : ℕ) : ℝ) * (2 * π) = ((2 * (m + 1) : ℕ) : ℝ) * π by push_cast; ring, Real.sin_nat_mul_pi]
    simp
  simp only [h4] at h3
  exact h3.unique hasSum_zero

/-! ## Reflection -/

/-- The integral of an even function against the reflected measure. -/
theorem lintegral_refl {ν : Measure ℂ} (hν : ν (points rightStrip)ᶜ = 0) {f : ℂ → ℝ≥0∞} (hf : ∀ z, f (star z) = f z) :
    ∫⁻ z in oBand, f z ∂(ν + ν.map star) = 2 * ∫⁻ z in packBand, f z ∂ν := by
  have he : MeasurableEmbedding (star : ℂ → ℂ) := (Homeomorph.mk (Equiv.mk star star star_star star_star) continuous_star continuous_star).measurableEmbedding
  have hs : (star : ℂ → ℂ) ⁻¹' oBand = oBand := by
    ext z
    have h1 : (star z).re = z.re := Complex.conj_re z
    simp only [oBand, mem_preimage, mem_ofPred_eq, h1]
  have h2 : ν.restrict oBand = ν.restrict packBand := by
    refine Measure.restrict_congr_set ?_
    refine (ae_iff.2 (measure_mono_null (fun z hz => ?_) hν) : ∀ᵐ z ∂ν, (z ∈ oBand) = (z ∈ packBand))
    intro h3
    rw [points_right] at h3
    exact hz (propext ⟨fun h => ⟨h3.1, h⟩, fun h => h.2⟩)
  rw [Measure.restrict_add, lintegral_add_measure, he.restrict_map, he.lintegral_map, hs, h2, two_mul]
  simp only [hf]

/-- **The packing estimate for one field**: if every ball of the cylinder has mass at least `Z s¹¹` for the reflected area of the fresh part, the band
has area at least `(b₀ Z/2) e^{-2γ|d|} e^{γ r}`. -/
theorem band_mass {γ : ℝ} (hγ : 0 < γ) {b₀ Z d r : ℝ} (hb : ∀ (u : ℂ → ℝ) (μ : Measure ℂ) (Z : ℝ), InnerProductSpace.HarmonicOnNhd u cBand →
      (∀ z ∈ cBand, u (z + (2 * π : ℝ) * Complex.I) = u z) → (∫ y in (0 : ℝ)..2 * π, u ((3 / 2 : ℝ) + y * Complex.I)) = 0 →
      (∀ z ∈ cBand, ∀ s : ℝ, 0 < s → s ≤ 1 / 8 → ENNReal.ofReal (Z * s ^ 11) ≤ μ (cylBall z s)) →
      ENNReal.ofReal (b₀ * Z) ≤ ∫⁻ z in oBand, ENNReal.ofReal (Real.exp (γ * u z)) ∂μ)
    {H : Fld quantumStrip} (hH : GoodModes H) (hl : QuantumZipper.IsVagueLimitOn (points quantumStrip) (areaSeq γ H) (qArea γ H))
    (hZ : ∀ z ∈ cBand, ∀ s : ℝ, 0 < s → s ≤ 1 / 8 → ENNReal.ofReal (Z * s ^ 11) ≤ reflArea γ (fresh d H) (cylBall z s))
    (hr : r ≤ mode 0 H 0) :
    ENNReal.ofReal (b₀ * Z / 2 * Real.exp (-(2 * γ * |d|)) * Real.exp (γ * r)) ≤ qArea γ H packBand := by
  obtain ⟨h0, h1⟩ := area_beyond hH hl d
  have h2 := hb (decay H 0) _ Z (decay_harm hH) (fun z _ => decay_period H z) (decay_mean hH) hZ
  have h3 : ENNReal.ofReal (b₀ * Z) ≤ 2 * ∫⁻ z in packBand, ENNReal.ofReal (Real.exp (γ * decay H 0 z)) ∂qArea γ (fresh d H) := by
    refine h2.trans (le_of_eq ?_)
    unfold reflArea
    exact lintegral_refl h0 fun z => by rw [decay_star]
  have hop : IsOpen packBand := by
    have : packBand = stripArea ∩ Complex.re ⁻¹' Ioo 1 2 := rfl
    rw [this]; exact open_strip.inter (isOpen_Ioo.preimage Complex.continuous_re)
  have hsub : packBand ⊆ points rightStrip := by
    rw [points_right]; exact fun z hz => ⟨hz.1, by linarith [hz.2.1]⟩
  have h4 : ENNReal.ofReal (b₀ * Z / 2) ≤ ∫⁻ z in packBand, ENNReal.ofReal (Real.exp (γ * decay H 0 z)) ∂qArea γ (fresh d H) := by
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat]
    exact ENNReal.div_le_of_le_mul' h3
  have h5 : qArea γ H packBand = ∫⁻ z in packBand, ENNReal.ofReal (Real.exp (γ * known d H z)) ∂qArea γ (fresh d H) := by
    rw [← withDensity_apply _ hop.measurableSet, ← h1, Measure.restrict_apply hop.measurableSet, inter_eq_left.2 hsub]
  have h6 : 0 ≤ Real.exp (-(2 * γ * |d|)) * Real.exp (γ * r) := by positivity
  rw [h5, mul_assoc, mul_comm, ENNReal.ofReal_mul h6]
  calc _ ≤ ENNReal.ofReal (Real.exp (-(2 * γ * |d|)) * Real.exp (γ * r)) *
          ∫⁻ z in packBand, ENNReal.ofReal (Real.exp (γ * decay H 0 z)) ∂qArea γ (fresh d H) := by gcongr
    _ ≤ ∫⁻ z in packBand, ENNReal.ofReal (Real.exp (-(2 * γ * |d|)) * Real.exp (γ * r)) *
          ENNReal.ofReal (Real.exp (γ * decay H 0 z)) ∂qArea γ (fresh d H) := lintegral_const_mul_le _ _
    _ ≤ _ := by
      refine setLIntegral_mono' hop.measurableSet fun z hz => ?_
      rw [← ENNReal.ofReal_mul h6, ← Real.exp_add, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have h7 : -(2 * |d|) ≤ d * z.re := by
        have h8 := neg_abs_le (d * z.re)
        rw [abs_mul, abs_of_pos (show 0 < z.re by linarith [hz.2.1])] at h8
        nlinarith [abs_nonneg d, hz.2.2]
      unfold known
      nlinarith

end MoT.S06P4B
