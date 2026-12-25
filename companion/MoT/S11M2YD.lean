import MoT.S11M2YC
import MoT.S03F4

/-!
# 11.Y, part D: the law of `H` is absolutely continuous with respect to its shifts by the bump
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S11M2

open Anc Sk11

variable {γ w : ℝ} {σ : Test hWin}

theorem meas_addF (g : HField) : Measurable fun h : HField => h + g :=
  Lib.N2_3R.measurable_fld_iff.2 fun φ => (S03F1.measurable_eval φ).add_const _

/-- The pinned Gaussian field exists. -/
theorem gauss_pin (h1 : ∫ z, σ z = 1) :
    S03F1.IsGauss hWin (S03F1.pinT S03F1.kerH σ) (gaussField hWin (S03F1.pinT S03F1.kerH σ)) id := by
  obtain ⟨P', hP'⟩ := S03F1.exists_free .half
  exact S03F1.isGauss_id.2 (S03F1.isGaussField_of_exists (S03F1.free_pin_smooth .half σ h1 hP'))

/-- The bump has finite energy. -/
theorem finE_bmp (s : ℝ) : S03F4.FinE (S03F4.freeDir hWin) hWin (fun z => s * bmp z) (gradient fun z => s * bmp z) := by
  have hc : ContDiff ℝ 1 fun z : ℂ => s * bmp z := contDiff_const.mul bmp.contDiff
  have hs : HasCompactSupport fun z : ℂ => s * bmp z := bmp.hasCompactSupport.mul_left
  obtain ⟨L, hL⟩ := hc.lipschitzWith_of_hasCompactSupport hs one_ne_zero
  have hg := S03F4.memLp_gradient hL hs (points hWin)
  exact S03F4.FinE.of_mem ⟨hc.contDiffOn, hg⟩ hc.continuous.continuousOn hg

/-- The pin does not see the bump. -/
theorem pin_bmp (h4 : tsupport σ ⊆ {z : ℂ | 4 < z.im}) (s : ℝ) : ∫ z, s * bmp z * σ z = 0 := by
  have : ∀ z, s * bmp z * σ z = 0 := fun z => by
    by_cases hz : z ∈ tsupport σ
    · have h1 : (4 : ℝ) < z.im := h4 hz
      have h2 := (le_abs_self _).trans (Complex.abs_im_le_norm (z - (-1 / 2)))
      have h3 : (z - (-1 / 2 : ℂ)).im = z.im := by simp
      rw [h3] at h2
      rw [bmp_zero (by linarith), mul_zero, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  simp only [this, integral_zero]

/-- A set which is null after a shift by `s` times the bump is null. -/
theorem null_of_shift (h1 : ∫ z, σ z = 1) (h4 : tsupport σ ⊆ {z : ℂ | 4 < z.im}) (s : ℝ) {B : Set HField} (hB : MeasurableSet B)
    (h : ∀ᵐ g ∂lawS γ w σ, g + bmpF s ∉ B) : lawS γ w σ B = 0 := by
  obtain ⟨X, -, -, -, -, he⟩ := S03F4.shift_pin_smooth .half σ h1 (gauss_pin h1) (finE_bmp s)
  set μ := gaussField hWin (S03F1.pinT S03F1.kerH σ) with hμ
  have e1 : (fun g : HField => id g + regular hWin fun z => s * bmp z - ∫ w, s * bmp w * σ w) = fun g => g + bmpF s := by
    funext g; rw [pin_bmp h4]; simp only [sub_zero, id]; rfl
  rw [e1, Measure.map_id] at he
  have hm := meas_addF (regular hWin (meanS γ w))
  rw [lawS, Measure.map_apply hm hB]
  refine he ?_
  rw [Measure.map_apply (meas_addF _) (hm hB)]
  have h2 := ae_of_ae_map hm.aemeasurable (show ∀ᵐ g ∂μ.map (fun G => G + regular hWin (meanS γ w)), g + bmpF s ∉ B from h)
  refine measure_mono_null (fun g hg => ?_) (ae_iff.1 h2)
  have e2 : g + regular hWin (meanS γ w) + bmpF s = g + bmpF s + regular hWin (meanS γ w) := add_right_comm _ _ _
  show ¬ (g + regular hWin (meanS γ w) + bmpF s ∉ B)
  rw [e2]; exact not_not.2 hg

theorem meas_bmp2 : Measurable fun p : HField × ℝ => p.1 + bmpF p.2 := by
  refine Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
  have e : ∀ p : HField × ℝ, (p.1 + bmpF p.2) φ = p.1 φ + p.2 * ∫ z, bmp z * φ z := fun p => by
    rw [S03S2.add_app, bmpF, S03A2.reg_apply (cont_sb _).continuousOn, ← integral_const_mul]
    simp only [mul_assoc]
  simp only [e]
  exact ((S03F1.measurable_eval φ).comp measurable_fst).add (measurable_snd.mul_const _)

theorem prob_lawS (h1 : ∫ z, σ z = 1) : IsProbabilityMeasure (lawS γ w σ) := by
  have := (gauss_pin h1).prob
  exact ⟨by rw [lawS, Measure.map_apply (meas_addF _) MeasurableSet.univ, preimage_univ]; exact measure_univ⟩

/-- **Fubini**: if at almost every field almost all shifts are good, almost every field is good. -/
theorem null_of_ae {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → HField} (hX : HasLawOn P X (lawS γ w σ))
    (h1 : ∫ z, σ z = 1) (h4 : tsupport σ ⊆ {z : ℂ | 4 < z.im}) {B : Set HField} (hB : MeasurableSet B)
    (h : ∀ᵐ ω ∂P, ∀ᵐ s : ℝ, X ω + bmpF s ∉ B) : ∀ᵐ ω ∂P, X ω ∉ B := by
  have := prob_lawS (γ := γ) (w := w) h1
  have hM : MeasurableSet {p : HField × ℝ | p.1 + bmpF p.2 ∉ B} := meas_bmp2 hB.compl
  have h2 : ∀ᵐ g ∂lawS γ w σ, ∀ᵐ s : ℝ, g + bmpF s ∉ B := by
    rw [← hX.2]
    have hS : MeasurableSet {g : HField | ∀ᵐ s : ℝ, g + bmpF s ∉ B} := by
      have h5 : Measurable fun g : HField => (volume : Measure ℝ) (Prod.mk g ⁻¹' {p : HField × ℝ | p.1 + bmpF p.2 ∉ B}ᶜ) :=
        measurable_measure_prodMk_left hM.compl
      exact h5 (measurableSet_singleton 0)
    exact (ae_map_iff hX.1 hS).2 h
  have h3 : ∀ᵐ s : ℝ, ∀ᵐ g ∂lawS γ w σ, g + bmpF s ∉ B := (Measure.ae_ae_comm hM).1 h2
  obtain ⟨s, hs⟩ := h3.exists
  have h5 : ∀ᵐ g ∂lawS γ w σ, g ∉ B := by
    rw [ae_iff]; simpa using null_of_shift h1 h4 s hB hs
  rw [← hX.2] at h5
  exact ae_of_ae_map hX.1 h5

end MoT.S11M2
