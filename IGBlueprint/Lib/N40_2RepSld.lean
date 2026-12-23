import IGBlueprint.Lib.N40_2RepParts
import IGBlueprint.Lib.N22_1FinInv

/-!
# Node 40.2, repaired form: slides off a compact set

`slidePart`: a map of the plane field which almost surely does not change under each slide supported off the compact set `K` is
read from the field in the window `O` around `K`. For the indicator of an event the slides give, by Cameron and Martin
(`N22_1Fin.map_slide`), the transform of the weighted characters in real directions; both sides are entire, so it holds in the
imaginary directions (`N22_1Fin.exp_of_real`), and `N22_1Fin.plane_local` applies.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Real

namespace IGBlueprint.Lib.N40_2Rep
open IGBlueprint IGBlueprint.Lib LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib.N22_1Fin

variable {r : ℝ} {U : Opens ℂ}

/-- The distribution `s θ` is the regular distribution of the function `s θ`. -/
theorem dirFld_eq (θ : zsSub (U : Set ℂ)) (s : ℝ) : dirFld ⊤ θ s = regular ⊤ (s • θ).1 := by
  refine N25_2.fld_ext fun φ => ?_
  rw [dirFld_apply, N25_2.regular_apply ((s • θ).2.1.continuous.locallyIntegrable.locallyIntegrableOn _),
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show s * (φ z * θ.1 z) = s * θ.1 z * φ z
  ring

/-- **A function which does not change under the slides is unchanged in the sense of characters.** -/
theorem farInv_of_slides (hr : 0 < r) {b : WPField r → ℂ} (hb : Measurable b) {C : ℝ} (hC : ∀ x, ‖b x‖ ≤ C)
    (h : ∀ θ : zsSub (U : Set ℂ), ∀ᵐ x ∂wpField r, b (slide (regular ⊤ θ.1) x) = b x) :
    FarInv U (wpField r) b := by
  intro θ χ hχ
  have hW := (isWPField_wpField hr).1
  have hcm := N21_2Fin.measurable_character (V := ⊤) hr hχ
  -- the real directions
  have h1 : ∀ s : ℝ, ∫ x, x.character χ * b x * Complex.exp (s * dirCoord θ x) ∂wpField r =
      (∫ x, x.character χ * b x ∂wpField r) *
        Complex.exp (gradEnergy θ.1 / 2 * (s : ℂ) ^ 2 + Complex.I * (∫ z, χ z * θ.1 z : ℝ) * s) := fun s => by
    have hS := measurable_slide (V := ⊤) hr (dirFld ⊤ θ s)
    have h2 : ∫ x, x.character χ * b x ∂tiltW θ s =
        cis (dirFld ⊤ θ s χ) * ∫ x, x.character χ * b x ∂wpField r := by
      rw [← map_slide hr, integral_map hS.aemeasurable (f := fun x : WPField r => x.character χ * b x)
        (hcm.mul hb).aestronglyMeasurable, ← integral_const_mul]
      have h3 := h (s • θ)
      rw [← dirFld_eq] at h3
      refine integral_congr_ae (h3.mono fun x hx => ?_)
      show (slide _ x).character χ * b (slide _ x) = _
      rw [hx, character_slide hr _ x hχ, mul_assoc]
    rw [integral_tiltW hr, dirFld_apply] at h2
    have h4 : (Real.exp (-(s ^ 2 * gradEnergy θ.1 / 2)) : ℂ) * Real.exp (s ^ 2 * gradEnergy θ.1 / 2) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
    have h5 := congrArg (· * (Real.exp (s ^ 2 * gradEnergy θ.1 / 2) : ℂ)) h2
    simp only [mul_assoc] at h5
    rw [h4, mul_one] at h5
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) (h5.trans ?_)
    · show _ = x.character χ * (b x * _)
      push_cast; ring
    · rw [mul_left_comm]
      congr 1
      unfold cis
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast; ring
  have h2 := exp_of_real (μ := wpField r) (X := dirCoord θ) (f := fun x => x.character χ * b x)
    (measurable_dirCoord hr θ).aemeasurable (integrable_exp_dir hr θ) (hcm.mul hb).aestronglyMeasurable (C := C)
    (Eventually.of_forall fun x => by rw [norm_mul, norm_character, one_mul]; exact hC x) h1 Complex.I
  rw [mul_comm] at h2
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) (h2.trans ?_)
  · show x.character (χ + lapT θ) * b x = x.character χ * b x * _
    have e : x.character (lapT θ) = Complex.exp (Complex.I * dirCoord θ x) := by
      unfold ModField.character dirCoord cis; congr 1; ring
    rw [character_add, e]; ring
  · congr 1
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    linear_combination (gradEnergy θ.1 / 2 + ∫ z, χ z * θ.1 z : ℂ) * Complex.I_sq

theorem slidePart : SlidePart := by
  intro r β _ _ _ K O Φ hr hK hKi hKO hΦ hinv
  have hW := (isWPField_wpField hr).1
  refine ⟨(measurable_part hr O).aemeasurable, ?_⟩
  let U : Opens ℂ := ⟨Kᶜ, hK.isClosed.isOpen_compl⟩
  set Ψ := hΦ.mk Φ
  have hΨ : Measurable Ψ := hΦ.measurable_mk
  have hinv' : ∀ θ : zsSub (U : Set ℂ), ∀ᵐ x ∂wpField r, Ψ (slide (regular ⊤ θ.1) x) = Ψ x := fun θ => by
    have e : regular ⊤ θ.1 = dirFld ⊤ θ 1 := by rw [dirFld_eq, one_smul]
    have h1 : ∀ᵐ x ∂wpField r, Φ (slide (regular ⊤ θ.1) x) = Ψ (slide (regular ⊤ θ.1) x) := by
      have hS := measurable_slide (V := ⊤) hr (dirFld ⊤ θ 1)
      have h2 : ∀ᵐ x ∂(wpField r).map (slide (dirFld ⊤ θ 1)), Φ x = Ψ x := by
        rw [map_slide hr]
        exact (withDensity_absolutelyContinuous _ _).ae_le hΦ.ae_eq_mk
      rw [e]
      exact ae_of_ae_map hS.aemeasurable h2
    filter_upwards [h1, hinv θ, hΦ.ae_eq_mk] with x h1 h2 h3
    rw [← h1, h2, h3]
  obtain ⟨g, hg, h⟩ := known_factor (P := wpField r) (F := fun x : WPField r => x.part O) (M := Ψ) fun B hB => by
    let S := Ψ ⁻¹' B
    let b : WPField r → ℂ := S.indicator fun _ => 1
    have hb : Measurable b := measurable_const.indicator (hΨ hB)
    have hbC : ∀ x, ‖b x‖ ≤ 1 := fun x => by
      by_cases h' : x ∈ S
      · rw [show b x = 1 from indicator_of_mem h' _, norm_one]
      · rw [show b x = 0 from indicator_of_notMem h' _, norm_zero]; exact zero_le_one
    obtain ⟨b', hb', hbb'⟩ := plane_local hr hK hKi hKO (MemLp.of_bound hb.aestronglyMeasurable 1
      (Eventually.of_forall hbC)) (farInv_of_slides (U := U) hr hb hbC fun θ => (hinv' θ).mono fun x hx => by
        have h1 : slide (regular ⊤ θ.1) x ∈ S ↔ x ∈ S := by
          show Ψ _ ∈ B ↔ Ψ x ∈ B
          rw [hx]
        by_cases h' : x ∈ S
        · rw [show b x = 1 from indicator_of_mem h' _]
          exact indicator_of_mem (h1.2 h') _
        · rw [show b x = 0 from indicator_of_notMem h' _]
          exact indicator_of_notMem (fun h => h' (h1.1 h)) _)
    obtain ⟨A, hA, hAe⟩ := hb'.measurable (measurableSet_singleton (1 : ℂ))
    refine ⟨A, hA, hbb'.mono fun x hx => ?_⟩
    have h1 : x.part O ∈ A ↔ b' x = 1 := by
      have : x ∈ (fun x : WPField r => x.part O) ⁻¹' A ↔ x ∈ b' ⁻¹' {1} := by rw [hAe]
      exact this
    rw [h1, ← hx]
    refine ⟨fun h' => indicator_of_mem h' _, fun h' => ?_⟩
    by_contra hn
    rw [show b x = 0 from indicator_of_notMem hn _] at h'
    exact zero_ne_one h'
  refine ⟨g, hg, ?_⟩
  filter_upwards [h, hΦ.ae_eq_mk] with x h1 h2
  rw [h2, ← h1]

end IGBlueprint.Lib.N40_2Rep
