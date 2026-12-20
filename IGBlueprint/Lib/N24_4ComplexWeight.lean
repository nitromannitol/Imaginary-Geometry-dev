import IGBlueprint.Lib.N24_4Determine

/-! Conjugation of tests separates the real and imaginary weights. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped ComplexConjugate
namespace IGBlueprint.Lib.N24_4

theorem separates_complex {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Set (Ω → ℂ)} (hs : determines s)
    (hm : ∀ u ∈ s, Measurable u ∧ ∀ x, ‖u x‖ ≤ 1)
    (hc : ∀ u ∈ s, (fun x => conj (u x)) ∈ s)
    {f : Ω → ℂ} (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    separates P s f := by
  intro w hw ht
  have hr : Integrable (fun x => (w x).re) P := hw.re
  have hi : Integrable (fun x => (w x).im) P := hw.im
  have key (g : Ω → ℂ) (hg : Measurable g) (h : ∀ x, ‖g x‖ ≤ 1) :
      (∫ x, g x * w x ∂P) = (∫ x, g x * ((w x).re : ℂ) ∂P) +
        (∫ x, g x * ((w x).im : ℂ) ∂P) * Complex.I := by
    erw [← integral_mul_const,← integral_add
      (hr.ofReal.bdd_mul hg.aestronglyMeasurable (.of_forall h))
      ((hi.ofReal.bdd_mul hg.aestronglyMeasurable (.of_forall h)).mul_const Complex.I)]
    simp only [mul_assoc,← mul_add]
    exact integral_congr_ae (.of_forall fun x => congrArg (g x * ·) (Complex.re_add_im (w x)).symm)
  have both (u) (hu : u ∈ s) :
      (∫ x, u x * ((w x).re : ℂ) ∂P) = 0 ∧ (∫ x, u x * ((w x).im : ℂ) ∂P) = 0 := by
    have h := ht u hu
    have h' := congrArg (starRingEnd ℂ) (ht _ (hc u hu))
    rw [key u (hm u hu).1 (hm u hu).2] at h
    rw [key _ (hm _ (hc u hu)).1 (hm _ (hc u hu)).2] at h'
    simp only [map_add,map_mul,← integral_conj,starRingEnd_self_apply,Complex.conj_ofReal,
      Complex.conj_I,map_zero] at h'
    constructor
    · linear_combination (h+h')/2
    · apply (mul_eq_zero.mp (show (∫ x, u x * ((w x).im : ℂ) ∂P) * Complex.I = 0
        from by linear_combination (h-h')/2)).resolve_right Complex.I_ne_zero
  rw [key f hf hb,separates_real hs hm hr (fun u hu => (both u hu).1) hf hb,
    separates_real hs hm hi (fun u hu => (both u hu).2) hf hb,zero_mul,zero_add]

end IGBlueprint.Lib.N24_4
