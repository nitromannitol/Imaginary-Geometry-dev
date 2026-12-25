import MoT.S03F1D
import MoT.S03F4A

/-!
# F4, part E: `(h, f)_∇` for even test functions `f`, field with free boundary on the upper half
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F4

open MoT.S03F1 MoT.S03F2 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D V : Window}
  {SD : Submodule ℝ (Test D)} {C : LinearMap.BilinForm ℝ (Test D)}

theorem ae_im_ne : ∀ᵐ z : ℂ, z.im ≠ 0 := by
  have h : volume {z : ℂ | z.im = 0} = 0 := by
    have e : {z : ℂ | z.im = 0} = Complex.measurableEquivRealProd ⁻¹' (univ ×ˢ {0}) := by
      ext z; simp
    rw [e, Complex.volume_preserving_equiv_real_prod.measure_preimage
      (MeasurableSet.univ.prod (measurableSet_singleton _)).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod]
    simp
  rw [ae_iff]
  simpa using h

/-- Integral of an even function over the upper half. -/
theorem half_integral (hs : MapsTo star (points D) (points D))
    (hV : points V = points D ∩ {z | 0 < z.im}) {g : ℂ → ℝ} (hg : IntegrableOn g (points D))
    (he : ∀ z, g (star z) = g z) : 2 * ∫ z in points V, g z = ∫ z in points D, g z := by
  have mD := measurableSet_points D
  have mV := measurableSet_points V
  set G := (points D).indicator g with hG
  have hGi : Integrable G := (integrable_indicator_iff mD).2 hg
  have hGe : ∀ z, G (star z) = G z := fun z => by
    by_cases hz : z ∈ points D
    · rw [hG, indicator_of_mem hz, indicator_of_mem (hs hz), he]
    · have : star z ∉ points D := fun h => hz (by simpa using hs h)
      rw [hG, indicator_of_notMem hz, indicator_of_notMem this]
  have h1 := QuantumZipper.CMTV.setIntegral_Hbar_eq_half hGi hGe
  have h2 : ∫ z in QuantumZipper.Hbar, G z = ∫ z in points V, g z := by
    rw [← integral_indicator QuantumZipper.CMTV.measurableSet_Hbar_cm, ← integral_indicator mV]
    refine integral_congr_ae ?_
    filter_upwards [ae_im_ne] with z hz
    by_cases h0 : 0 < z.im
    · have h3 : z ∈ QuantumZipper.Hbar := h0.le
      rw [indicator_of_mem h3]
      by_cases hd : z ∈ points D
      · rw [hG, indicator_of_mem hd, indicator_of_mem (by rw [hV]; exact ⟨hd, h0⟩)]
      · rw [hG, indicator_of_notMem hd, indicator_of_notMem (by rw [hV]; exact fun h => hd h.1)]
    · have h3 : z ∉ QuantumZipper.Hbar := fun h => h0 (lt_of_le_of_ne h (Ne.symm hz))
      rw [indicator_of_notMem h3, indicator_of_notMem (by rw [hV]; exact fun h => h0 h.2)]
  rw [← h2, h1, ← integral_indicator mD]
  ring

theorem norm_grad_star {f : ℂ → ℝ} (hf : ∀ z, f (star z) = f z) (z : ℂ) :
    ‖gradient f (star z)‖ = ‖gradient f z‖ := by
  rw [norm_gradient, norm_gradient]
  have e : f = f ∘ Complex.conjLIE := funext fun w => (hf w).symm
  conv_rhs => rw [e]
  have h1 : fderiv ℝ (f ∘ Complex.conjLIE) z =
      (fderiv ℝ f (Complex.conjLIE z)).comp
        (Complex.conjLIE.toContinuousLinearEquiv : ℂ →L[ℝ] ℂ) :=
    Complex.conjLIE.toContinuousLinearEquiv.comp_right_fderiv
  rw [h1]
  exact (ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ Complex.conjLIE).symm

/-- The energy of an even function is twice the energy on the upper half. -/
theorem gradE_half (hs : MapsTo star (points D) (points D))
    (hV : points V = points D ∩ {z | 0 < z.im}) {f : ℂ → ℝ} (hf : ∀ z, f (star z) = f z)
    (hg : MemLp (gradient f) 2 (volume.restrict (points D))) :
    gradE D (gradient f) = 2 * gradE V (gradient f) := by
  unfold gradE
  rw [← half_integral hs hV (g := fun z => ‖gradient f z‖ ^ 2)
    ((memLp_two_iff_integrable_sq_norm hg.1).1 hg) fun z => by simp only [norm_grad_star hf z]]
  ring

theorem even_apply (hs : MapsTo star (points D) (points D)) (hVD : V ≤ D) (φ : Test V) (z : ℂ) :
    evenTest D φ z = (√2)⁻¹ * (φ z + φ (star z)) := by
  show (√2)⁻¹ * (asTest D φ z + asTest D (fun z => φ (star z)) z) = _
  rw [asTest_apply hVD, exists_flip hs hVD]

theorem even_add (hs : MapsTo star (points D) (points D)) (hVD : V ≤ D) (φ ψ : Test V) :
    evenTest D (φ + ψ) = evenTest D φ + evenTest D ψ := by
  refine TestFunction.ext fun z => ?_
  show evenTest D (φ + ψ) z = evenTest D φ z + evenTest D ψ z
  rw [even_apply hs hVD, even_apply hs hVD, even_apply hs hVD]
  show (√2)⁻¹ * (φ z + ψ z + (φ (star z) + ψ (star z))) = _
  ring

theorem even_sub (hs : MapsTo star (points D) (points D)) (hVD : V ≤ D) (φ ψ : Test V) :
    evenTest D (φ - ψ) = evenTest D φ - evenTest D ψ := by
  refine TestFunction.ext fun z => ?_
  show evenTest D (φ - ψ) z = evenTest D φ z - evenTest D ψ z
  rw [even_apply hs hVD, even_apply hs hVD, even_apply hs hVD]
  show (√2)⁻¹ * (φ z - ψ z + (φ (star z) - ψ (star z))) = _
  ring

/-- `∫ f · even φ = √2 ∫ f φ` for even `f`. -/
theorem int_even (hs : MapsTo star (points D) (points D)) (hVD : V ≤ D) {f : ℂ → ℝ}
    (hf : ∀ z, f (star z) = f z) (hc : Continuous f) (φ : Test V) :
    ∫ z, f z * evenTest D φ z = √2 * ∫ z, f z * φ z := by
  have i1 : Integrable fun z => f z * φ z :=
    (hc.mul φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
  have i2 : Integrable fun z => f (star z) * φ (star z) :=
    (measurePreserving_star.integrable_comp_of_integrable i1)
  have e : (fun z => f z * evenTest D φ z) =
      fun z => (√2)⁻¹ * (f z * φ z + f (star z) * φ (star z)) := by
    funext z; rw [even_apply hs hVD, hf]; ring
  rw [e, integral_const_mul, integral_add i1 i2, integral_star fun z => f z * φ z]
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h0 : √2 ≠ 0 := by positivity
  field_simp
  rw [sq, h2]; ring

end MoT.S03F4
