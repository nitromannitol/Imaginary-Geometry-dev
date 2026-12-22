import IGBlueprint.Lib.N30_2EnergyDistribution
import IGBlueprint.Lib.N30_2CompletedMultiplier
import IGBlueprint.Lib.N25_3_PinReal

/-! 25.3: the complex version of the pinned-event identity. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical RealInnerProductSpace
namespace IGBlueprint.Lib.N25_3
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
open LQGMetric.MarkovGermVer LQGMetric.Blueprint
open N22_1 N30_2CompletedMultiplier N30_2EnergyDistribution

theorem PinComplex {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Gauge} (hg : g.plane) {W : Window} (hw : (points W).Nonempty) {Z : Ω → Fld W}
    (hz : Measurable Z) {u : Ω → ℂ} (hu : Measurable u) (hi : Integrable u P)
    (hc : ∀ φ : Test W, g.frequencies φ → ∫ x, u x * IGBlueprint.cis (Z x φ) ∂P = 0)
    {B : Set (Fld W)} (hb : MeasurableSet B) :
    ∫ x in (g.pin ∘ Z) ⁻¹' B, u x ∂P = 0 := by
  have hneg : ∀ φ : Test W, g.frequencies φ → g.frequencies (-φ) := by
    intro φ hφ
    have hm : IGBlueprint.mass (-φ) = -IGBlueprint.mass φ := by
      rw [N21_2.mass_eq_window, map_neg, ← N21_2.mass_eq_window]
    cases g with
    | absolute => exact absurd hg id
    | constants =>
      change IGBlueprint.mass (-φ) = 0
      rw [hm, show IGBlueprint.mass φ = 0 from hφ, neg_zero]
    | turns r =>
      obtain ⟨n, hn⟩ := hφ
      exact ⟨-n, by rw [hm, mul_neg, hn, Int.cast_neg, mul_neg]⟩
  have hcis : ∀ a : ℝ, IGBlueprint.cis (-a) = (starRingEnd ℂ) (IGBlueprint.cis a) := by
    intro a
    unfold IGBlueprint.cis
    rw [← Complex.exp_conj]
    congr 1
    simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
  set v : Ω → ℂ := fun x => (starRingEnd ℂ) (u x) with hv
  have hvi : Integrable v P := Complex.conjCLE.toContinuousLinearMap.integrable_comp hi
  have hvm : Measurable v := Complex.continuous_conj.measurable.comp hu
  have hcv : ∀ φ : Test W, g.frequencies φ → ∫ x, v x * IGBlueprint.cis (Z x φ) ∂P = 0 := by
    intro φ hφ
    have h1 := congrArg (starRingEnd ℂ) (hc (-φ) (hneg φ hφ))
    rw [map_zero, ← integral_conj] at h1
    rw [← h1]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change _ = (starRingEnd ℂ) (u x * IGBlueprint.cis (Z x (-φ)))
    rw [map_neg, hcis, map_mul, Complex.conj_conj]
  have hprod : ∀ (f : Ω → ℂ), Integrable f P → ∀ φ : Test W,
      Integrable (fun x => f x * IGBlueprint.cis (Z x φ)) P := by
    intro f hf φ
    have hcz : AEStronglyMeasurable (fun x => IGBlueprint.cis (Z x φ)) P :=
      ((continuous_cis'.measurable).comp
        ((measurable_distOn_apply φ).comp hz)).aestronglyMeasurable
    refine Integrable.mono' hf.norm (hf.aestronglyMeasurable.mul hcz) (ae_of_all _ fun x => ?_)
    rw [norm_mul, show ‖IGBlueprint.cis (Z x φ)‖ = 1 from
      Complex.norm_exp_ofReal_mul_I _, mul_one]
  have hre : ∫ x in (g.pin ∘ Z) ⁻¹' B, (u x).re ∂P = 0 := by
    refine PinReal hg hw hz (Complex.measurable_re.comp hu) hi.re (fun φ hφ => ?_) hb
    have e : (fun x => (((u x).re : ℝ) : ℂ) * IGBlueprint.cis (Z x φ)) =
        fun x => (1 / 2 : ℂ) * (u x * IGBlueprint.cis (Z x φ) + v x * IGBlueprint.cis (Z x φ)) := by
      funext x
      rw [Complex.re_eq_add_conj]
      simp only [hv]
      ring
    change ∫ x, (((u x).re : ℝ) : ℂ) * IGBlueprint.cis (Z x φ) ∂P = 0
    rw [e, integral_const_mul, integral_add (hprod u hi φ) (hprod v hvi φ), hc φ hφ, hcv φ hφ,
      add_zero, mul_zero]
  have him : ∫ x in (g.pin ∘ Z) ⁻¹' B, (u x).im ∂P = 0 := by
    refine PinReal hg hw hz (Complex.measurable_im.comp hu) hi.im (fun φ hφ => ?_) hb
    have e : (fun x => (((u x).im : ℝ) : ℂ) * IGBlueprint.cis (Z x φ)) =
        fun x => (2 * Complex.I)⁻¹ *
          (u x * IGBlueprint.cis (Z x φ) - v x * IGBlueprint.cis (Z x φ)) := by
      funext x
      rw [Complex.im_eq_sub_conj]
      simp only [hv]
      ring
    change ∫ x, (((u x).im : ℝ) : ℂ) * IGBlueprint.cis (Z x φ) ∂P = 0
    rw [e, integral_const_mul, integral_sub (hprod u hi φ) (hprod v hvi φ), hc φ hφ, hcv φ hφ,
      sub_self, mul_zero]
  apply Complex.ext
  · rw [Complex.zero_re]
    exact (integral_re hi.restrict).symm.trans hre
  · rw [Complex.zero_im]
    exact (integral_im hi.restrict).symm.trans him

end IGBlueprint.Lib.N25_3
