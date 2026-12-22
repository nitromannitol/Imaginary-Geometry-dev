import IGBlueprint.Lib.N30_2EnergyDistribution
import IGBlueprint.Lib.N30_2CompletedMultiplier
import IGBlueprint.Lib.N25_3_PinExt

/-! 25.3: a real weight orthogonal to all admissible characters vanishes on pinned events. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical RealInnerProductSpace
namespace IGBlueprint.Lib.N25_3
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
open LQGMetric.MarkovGermVer LQGMetric.Blueprint
open N22_1 N30_2CompletedMultiplier N30_2EnergyDistribution

theorem PinReal {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Gauge} (hg : g.plane) {W : Window} (hw : (points W).Nonempty) {Z : Ω → Fld W}
    (hz : Measurable Z) {u : Ω → ℝ} (hu : Measurable u) (hi : Integrable u P)
    (hc : ∀ φ : Test W, g.frequencies φ → ∫ x, (u x : ℂ) * IGBlueprint.cis (Z x φ) ∂P = 0)
    {B : Set (Fld W)} (hb : MeasurableSet B) :
    ∫ x in (g.pin ∘ Z) ⁻¹' B, u x ∂P = 0 := by
  have hpin : Measurable (g.pin : Fld W → Fld W) := N25_2Pin.measurable_pin hw hg
  set μ := P.withDensity (fun x => ENNReal.ofReal (u x)) with hμ
  set ν := P.withDensity (fun x => ENNReal.ofReal (-u x)) with hν
  haveI : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hi.2
  haveI : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hi.neg.2
  have he : ∀ φ : Test W, g.frequencies φ →
      (∫ F, IGBlueprint.cis (F φ) ∂(μ.map Z)) = ∫ F, IGBlueprint.cis (F φ) ∂(ν.map Z) := by
    intro φ hφ
    have hcm : Measurable fun T : Fld W => IGBlueprint.cis (T φ) :=
      (continuous_cis'.measurable).comp (measurable_distOn_apply φ)
    have hcz : AEStronglyMeasurable (fun x => IGBlueprint.cis (Z x φ)) P :=
      (hcm.comp hz).aestronglyMeasurable
    have key : ∀ v : Ω → ℝ, Measurable v → Integrable v P →
        Integrable (fun x => (max (v x) 0 : ℝ) • IGBlueprint.cis (Z x φ)) P ∧
        (∫ F, IGBlueprint.cis (F φ) ∂((P.withDensity fun x => ENNReal.ofReal (v x)).map Z)) =
          ∫ x, (max (v x) 0 : ℝ) • IGBlueprint.cis (Z x φ) ∂P := by
      intro v hv hvi
      refine ⟨Integrable.mono' hvi.norm
        ((hv.max measurable_const).aestronglyMeasurable.smul hcz) (ae_of_all _ fun x => ?_), ?_⟩
      · rw [norm_smul, show ‖IGBlueprint.cis (Z x φ)‖ = 1 from
          Complex.norm_exp_ofReal_mul_I _, mul_one, Real.norm_of_nonneg (le_max_right _ _),
          Real.norm_eq_abs]
        exact max_le (le_abs_self _) (abs_nonneg _)
      · rw [integral_map hz.aemeasurable hcm.aestronglyMeasurable,
          integral_withDensity_eq_integral_toReal_smul hv.ennreal_ofReal
            (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
        exact integral_congr_ae (ae_of_all _ fun x => by
          change (ENNReal.ofReal (v x)).toReal • IGBlueprint.cis (Z x φ) = _
          rw [ENNReal.toReal_ofReal'])
    obtain ⟨i1, e1⟩ := key u hu hi
    obtain ⟨i2, e2⟩ := key (fun x => -u x) hu.neg hi.neg
    rw [e1, e2, ← sub_eq_zero, ← integral_sub i1 i2, ← hc φ hφ]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change (max (u x) 0 : ℝ) • IGBlueprint.cis (Z x φ) -
      (max (-u x) 0 : ℝ) • IGBlueprint.cis (Z x φ) = (u x : ℂ) * IGBlueprint.cis (Z x φ)
    rw [← sub_smul, Complex.real_smul]
    congr 2
    rcases le_total 0 (u x) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), zero_sub, neg_neg]
  have hpinned := PinExt hg hw he
  have h1 := congrArg (fun κ => κ B) hpinned
  try simp only at h1
  rw [Measure.map_map hpin hz, Measure.map_map hpin hz, Measure.map_apply (hpin.comp hz) hb,
    Measure.map_apply (hpin.comp hz) hb, hμ, hν, withDensity_apply _ ((hpin.comp hz) hb),
    withDensity_apply _ ((hpin.comp hz) hb)] at h1
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi.restrict, h1, sub_self]

end IGBlueprint.Lib.N25_3
