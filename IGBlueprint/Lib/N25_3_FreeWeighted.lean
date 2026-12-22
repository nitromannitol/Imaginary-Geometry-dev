import IGBlueprint.Lib.N30_2EnergyDistribution
import IGBlueprint.Lib.N30_2CompletedMultiplier
import IGBlueprint.Lib.N25_3_PinComplex
import IGBlueprint.Lib.N25_3_FreeLimit
import IGBlueprint.Lib.N22_1MarkovCore
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.N25_2Plane

/-! 25.3: the invisible character factors through every local observation. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical RealInnerProductSpace
namespace IGBlueprint.Lib.N25_3
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
open LQGMetric.MarkovGermVer LQGMetric.Blueprint
open N22_1 N30_2CompletedMultiplier N30_2EnergyDistribution

theorem FreeWeighted {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Gauge} (hg : g.plane) {F : Ω → Fld ⊤} (hm : Measurable F)
    (hl : P.map F = g.planeLaw ⊤) {O : Window} (ho : (points O).Nonempty) {Z : Ω → ℝ} {s : ℝ}
    (hz : Measurable Z)
    (hu : ∀ {θ : PlaneTest}, tsupport θ ⊆ points O → g.frequencies θ → ∀ t : ℝ,
      (∫ x, IGBlueprint.cis (t * Z x + F x θ) ∂P) =
        (Real.exp (-(t ^ 2 * s) / 2) : ℂ) * ∫ x, IGBlueprint.cis (F x θ) ∂P) :
    ∀ u : Ω → ℂ, Measurable[observed (g.localize O ∘ F)] u →
      (∀ᵐ x ∂P, ‖u x‖ ≤ 1) →
      (∫ x, u x * IGBlueprint.cis (Z x) ∂P) = (Real.exp (-s / 2) : ℂ) * ∫ x, u x ∂P := by
  intro u hum hu1
  have hres : Measurable fun x => restrictField O (F x) :=
    (N2_3R.measurable_restrictField (show O ≤ ⊤ from le_top)).comp hm
  set W : Ω → Fld O := fun x => restrictField O (F x) with hW
  have hLm : Measurable (g.localize O ∘ F) := (N25_2Pin.measurable_pin ho hg).comp hres
  have hσ : observed (g.localize O ∘ F) ≤ mΩ := hLm.comap_le
  set c : ℂ := (Real.exp (-s / 2) : ℂ) with hc
  set D : Ω → ℂ := fun x => IGBlueprint.cis (Z x) - c with hD
  have hZc : Measurable fun x => IGBlueprint.cis (Z x) := (continuous_cis'.measurable).comp hz
  have hZi : Integrable (fun x => IGBlueprint.cis (Z x)) P :=
    Integrable.mono' (integrable_const (1 : ℝ)) hZc.aestronglyMeasurable
      (ae_of_all _ fun x => (Complex.norm_exp_ofReal_mul_I _).le)
  have hDi : Integrable D P := hZi.sub (integrable_const _)
  have hDm : Measurable D := hZc.sub measurable_const
  have hch : ∀ γ : Test O, g.frequencies γ →
      ∫ x, D x * IGBlueprint.cis (W x γ) ∂P = 0 := by
    intro γ hγ
    set θ : PlaneTest := InteractingSLE.GFF.testIncl O ⊤ γ with hθ
    have hθc : ((θ : PlaneTest) : ℂ → ℝ) = γ :=
      InteractingSLE.GFF.coe_testIncl (le_top : O ≤ ⊤) γ
    have hθs : tsupport (θ : ℂ → ℝ) ⊆ points O := by
      rw [hθc]; exact γ.tsupport_subset
    have hθp : g.frequencies θ := frequencies_of_mass hg (N25_2.mass_testIncl γ) hγ
    have hW' : ∀ x, W x γ = F x θ := by
      intro x
      change restrictField O (F x) γ = _
      rw [N25_2.restrictField_eq (le_top : O ≤ ⊤), InteractingSLE.GFF.restrictDist_apply]
    have hFm : Measurable fun x => IGBlueprint.cis (F x θ) :=
      (continuous_cis'.measurable).comp ((measurable_distOn_apply θ).comp hm)
    have hFi : Integrable (fun x => IGBlueprint.cis (F x θ)) P :=
      Integrable.mono' (integrable_const (1 : ℝ)) hFm.aestronglyMeasurable
        (ae_of_all _ fun x => (Complex.norm_exp_ofReal_mul_I _).le)
    have hZF : Integrable (fun x => IGBlueprint.cis (1 * Z x + F x θ)) P :=
      Integrable.mono' (integrable_const (1 : ℝ))
        ((continuous_cis'.measurable).comp
          ((hz.const_mul 1).add ((measurable_distOn_apply θ).comp hm))).aestronglyMeasurable
        (ae_of_all _ fun x => (Complex.norm_exp_ofReal_mul_I _).le)
    have e : (fun x => D x * IGBlueprint.cis (W x γ)) =
        fun x => IGBlueprint.cis (1 * Z x + F x θ) - c * IGBlueprint.cis (F x θ) := by
      funext x
      rw [hW' x, one_mul, cis_add']
      simp only [hD]
      ring
    have ec : (Real.exp (-((1 : ℝ) ^ 2 * s) / 2) : ℂ) = c := by
      rw [hc, one_pow, one_mul]
    rw [e, integral_sub hZF (hFi.const_mul c), integral_const_mul, hu hθs hθp 1, ec, sub_self]
  have hzero : (fun _ => (0 : ℂ)) =ᵐ[P] P[D|observed (g.localize O ∘ F)] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hσ hDi
      (fun _ _ _ => integrableOn_zero) (fun S hS _ => ?_) aestronglyMeasurable_const
    obtain ⟨B, hB, rfl⟩ := hS
    rw [integral_zero]
    exact (PinComplex hg ho hres hDm hDi hch hB).symm
  have huD : Integrable (fun x => u x * D x) P := by
    refine Integrable.mono' hDi.norm
      (((hum.mono hσ le_rfl).aestronglyMeasurable).mul hDm.aestronglyMeasurable) ?_
    filter_upwards [hu1] with x hx
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hx
  have hui : Integrable u P := Integrable.mono' (integrable_const (1 : ℝ))
    (hum.mono hσ le_rfl).aestronglyMeasurable hu1
  have huZ : Integrable (fun x => u x * IGBlueprint.cis (Z x)) P := by
    refine Integrable.mono' hui.norm
      (((hum.mono hσ le_rfl).aestronglyMeasurable).mul hZc.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [norm_mul, show ‖IGBlueprint.cis (Z x)‖ = 1 from
      Complex.norm_exp_ofReal_mul_I _, mul_one]
  have hpull : P[fun x => u x * D x|observed (g.localize O ∘ F)] =ᵐ[P]
      fun x => u x * (P[D|observed (g.localize O ∘ F)]) x :=
    condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ)
      hum.stronglyMeasurable huD hDi
  have h0 : ∫ x, u x * D x ∂P = 0 := by
    rw [← integral_condExp hσ]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hpull, hzero] with x h1 h2
    rw [h1, ← h2, mul_zero]
    rfl
  have e : (fun x => u x * D x) = fun x => u x * IGBlueprint.cis (Z x) - u x * c := by
    funext x; simp only [hD]; ring
  rw [e, integral_sub huZ (hui.mul_const c), integral_mul_const, sub_eq_zero] at h0
  rw [h0, mul_comm]

end IGBlueprint.Lib.N25_3
