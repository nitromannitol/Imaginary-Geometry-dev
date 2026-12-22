import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem

/-- Bounded tests converging in probability on couplings give convergence of the marginal
integrals. -/
theorem MarginalTests {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : ℕ → Measure Y}
    {J : ℕ → Measure (X × Y)} (hj : ∀ n, Coupling (J n) μ (ν n))
    {f : X → ℝ} {g : ℕ → Y → ℝ} (hf : Measurable f) (hg : ∀ n, Measurable (g n))
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C) (hd : ∀ n y, |g n y| ≤ C)
    (hp : ∀ δ : ℝ, 0 < δ → Tendsto (fun n => J n {p | δ ≤ |g n p.2 - f p.1|}) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ y, g n y ∂ν n) atTop (𝓝 (∫ x, f x ∂μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ := ε/2 with hδd
  have hδ : 0 < δ := by positivity
  let D : ℕ → Set (X × Y) := fun n => {p | δ ≤ |g n p.2 - f p.1|}
  have hD : ∀ n, MeasurableSet (D n) := fun n => measurableSet_le measurable_const
    (continuous_abs.measurable.comp (((hg n).comp measurable_snd).sub (hf.comp measurable_fst)))
  have ht : Tendsto (fun n => δ + (J n (D n)).toReal * (2*C)) atTop (𝓝 (δ + 0 * (2*C))) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hp δ hδ)
    rw [ENNReal.toReal_zero] at h
    exact tendsto_const_nhds.add (h.mul_const _)
  have hlt : ∀ᶠ n in atTop, δ + (J n (D n)).toReal * (2*C) < ε :=
    ht.eventually_lt_const (by rw [zero_mul, add_zero, hδd]; exact half_lt_self hε)
  filter_upwards [hlt] with n hn
  have hJ : IsProbabilityMeasure (J n) := by
    have : IsProbabilityMeasure ((J n).map Prod.fst) := by rw [(hj n).1]; infer_instance
    exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp this
  have hfi : Integrable (fun p : X × Y => f p.1) (J n) :=
    Integrable.of_bound (hf.comp measurable_fst).aestronglyMeasurable C
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hb _)
  have hgi : Integrable (fun p : X × Y => g n p.2) (J n) :=
    Integrable.of_bound ((hg n).comp measurable_snd).aestronglyMeasurable C
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hd _ _)
  have h1 : ∫ y, g n y ∂ν n = ∫ p, g n p.2 ∂J n := by
    rw [← (hj n).2, integral_map measurable_snd.aemeasurable (hg n).aestronglyMeasurable]
  have h2 : ∫ x, f x ∂μ = ∫ p, f p.1 ∂J n := by
    rw [← (hj n).1, integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable]
  rw [Real.dist_eq, h1, h2, ← integral_sub hgi hfi, ← Real.norm_eq_abs]
  refine lt_of_le_of_lt ((norm_integral_le_integral_norm _).trans ?_) hn
  have hpt : ∀ p : X × Y, ‖g n p.2 - f p.1‖ ≤ δ + (D n).indicator (fun _ => 2*C) p := by
    intro p
    rw [Real.norm_eq_abs]
    by_cases h : p ∈ D n
    · rw [Set.indicator_of_mem h]
      have := abs_sub (g n p.2) (f p.1)
      linarith [hb p.1, hd n p.2]
    · rw [Set.indicator_of_notMem h, add_zero]
      exact (not_le.mp h).le
  refine (integral_mono (hgi.sub hfi).norm
    ((integrable_const _).add ((integrable_const _).indicator (hD n))) hpt).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) ((integrable_const _).indicator (hD n)),
    integral_indicator (hD n), setIntegral_const, integral_const, probReal_univ, one_smul,
    smul_eq_mul]
  rfl

end IGBlueprint.Lib.N8_1StageAlign
