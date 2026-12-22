import IGBlueprint.Lib.N30_2EnergyDistribution
import IGBlueprint.Lib.N30_2CompletedMultiplier
import IGBlueprint.Lib.N25_3Forward

/-! 25.3: the cosine bound places a variable in L two. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical RealInnerProductSpace
namespace IGBlueprint.Lib.N25_3
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
open LQGMetric.MarkovGermVer LQGMetric.Blueprint
open N22_1 N30_2CompletedMultiplier N30_2EnergyDistribution

theorem CosLp {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hy : Measurable Y) {c : ℝ} (hc : 0 ≤ c)
    (hs : ∀ t : ℝ, 1 - t ^ 2 * c / 2 ≤ ∫ x, Real.cos (t * Y x) ∂P) :
    ∃ Z : Lp ℝ 2 P, (fun x => Z x) =ᵐ[P] Y ∧ ‖Z‖ ^ 2 ≤ c := by
  have h := lintegral_sq_le_of_cos hy.aemeasurable hc hs
  have hnn : 0 ≤ᵐ[P] fun x => Y x ^ 2 := ae_of_all _ fun x => sq_nonneg _
  have hsqm : AEStronglyMeasurable (fun x => Y x ^ 2) P :=
    (hy.pow_const 2).aestronglyMeasurable
  have hint : Integrable (fun x => Y x ^ 2) P :=
    ⟨hsqm, (hasFiniteIntegral_iff_ofReal hnn).2 (h.trans_lt ENNReal.ofReal_lt_top)⟩
  have hmem : MemLp Y 2 P := (memLp_two_iff_integrable_sq hy.aestronglyMeasurable).2 hint
  refine ⟨hmem.toLp Y, hmem.coeFn_toLp, ?_⟩
  have e : ‖hmem.toLp Y‖ ^ 2 = ∫ x, Y x ^ 2 ∂P := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with x hx
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [e, integral_eq_lintegral_of_nonneg_ae hnn hsqm]
  exact ENNReal.toReal_le_of_le_ofReal hc h

end IGBlueprint.Lib.N25_3
