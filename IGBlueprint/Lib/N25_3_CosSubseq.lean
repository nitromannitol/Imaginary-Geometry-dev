import IGBlueprint.Lib.N30_2EnergyDistribution
import IGBlueprint.Lib.N30_2CompletedMultiplier
import IGBlueprint.Lib.N25_3_CosLp
import IGBlueprint.Lib.N25_3_PlaneBounds
import IGBlueprint.Lib.N21_2WPZeroMass

/-! 25.3: a Cauchy sequence of tests has a subsequence along which the field converges. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical RealInnerProductSpace
namespace IGBlueprint.Lib.N25_3
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
open LQGMetric.MarkovGermVer LQGMetric.Blueprint
open N22_1 N30_2CompletedMultiplier N30_2EnergyDistribution

theorem cosSubseq_of_eval {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Ω → Fld ⊤} (hm : ∀ φ : PlaneTest, Measurable fun x => F x φ)
    (hcos : ∀ φ : PlaneTest, IGBlueprint.mass φ = 0 → ∀ t : ℝ,
      1 - t ^ 2 * planeCov φ φ / 2 ≤ ∫ x, Real.cos (t * F x φ) ∂P)
    {ξ : ℕ → TestC0}
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
      planeCov ((ξ n).1 - (ξ m).1) ((ξ n).1 - (ξ m).1) ≤ ε ^ 2) :
    ∃ (Z : Ω → ℝ) (k : ℕ → ℕ), Measurable Z ∧ StrictMono k ∧
      ∀ᵐ x ∂P, Tendsto (fun n => F x (ξ (k n)).1) atTop (𝓝 (Z x)) := by
  have hint : ∀ χ : TestC, Integrable (χ : ℂ → ℝ) := fun χ =>
    χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport
  have hmz : ∀ n m, ∫ x, (((ξ n).1 - (ξ m).1 : TestC) : ℂ → ℝ) x = 0 := by
    intro n m
    change ∫ x, (((ξ n).1 : ℂ → ℝ) x - ((ξ m).1 : ℂ → ℝ) x) = 0
    rw [integral_sub (hint _) (hint _), (ξ n).2, (ξ m).2, sub_zero]
  have hL : ∀ χ : TestC0, ∃ Z : Lp ℝ 2 P, (fun x => Z x) =ᵐ[P] (fun x => F x χ.1) ∧
      ‖Z‖ ^ 2 ≤ planeCov χ.1 χ.1 := fun χ =>
    CosLp (hm χ.1) (N21_2.planeCov_nonneg_zeroMass χ.1 χ.2) (hcos χ.1 χ.2)
  choose Y hY using fun n => hL (ξ n)
  have hcauchy : CauchySeq Y := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := hc (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn m hm' => ?_⟩
    obtain ⟨Z, hZ, hZn⟩ := hL ⟨(ξ n).1 - (ξ m).1, hmz n m⟩
    have e : Z = Y n - Y m := by
      refine Lp.ext ?_
      filter_upwards [hZ, Lp.coeFn_sub (Y n) (Y m), (hY n).1, (hY m).1] with x a b c d
      rw [a, b, Pi.sub_apply, c, d]
      exact map_sub (F x) _ _
    rw [dist_eq_norm, ← e]
    have h1 : ‖Z‖ ^ 2 ≤ (ε / 2) ^ 2 := hZn.trans (hN n hn m hm')
    have h2 := abs_le_of_sq_le_sq h1 (half_pos hε).le
    rw [abs_of_nonneg (norm_nonneg _)] at h2
    exact h2.trans_lt (half_lt_self hε)
  obtain ⟨Z₀, hZ₀⟩ := cauchySeq_tendsto_of_complete hcauchy
  obtain ⟨k, hk, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hZ₀).exists_seq_tendsto_ae
  refine ⟨fun x => Z₀ x, k, (Lp.stronglyMeasurable Z₀).measurable, hk, ?_⟩
  filter_upwards [hae, ae_all_iff.2 fun n => (hY n).1] with x h1 h2
  exact h1.congr fun n => h2 (k n)

theorem CosSubseq {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Ω → Fld ⊤} (hm : Measurable F)
    (hcos : ∀ φ : PlaneTest, IGBlueprint.mass φ = 0 → ∀ t : ℝ,
      1 - t ^ 2 * planeCov φ φ / 2 ≤ ∫ x, Real.cos (t * F x φ) ∂P)
    {ξ : ℕ → TestC0}
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
      planeCov ((ξ n).1 - (ξ m).1) ((ξ n).1 - (ξ m).1) ≤ ε ^ 2) :
    ∃ (Z : Ω → ℝ) (k : ℕ → ℕ), Measurable Z ∧ StrictMono k ∧
      ∀ᵐ x ∂P, Tendsto (fun n => F x (ξ (k n)).1) atTop (𝓝 (Z x)) :=
  cosSubseq_of_eval (fun φ => (measurable_distOn_apply φ).comp hm) hcos hc

end IGBlueprint.Lib.N25_3
