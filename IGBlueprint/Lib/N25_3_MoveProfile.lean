import IGBlueprint.Lib.N30_2EnergyDistribution
import IGBlueprint.Lib.N30_2CompletedMultiplier
import IGBlueprint.Lib.N25_3_PlaneBounds
import IGBlueprint.Lib.N25_3_MoveCov

/-! 25.3: the covariance bounds and limits for the actual random window. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical RealInnerProductSpace
namespace IGBlueprint.Lib.N25_3
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
open LQGMetric.MarkovGermVer LQGMetric.Blueprint
open N22_1 N30_2CompletedMultiplier N30_2EnergyDistribution

theorem MoveProfile {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Ω₀ : Type} [MeasurableSpace Ω₀] {Q : Measure Ω₀}
    {A : Ω → Window} (ha : Measurable A) {D : Ω₀ → Window} (hd : AEMeasurable D Q)
    (he : P.map A = Q.map D) (had : ∀ᵐ x ∂Q, ZBAdmissible (D x)) {O : Window}
    (ho : (points O).Nonempty) {B : Set Window} (hb : MeasurableSet B)
    (hcover : ∀ W ∈ B, (Set.univ : Set ℂ) ⊆ points W ∪ points O) {ξ : ℕ → TestC0} {s : ℝ}
    (hl : ∀ (W : Window), ZBAdmissible W → (Set.univ : Set ℂ) ⊆ points W ∪ points O →
      ∀ θ : PlaneTest, tsupport θ ⊆ points O → ∀ t : ℝ,
        Tendsto (fun n => greenCov (points W) (t • (ξ n).1 + θ) (t • (ξ n).1 + θ)) atTop
          (𝓝 (t ^ 2 * s + greenCov (points W) θ θ))) :
    (∀ φ : PlaneTest, ∀ᵐ x ∂P, 0 ≤ greenCov (points (A x)) φ φ ∧
      (IGBlueprint.mass φ = 0 → greenCov (points (A x)) φ φ ≤ planeCov φ φ)) ∧
    ∀ θ : PlaneTest, tsupport θ ⊆ points O → ∀ t : ℝ,
      ∀ᵐ x ∂P, A x ∈ B →
        Tendsto (fun n => greenCov (points (A x)) (t • (ξ n).1 + θ) (t • (ξ n).1 + θ))
          atTop (𝓝 (t ^ 2 * s + greenCov (points (A x)) θ θ)) := by
  refine ⟨fun φ => ?_, fun θ hθ t => ?_⟩
  · have hS : MeasurableSet {z : ℕ → ℝ | 0 ≤ z 0 ∧ (IGBlueprint.mass φ = 0 → z 0 ≤ planeCov φ φ)} := by
      by_cases hm : IGBlueprint.mass φ = 0
      · simp only [hm, true_implies]
        exact (measurableSet_le measurable_const (measurable_pi_apply 0)).inter
          (measurableSet_le (measurable_pi_apply 0) measurable_const)
      · simp only [hm, false_implies, and_true]
        exact measurableSet_le measurable_const (measurable_pi_apply 0)
    have h := MoveCov ha hd he had (fun _ => φ) (B := univ) MeasurableSet.univ hS
      fun W hW _ => PlaneBounds hW φ
    exact h.mono fun x hx => hx (mem_univ _)
  · set ψ : ℕ → PlaneTest := fun n => Nat.casesOn n θ fun m => t • (ξ m).1 + θ with hψ
    have hS : MeasurableSet {z : ℕ → ℝ |
        Tendsto (fun n => z (n + 1) - z 0) atTop (𝓝 (t ^ 2 * s))} :=
      measurableSet_tendsto (𝓝 (t ^ 2 * s))
        fun n => (measurable_pi_apply (n + 1)).sub (measurable_pi_apply 0)
    have h := MoveCov ha hd he had ψ hb hS fun W hW hWB => by
      have h1 := (hl W hW (hcover W hWB) θ hθ t).sub_const (greenCov (points W) θ θ)
      rw [add_sub_cancel_right] at h1
      exact h1
    filter_upwards [h] with x hx hB
    have h1 := (hx hB).add_const (greenCov (points (A x)) θ θ)
    exact h1.congr fun n => sub_add_cancel _ _

end IGBlueprint.Lib.N25_3
