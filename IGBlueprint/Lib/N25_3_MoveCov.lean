import IGBlueprint.Lib.N30_2EnergyDistribution
import IGBlueprint.Lib.N30_2CompletedMultiplier
import IGBlueprint.Lib.N25_1Positive
import IGBlueprint.Lib.N25_1GermLimit

/-! 25.3: transfer a countable covariance property between two copies of the window law. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical RealInnerProductSpace
namespace IGBlueprint.Lib.N25_3
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
open LQGMetric.MarkovGermVer LQGMetric.Blueprint
open N22_1 N30_2CompletedMultiplier N30_2EnergyDistribution

theorem MoveCov {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Ω₀ : Type} [MeasurableSpace Ω₀] {Q : Measure Ω₀}
    {A : Ω → Window} (ha : Measurable A) {D : Ω₀ → Window} (hd : AEMeasurable D Q)
    (he : P.map A = Q.map D) (had : ∀ᵐ x ∂Q, ZBAdmissible (D x))
    (φ : ℕ → PlaneTest) {B : Set Window} (hb : MeasurableSet B)
    {S : Set (ℕ → ℝ)} (hs : MeasurableSet S)
    (ht : ∀ W : Window, ZBAdmissible W → W ∈ B →
      (fun n => greenCov (points W) (φ n) (φ n)) ∈ S) :
    ∀ᵐ x ∂P, A x ∈ B → (fun n => greenCov (points (A x)) (φ n) (φ n)) ∈ S := by
  have hv : ∀ n, AEMeasurable (fun W : Window => greenCov (points W) (φ n) (φ n)) (P.map A) :=
    fun n => N25_1.aemeasurable_greenCov_window (U := ⊤)
      (Eventually.of_forall fun _ => le_top) (φ n)
  set v : ℕ → Window → ℝ := fun n => (hv n).mk _ with hvdef
  have hall : ∀ᵐ W ∂(P.map A), ∀ n, greenCov (points W) (φ n) (φ n) = v n W :=
    ae_all_iff.2 fun n => (hv n).ae_eq_mk
  have hQ : ∀ᵐ x ∂Q, ∀ n, greenCov (points (D x)) (φ n) (φ n) = v n (D x) :=
    ae_of_ae_map hd (he ▸ hall)
  set T : Set Window := Bᶜ ∪ (fun W n => v n W) ⁻¹' S with hT
  have hTm : MeasurableSet T :=
    hb.compl.union ((measurable_pi_iff.2 fun n => (hv n).measurable_mk) hs)
  have hQT : ∀ᵐ x ∂Q, D x ∈ T := by
    filter_upwards [hQ, had] with x h1 h2
    by_cases hB : D x ∈ B
    · refine Or.inr ?_
      have h3 := ht (D x) h2 hB
      rw [funext h1] at h3
      exact h3
    · exact Or.inl hB
  have hPT : ∀ᵐ W ∂(P.map A), W ∈ T := by
    rw [he]
    exact (ae_map_iff hd hTm).2 hQT
  filter_upwards [ae_of_ae_map ha.aemeasurable hPT, ae_of_ae_map ha.aemeasurable hall]
    with x h1 h2 hB
  rcases h1 with h1 | h1
  · exact absurd hB h1
  · rw [funext h2]
    exact h1

end IGBlueprint.Lib.N25_3
