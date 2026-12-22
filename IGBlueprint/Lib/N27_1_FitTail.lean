import IGBlueprint.Lib.N27_1_FitSuccess
import IGBlueprint.Lib.N27_1CollarRef

/-! 27.1: the eventual form of the trial probability identity. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem FitTail {Ω G Y : Type} [MeasurableSpace Ω] [MeasurableSpace G] [MeasurableSpace Y]
    [Nonempty Y] {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → G}
    {Γ : Ω → ℕ → Y} {K : Kernel G (ℕ → Y)} [IsMarkovKernel K] (hG : Given P F Γ K)
    (hind : ∀ᵐ g ∂P.map F, iIndepFun (fun i (z : ℕ → Y) => z i) (K g))
    {jf : Y → ℕ → ℕ} (hjf : ∀ n, Measurable fun r => jf r n) (hj0 : ∀ r n, jf r n ≠ 0)
    {A : ℕ → Set (Y × Y)} (hA : ∀ n, MeasurableSet (A n))
    {D : ℕ → Set (G × Y)} (hd : ∀ n, MeasurableSet (D n))
    {g : ℕ → G × Y → ℝ≥0∞} (hg : ∀ n, Measurable (g n))
    (ht : ∀ n, ∀ B, MeasurableSet B → B ⊆ D n →
      P ((fun ω => (F ω, Γ ω 0)) ⁻¹' B ∩ {ω | (Γ ω 0, Γ ω (jf (Γ ω 0) n)) ∈ A n}) =
      ∫⁻ ω in (fun ω => (F ω, Γ ω 0)) ⁻¹' B, g n (F ω, Γ ω 0) ∂P)
    {E : Set Ω} {v : Ω → ℕ → ℝ≥0∞}
    (he : ∀ᵐ ω ∂P, ω ∈ E → ∀ᶠ n in atTop,
      (F ω, Γ ω 0) ∈ D n ∧ g n (F ω, Γ ω 0) = v ω n) :
    ∀ᵐ ω ∂P, ω ∈ E → ∀ᶠ n in atTop,
      K (F ω) {w | (Γ ω 0, w (jf (Γ ω 0) n)) ∈ A n} = v ω n := by

  have h : ∀ n, ∀ᵐ ω ∂P, (F ω, Γ ω 0) ∈ D n →
      K (F ω) {w | (Γ ω 0, w (jf (Γ ω 0) n)) ∈ A n} = g n (F ω, Γ ω 0) := fun n =>
    FitSuccess hG hind hjf hj0 hA n (hd n) (hg n) (ht n)
  filter_upwards [ae_all_iff.2 h, he] with ω h1 h2 hE
  filter_upwards [h2 hE] with n h3
  exact (h1 n h3.1).trans h3.2

end IGBlueprint.Lib.N27_1
