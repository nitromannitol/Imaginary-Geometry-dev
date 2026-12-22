import IGBlueprint.Lib.N27_1_FitUniqueness
import IGBlueprint.Lib.N27_1Bridge
import IGBlueprint.Lib.N27_1CollarRef

/-! 27.1: the trial probability equals any density which computes it on a set. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem FitSuccess {Ω G Y : Type} [MeasurableSpace Ω] [MeasurableSpace G] [MeasurableSpace Y]
    [Nonempty Y] {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → G}
    {Γ : Ω → ℕ → Y} {K : Kernel G (ℕ → Y)} [IsMarkovKernel K] (hG : Given P F Γ K)
    (hind : ∀ᵐ g ∂P.map F, iIndepFun (fun i (z : ℕ → Y) => z i) (K g))
    {jf : Y → ℕ → ℕ} (hjf : ∀ n, Measurable fun r => jf r n) (hj0 : ∀ r n, jf r n ≠ 0)
    {A : ℕ → Set (Y × Y)} (hA : ∀ n, MeasurableSet (A n))
    (n : ℕ) {D : Set (G × Y)} (hd : MeasurableSet D)
    {g : G × Y → ℝ≥0∞} (hg : Measurable g)
    (ht : ∀ B, MeasurableSet B → B ⊆ D →
      P ((fun ω => (F ω, Γ ω 0)) ⁻¹' B ∩ {ω | (Γ ω 0, Γ ω (jf (Γ ω 0) n)) ∈ A n}) =
      ∫⁻ ω in (fun ω => (F ω, Γ ω 0)) ⁻¹' B, g (F ω, Γ ω 0) ∂P) :
    ∀ᵐ ω ∂P, (F ω, Γ ω 0) ∈ D →
      K (F ω) {w | (Γ ω 0, w (jf (Γ ω 0) n)) ∈ A n} = g (F ω, Γ ω 0) := by

  have hx : AEMeasurable (fun ω => (F ω, Γ ω 0)) P :=
    hG.1.prodMk ((measurable_pi_apply 0).comp_aemeasurable hG.2.1)
  refine FitUniqueness hx hd (f := fun q => K q.1 {w | (q.2, w (jf q.2 n)) ∈ A n}) (g := g)
    (measurable_trialProb K hjf hA n) hg (fun B hB hBD => ?_)
  rw [setLIntegral_trialProb_eq hG hind hjf hj0 hA hB n]
  exact ht B hB hBD

end IGBlueprint.Lib.N27_1
