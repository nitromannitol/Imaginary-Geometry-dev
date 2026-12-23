import IGBlueprint.Lib.N27_1Bridge
import IGBlueprint.Lib.N25_1Locality
import IGBlueprint.Lib.N27_1_FitSuccess
import IGBlueprint.Lib.N27_1_ReceiverEvent

/-! 27.1: the success probability of a patch is a measurable reader. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical ProbabilityTheory

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric


theorem PatchProbability {Ω G Y : Type} [MeasurableSpace Ω] [MeasurableSpace G] [MeasurableSpace Y]
    [Nonempty Y] {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → G}
    {Γ : Ω → ℕ → Y} {K : Kernel G (ℕ → Y)} [IsMarkovKernel K] (hG : Given P F Γ K)
    (hind : ∀ᵐ g ∂P.map F, iIndepFun (fun i (z : ℕ → Y) => z i) (K g))
    {jf : Y → ℕ → ℕ} (hjf : ∀ n, Measurable fun r => jf r n) (hj0 : ∀ r n, jf r n ≠ 0)
    {A : ℕ → Set (Y × Y)} (hA : ∀ n, MeasurableSet (A n))
    {X : Type} [MeasurableSpace X] [Nonempty X]
    {M : Kernel (G × Y) X} [IsMarkovKernel M] {E : Ω → X}
    (hm : Given P (fun ω => (F ω, Γ ω 0)) E M)
    {D : Set (G × Y)} (hd : MeasurableSet D)
    {C : Set ((G × Y) × X)} (hc : MeasurableSet C)
    (n : ℕ)
    (he : ∀ᵐ ω ∂P, (F ω, Γ ω 0) ∈ D →
      ((Γ ω 0, Γ ω (jf (Γ ω 0) n)) ∈ A n ↔ ((F ω, Γ ω 0), E ω) ∈ C)) :
    ∀ᵐ ω ∂P, (F ω, Γ ω 0) ∈ D →
      K (F ω) {w | (Γ ω 0, w (jf (Γ ω 0) n)) ∈ A n} =
      M (F ω, Γ ω 0) (Prod.mk (F ω, Γ ω 0) ⁻¹' C) := by
  refine FitSuccess hG hind hjf hj0 hA n hd (ReceiverEvent hm hc).1 fun B hB hBD => ?_
  refine (measure_congr (Filter.eventuallyEq_set.2 ?_)).trans ((ReceiverEvent hm hc).2 B hB)
  filter_upwards [he] with ω h
  exact and_congr_right fun hb => h (hBD hb)

end IGBlueprint.Lib.N27_1
