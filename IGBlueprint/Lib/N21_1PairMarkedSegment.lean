import IGBlueprint.Lib.N21_1PairSegment
import IGBlueprint.Lib.N21_1PairMarkedPositiveWidth

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped Real NNReal

namespace IGBlueprint.Lib.N21_1Pair

/-- Construct all the countably many subdivision paths on the same
filtered Brownian experiment with a common lower initial width. -/
theorem exists_marked_subdivision {Ω : Type} {ι : Type*} [Fintype ι] [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {q μ l r m : ℝ} (hq : 0 < q) (hl : -2 < l) (hr : -2 < r) (hm : 0 < m)
    {z₀ z₁ : Ω → MarkedPairState ι} (hzm₀ : Measurable[F 0] z₀) (hzm₁ : Measurable[F 0] z₁)
    (hz₀ : ∀ ω, 0 ≤ (z₀ ω).1 ∧ 0 ≤ (z₀ ω).2.1) (hz₁ : ∀ ω, 0 ≤ (z₁ ω).1 ∧ 0 ≤ (z₁ ω).2.1)
    (hw₀ : ∀ ω, m ≤ (z₀ ω).1+(z₀ ω).2.1) (hw₁ : ∀ ω, m ≤ (z₁ ω).1+(z₁ ω).2.1)
    (hnull : ∀ A : Set Ω, MeasurableSet A → P A = 0 → MeasurableSet[F 0] A)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredBrownianReal F B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hB₀ : ∀ ω, B 0 ω = 0)
    {R : ℝ → ℝ} (dr : MarkedPairDrifts ι) (hR : LipschitzWith 51 R) (hRb : ∀ x, |R x| ≤ 5)
    (hRpos : ∀ x > 0, 1/x ≤ 2/x+R x) (T : ℝ≥0) (N : ℕ → ℕ) :
    ∃ U : ∀ n j, IterPaths F (fun ω => subdivisionState (N n) j (z₀ ω) (z₁ ω)),
    ∀ᵐ ω ∂P, ∀ n j, MarkedPairPath q μ l r R dr (B · ω) ((U n j).1 · ω) T := by
  have hExists (n j : ℕ) := exists_marked_positive_width (μ := μ) (l := l) (r := r) hq hl hr hm
    (z := fun ω => subdivisionState (N n) j (z₀ ω) (z₁ ω))
    (by
      let θ : ℝ := min ((j:ℝ)/(N n:ℝ)) 1
      change Measurable[F 0] (fun ω => (1-θ) • z₀ ω+θ • z₁ ω)
      have hc : Continuous (fun p : MarkedPairState ι × MarkedPairState ι => (1-θ) • p.1+θ • p.2) := by fun_prop
      exact hc.measurable.comp (hzm₀.prodMk hzm₁))
    (fun ω => ⟨(subdivisionState_nonneg_width (hz₀ ω) (hz₁ ω) (hw₀ ω) (hw₁ ω)).1,
      (subdivisionState_nonneg_width (hz₀ ω) (hz₁ ω) (hw₀ ω) (hw₁ ω)).2.1⟩)
    (fun ω => (subdivisionState_nonneg_width (hz₀ ω) (hz₁ ω) (hw₀ ω) (hw₁ ω)).2.2)
    hnull hB hBc hB₀ dr hR hRb hRpos T
  choose U hU using hExists
  exact ⟨U,ae_all_iff.2 fun n => ae_all_iff.2 fun j => hU n j⟩

end IGBlueprint.Lib.N21_1Pair
