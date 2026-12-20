import IGBlueprint.Lib.N20_0GapRestart

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N20_0

open OneRad

/-- A good one-force gap path is a solution with the negative sign convention
for the Brownian motion in the integrated gap equation. -/
theorem gapEq_of_goodGap {q ρ μ x : ℝ} {B X : Angle}
    (h : GoodGap q ρ μ x B X) (hB₀ : B 0 = 0) : GapEq q ρ μ (fun u => -B u) X := by
  have h₀ : X 0 = x := by simpa [hB₀, cotInt_zero] using h.2.2.2 0
  refine ⟨h.1, h.2.1 0, fun t => ⟨h.2.1 t, h.2.2.1 t, ?_⟩⟩
  rw [h₀, h.2.2.2 t]
  ring

/-- The exterior-sign gap equation recovers the actual one-force gap equation. -/
theorem goodGap_of_gapEq {q ρ μ : ℝ} {B X : Angle}
    (h : GapEq q ρ μ (fun u => -B u) X) : GoodGap q ρ μ (X 0) B X := by
  refine ⟨h.1, fun t => (h.2.2 t).1, fun t => (h.2.2 t).2.1, fun t => ?_⟩
  rw [(h.2.2 t).2.2]
  ring

/-- From the countable family of integrated equations at the negative integer
cuts, the stationary gap satisfies the same equation at every real cut
simultaneously. Both endpoint occupation conditions survive the shift. -/
theorem ae_entranceGap_allCuts {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) {B : ℝ → Ω → ℝ}
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous (fun t => B t ω))
    (hB : ∀ n, IsBrownianReal (entranceIncrement B n) P) :
    ∀ᵐ ω ∂P, ∀ s : ℝ, GoodGap q ρ μ (entranceGap q ρ μ B ω s) (fun u => entranceFuture B s u ω)
      (fun u : ℝ≥0 => entranceGap q ρ μ B ω (s + u)) := by
  have h : ∀ᵐ ω ∂P, ∀ n : ℕ, GoodGap q ρ μ (entranceGap q ρ μ B ω (-(n : ℝ)))
      (fun u => entranceFuture B (-(n : ℝ)) u ω) (fun u : ℝ≥0 => entranceGap q ρ μ B ω (-(n : ℝ) + u)) :=
    ae_all_iff.2 fun n => ae_entranceGap_goodFrom hq hρ hBm hBc hB (-(n : ℝ))
  filter_upwards [h] with ω hω s
  obtain ⟨n, hn⟩ := exists_nat_ge (-s)
  let u := (s + (n : ℝ)).toNNReal
  have hu : (u : ℝ) = s + n := Real.coe_toNNReal _ (by linarith)
  have hnu : -(n : ℝ) + (u : ℝ) = s := by rw [hu]; ring
  have h₀ : entranceFuture B (-(n : ℝ)) 0 ω = 0 := by simp [entranceFuture]
  have he := gapEq_shift (gapEq_of_goodGap (hω n) h₀) u
  have heB : (fun v : ℝ≥0 => -entranceFuture B (-(n : ℝ)) (u + v) ω - -entranceFuture B (-(n : ℝ)) u ω) =
      fun v => -entranceFuture B s v ω := by
    funext v
    simp only [entranceFuture, NNReal.coe_add, ← add_assoc, hnu]
    ring
  have heX : (fun v : ℝ≥0 => entranceGap q ρ μ B ω (-(n : ℝ) + (↑(u + v) : ℝ))) =
      fun v : ℝ≥0 => entranceGap q ρ μ B ω (s + v) := by
    funext v
    simp only [NNReal.coe_add, ← add_assoc, hnu]
  rw [heB, heX] at he
  simpa only [NNReal.coe_zero, add_zero] using goodGap_of_gapEq he

end IGBlueprint.Lib.N20_0
