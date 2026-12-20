import IGBlueprint.PlaneGrowth
import IGBlueprint.Lib.N20_0Plane
import IGBlueprint.Lib.N20_2Exact
import IGBlueprint.Lib.N20_2Late
import IGBlueprint.Lib.N20_0UnboundedStop
import IGBlueprint.Lib.N20_1RadialConvergence
import IGBlueprint.Lib.RMkFamily

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def PlaneRay.radiusEstimate (a : PlaneRay) :=
  ∀ t : ℝ,
    (∀ z : ℂ, pt z ∉ a.domain t → ‖z‖ ≤ 4 * Real.exp t) ∧
    (∀ z ∈ closure D, z ≠ 0 →
      ‖value (a.inv t (pt z)) - (Real.exp t : ℂ)/z‖ ≤ 5 * Real.exp t)

/-- 20.0. The one-force construction. Gap equations have the same
noise sign as the gap in §20, opposite the sign used for the driver in
§21. The entrance restarts with reversed angular drift. -/
theorem n20_0 (q ρ μ : ℝ) (hq : 0 < q) (hr : -2 < ρ) :
    GapContraction q ρ μ ∧ Nonmerger μ ∧ LevelBounds q ρ μ ∧
    (∀ w x, x ∈ Icc (0 : ℝ) fullTurn →
      let a := CircleWord.one w (w+x) ρ
      (∃! ν, RadialLaw q μ a ν) ∧ RadialStrong q μ a ∧ RadialMarkov q μ a ∧
      ∀ᵐ r ∂radial q μ a, r.life = ⊤ ∧ r.valid) ∧
    (∃! P, PlaneLaw q ρ μ P) ∧
    (∀ᵐ a ∂wpLaw q ρ μ, a.radiusEstimate) ∧
    ∀ τ, RecordStop (wpLaw q ρ μ) PlaneRay.past τ → PlaneRestart q ρ μ (wpLaw q ρ μ) τ := by
  obtain ⟨hg, hn, hl, hradial⟩ := Lib.RMk.n20_0_head q ρ μ hq hr
  exact ⟨hg, hn, hl, hradial, Lib.N20_0.existsUnique_planeLaw hq hr,
    Lib.N20_0.ae_radius_of_planeLaw (Lib.N20_0.exists_planeLaw hq hr),
    fun τ hτ => Lib.N20_0.wpLaw_restart hq hr hτ⟩

/-- 20.1. Both convergence statements are assertions on the original
noncompact capacity clocks. -/
theorem n20_1 (q ρ μ : ℝ) (hq : 0 < q) (hr : -2 < ρ) :
    (∀ w x, x ∈ Icc (0 : ℝ) fullTurn → ∀ᵐ r ∂OneRadial q ρ μ w x,
      Tendsto r.tip atTop (𝓝 0) ∧
        (ρ < avoid q → ∃ t, IsCompact (closure (r.dom t)) ∧ closure (r.dom t) ⊆ D)) ∧
    ∀ᵐ a ∂wpLaw q ρ μ, Tendsto (pt ∘ a.η) atTop (𝓝 pole) := by
  exact Lib.N20_1.n20_1_from_planeLaw q ρ μ hq hr (Lib.N20_0.exists_planeLaw hq hr)

/-- 20.2. The three neighborhoods can be intersected. -/
theorem n20_2 (q ρ μ w : ℝ) (hq : 0 < q) (hr : -2 < ρ) :
    ∀ᵐ r ∂OneRadial q ρ μ w π, ∃ N ∈ 𝓝 (cis (w+π)),
      (∀ᶠ t in atTop, r.tip t ∉ N) ∧
      (avoid q ≤ ρ → Disjoint N (range r.tip)) ∧
      (ρ < avoid q → ∃ t, Disjoint N (closure (r.dom t))) := by
  exact Lib.N20_2.n20_2_of_rightLanding q ρ μ w hq hr (Lib.N20_2.rightLanding hq hr)

end IGBlueprint
