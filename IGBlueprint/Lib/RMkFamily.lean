import IGBlueprint.Lib.RMkResume
import IGBlueprint.Lib.LbMeanD
import IGBlueprint.Lib.NmFin
import IGBlueprint.Lib.GapContraction

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

/-! # Node 20.0: the closed conjuncts

* `radial_family`: the fourth conjunct of n20_0 (law, uniqueness, strong solutions, Markov
  property and validity of the one-force radial law).
* `n20_0_head`: the first four conjuncts of n20_0. The plane conjuncts remain. -/

namespace IGBlueprint.Lib.RMk

open IGBlueprint

/-- **The radial conjunct of n20_0.** -/
theorem radial_family (q ρ μ : ℝ) (hq : 0 < q) (hr : -2 < ρ) :
    ∀ w x, x ∈ Icc (0 : ℝ) fullTurn →
      let a := CircleWord.one w (w+x) ρ
      (∃! ν, RadialLaw q μ a ν) ∧ RadialStrong q μ a ∧ RadialMarkov q μ a ∧
      ∀ᵐ r ∂radial q μ a, r.life = ⊤ ∧ r.valid := by
  intro w x hx
  have hx' : x ∈ Icc 0 (2 * π) := by simpa [fullTurn] using hx
  exact ⟨OneUnique.existsUnique_radialLaw hr hx', OneStrong.radialStrong_one hr hx',
    radialMarkov_one hq hr hx', ChartInst.ae_valid_radial hq hr hx'⟩

/-- **The first four conjuncts of n20_0.** -/
theorem n20_0_head (q ρ μ : ℝ) (hq : 0 < q) (hr : -2 < ρ) :
    GapContraction q ρ μ ∧ Nonmerger μ ∧ LevelBounds q ρ μ ∧
    (∀ w x, x ∈ Icc (0 : ℝ) fullTurn →
      let a := CircleWord.one w (w+x) ρ
      (∃! ν, RadialLaw q μ a ν) ∧ RadialStrong q μ a ∧ RadialMarkov q μ a ∧
      ∀ᵐ r ∂radial q μ a, r.life = ⊤ ∧ r.valid) :=
  ⟨GapContraction.gapContraction q ρ μ hr.le, NmFin.nonmerger μ, LbFin.levelBounds hq hr,
    radial_family q ρ μ hq hr⟩

end IGBlueprint.Lib.RMk
