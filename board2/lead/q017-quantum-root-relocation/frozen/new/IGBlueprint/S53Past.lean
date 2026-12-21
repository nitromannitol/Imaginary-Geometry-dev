import IGBlueprint.ConeBlocks

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def ConeVisits.thinAt {p : Seed} {Ω : Type} (d : ConeVisits p Ω)
    (K : ℝ) (x : Ω) (i : ℕ) (n : ℤ) : ThinCut :=
  ⟨K,p,d.liftField x n,d.logarithm i (d.chosen x i+n)⟩

def filledCone (K : ℝ) (p : Seed) (z : SeedList) :=
  let d := lowVisits K p z
  let P := wpField p.r
  d.admissible P ∧ d.tested P ∧ (∀ i, d.freshDomain P i) ∧
  ∀ᵐ h ∂P, (d.path h).areaRegular ∧
    ∀ n : ℤ,
      let g := d.liftField h n
      let Y := lowInterpolation K p g
      let X := lowStrip K p g
      interpolates K p g Y ∧ Y.map expPacked = d.path h ∧
      (∃ T, (d.path h).collapse univ (pt 0) (X.map expPacked) T) ∧
      ∀ i, h ∈ d.visited i →
        let c := d.thinAt K h i n
        c.valid ∧ c.passed = d.past h i ∧ c.U = d.target h i ∧
        ∀ j : ℤ, d.logarithm i j ∈ sectorInterior p c.d ↔ j = d.chosen h i+n

/-- 53.1. Read the whole marked past in accumulated spherical
area with the exterior field and relative integer labels. The
orthogonal remainder is retained in each compact projection test. -/
theorem n53_1 (K : ℝ) (p : Seed) (z : SeedList) (hK : narrow K)
    (hp : p.sector K) (hz : DenseRange z) (h0 : ∀ i, z i ≠ 0) :
    filledCone K p z := by
  sorry

end IGBlueprint
