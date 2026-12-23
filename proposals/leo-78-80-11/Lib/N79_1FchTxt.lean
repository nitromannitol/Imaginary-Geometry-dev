import IGBlueprint.Lib.N79_1FollowedTransfer

/-!
# Node 79.1, second line: the change of the seeds, for fixed seeds

TEXT CHANGE. `N79_1For.ForeChartStep` and `N79_1For.ForeSeedStep` speak of the rays of the field of the disc from the random points `seedPts (chart p v k) w`.
`N79_1RadialRay.ray` is a version (`Classical.epsilon`) chosen for every start point apart. For a fixed point two versions agree for almost every field. For a random point with
a continuous law the null sets of uncountably many points come together, and nothing is known. So these two statements cannot be proved from the definitions.

`SeedSwapStep` replaces both: the seeds are fixed and the field is a free field of the disc. `N79_1FchTop` proves `ForeRunStep` from it and from parts 1 and 2.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fch

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1FollowedTransfer
open IGBlueprint.Lib.N23_1Fin (AllGen)

/-- **Open part: the change of the seeds.** For almost every free field: a path which follows the rays from the fixed points `Z₁` follows the rays from the fixed points `Z`,
if these are dense. Two rays of the same angle merge. -/
def SeedSwapStep : Prop :=
  ∀ q : ℝ, flowing q → ∀ (s : ℝ) (M : ℂ → ℝ), Harmonic (points dWin) M → ∀ (Z₁ Z : ℕ → ℂ) (Ω : Set ℂ), IsOpen Ω → Ω ⊆ D \ {0} → Ω ⊆ closure (range Z ∩ Ω) →
    ∀ᵐ φ ∂gffLaw dWin M, ∀ W : Angle, AllGen W → ∀ t : ℝ≥0, 0 < t → radialTip W t ∈ Ω → Clause q s (D \ {0}) Z₁ W φ t → Clause q s Ω Z W φ t

end IGBlueprint.Lib.N79_1Fch
