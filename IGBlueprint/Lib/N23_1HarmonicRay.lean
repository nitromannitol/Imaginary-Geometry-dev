import IGBlueprint.Lib.N23_1HarmonicRestart
import IGBlueprint.Lib.N23_1SeedAvoid

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint

/-- All rational cuts satisfy the angular nullity in the actual
exterior chart, simultaneously. -/
theorem ae_rayLaw_harmonicAvoid {p : Seed} (hp : p.good) (hq : p.q < 4) :
    ∀ᵐ a ∂p.rayLaw, ∀ s : ℚ, ∀ᵐ θ ∂volume.restrict (Icc (0 : ℝ) fullTurn),
      ∀ t : ℝ≥0, pt (a.η ((s : ℝ)+t)) ≠ a.inv s (cpt θ) :=
  ae_all_iff.2 fun s => ae_plane_harmonicAvoid ⟨hp.1,hq⟩ hp.2 (N24_5.planeLaw_rayLaw hp)
    (ae_nonzero_rayLaw hp) s

end IGBlueprint.Lib.N23_1
