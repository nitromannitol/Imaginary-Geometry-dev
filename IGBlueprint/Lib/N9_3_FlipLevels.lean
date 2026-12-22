import IGBlueprint.Lib.N7_3
import IGBlueprint.Lib.N7_2Algebra
import IGBlueprint.Lib.N9_3_WallLevels

set_option autoImplicit false

/-! 9.3/35. The flipped wall keeps the bound. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3
open IGBlueprint IGBlueprint.Lib

theorem FlipLevels {u : Wall} (hu : u.valid) {n : ℕ} {B : ℝ} (hl : u.steps.length ≤ n)
    (hb : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), |u.val r| ≤ B) :
    u.flip.bounded n B := by
  obtain ⟨htop, _, hprior⟩ := WallLevels hu hb
  have hrev := N7_2Algebra.Wall.valid_reverse hu
  refine ⟨le_trans (le_of_eq (by simp [Wall.flip, Wall.change, Wall.reverse])) hl, fun r _ => ?_⟩
  have e : u.flip.val r = -(u.reverse.val r) :=
    N7_2Algebra.Wall.val_change_eq hrev (fun x => -x) r
  rw [e, abs_neg]
  rcases val_at_max hrev r with h | ⟨i, _, e2⟩
  · rw [N7_2Algebra.Wall.val_of_lt_pos h]
    exact htop
  · rw [e2, (N7_2Algebra.Wall.val_reverse_pos hu i).1]
    exact hprior _

end IGBlueprint.Lib.N9_3
