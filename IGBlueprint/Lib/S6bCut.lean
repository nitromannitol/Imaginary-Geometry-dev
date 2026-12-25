import IGBlueprint.Lib.ArcRay

/-! # The pieces of S6b in three groups

Statements only. Each hypothesis of `S6b_of_groups` is the exact type of one theorem to be written. A group
takes the statements of other groups as premises, so no group waits for a proof of another one. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.ArcRay
open IGBlueprint IGBlueprint.Lib

/-- Read in the chart of `Kp α u`, the rest of the arc starts at the point over the tip `α u`.
Used in pieces 4 and 7. -/
def TipLimit : Prop :=
  ∀ (α : ℝ → ℂ) (x y : ℝ → ℂ), Arc α → Access α x y → ∀ u ∈ Ioo (0 : ℝ) 1,
    Tendsto (fun r => N24_3Fin.J (Kp α u) (α r)) (𝓝[>] u) (𝓝 (x u))

theorem S6b_of_groups
    -- group A
    (nearId : NearId)
    (tipLimit : Hulls → TipLimit)
    (transitions : Hulls → Accesses → TipLimit → Transitions)
    (openedArc : Hulls → Accesses → OpenedArc)
    (smallRight : Hulls → TipLimit → OpenedArc → SmallRight)
    -- group B
    (hulls : Hulls)
    (accesses : Hulls → Accesses)
    (smallLeft : Hulls → SmallLeft)
    (clocks : Hulls → Clocks)
    (drive : Hulls → OpenedArc → SmallLeft → SmallRight → NearId → Drive)
    -- group C
    (geometric : Hulls → Geometric)
    (passive : Hulls → Passive)
    (banks : Banks)
    (reading : Reading)
    (lineForm : LineForm) : S6b ∧ S6bLine := by
  have h2 := accesses hulls
  have ht := tipLimit hulls
  have h : S6b := S6b_of_pieces hulls h2 (openedArc hulls h2) (transitions hulls h2 ht) (clocks hulls)
    (smallLeft hulls) (smallRight hulls ht (openedArc hulls h2)) nearId (drive hulls) (geometric hulls)
    (passive hulls) banks reading
  exact ⟨h, S6bLine_of_pieces h lineForm⟩

end IGBlueprint.Lib.ArcRay
