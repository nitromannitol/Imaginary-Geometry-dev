import IGBlueprint.Fields

/-! The pull-back of a field depends on the map only through its values on the window. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.PullAddCongr

variable {U V : Window}

/-- `pullAdd` depends on the map only through its values on the window. -/
theorem pullAdd_congr {f f' : ℂ → ℂ} (hff : EqOn f f' (points V)) (g : ℂ → ℝ) (h : Fld U) :
    pullAdd V f g h = pullAdd V f' g h := by
  have hd : ∀ z ∈ points V, deriv f z = deriv f' z := fun z hz =>
    (hff.eventuallyEq_of_mem (V.isOpen.mem_nhds hz)).deriv_eq
  have hi : f '' points V = f' '' points V := image_congr hff
  have : (PullAdd f g h : Fld V → Prop) = PullAdd f' g h := by
    funext k
    unfold PullAdd
    refine propext (forall_congr' fun φ => exists_congr fun ψ => ?_)
    rw [hi]
    refine and_congr_right fun _ => and_congr_left fun _ => forall₂_congr fun z hz => ?_
    rw [hff hz, hd z hz]
  unfold pullAdd
  rw [this]

end IGBlueprint.Lib.PullAddCongr
