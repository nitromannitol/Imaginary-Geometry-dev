import IGBlueprint.Lib.N42_1ForwardGeometry
import IGBlueprint.Lib.N42_1Angle
import IGBlueprint.OutwardAssertions

/-! An automatic connector uses the actual unvisited ray. The opening
reading is at most -2, while every exposed old bank has reading at
least `avoid k`, strictly greater than -2 for a flowing parameter. -/

set_option autoImplicit false
noncomputable section

open Set
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N42_1ForwardFresh

open N42_1ForwardGeometry N42_1Angle

/-- The open connector before its first forward vertex avoids the whole
old physical trace. This includes old original boundary intervals. -/
theorem connector_open_fresh {k : ℝ} (hk : flowing k) {b : Steps} {u : BoundaryPlan}
    {c : Outward} {i : BoundaryTurn} (hi : i∈u) (hc : c.heights k b u)
    (hw : c.state.w.ordered) (hn : ¬(c.state.turn k i.θ).ready)
    {x : ℝ} (hx : x∈(Outward.forward (c.state.turn k i.θ) i.atTie).ray)
    (hL : ENNReal.ofReal |x| < Outward.lengthToVertex (c.state.turn k i.θ)
      (Outward.forward (c.state.turn k i.θ) i.atTie)) :
    c.state.chart (realPt x) ∉ c.state.past.trace := by
  let w := c.state.turn k i.θ
  let s := Outward.forward w i.atTie
  have hordered : w.ordered := turn_ordered hw _
  have hbad : w.cum s 0≤ -2 := selected_bad_side hordered hn i.atTie
  have hsite : x∉w.sites s := by
    intro h
    have hm : ENNReal.ofReal |x|∈((ENNReal.ofReal ∘ abs) '' (w.sites s ∩ s.ray)) := ⟨x,⟨h,hx⟩,rfl⟩
    exact (not_lt_of_ge (sInf_le hm)) hL
  have hcum := cum_constant_before_vertex hordered s (abs_nonneg _) hL
  intro htr
  have hp := hc.2 i hi s x hx hsite htr
  change avoid k≤w.cum s |x| at hp
  rw [hcum] at hp
  unfold avoid at hp
  linarith [hk.1]

/-- The first forward vertex, when it exists, has positive distance.
Consequently any unused finite connector must traverse a nontrivial
interval to its actual first vertex. -/
theorem length_positive {w : Word} (hw : w.ordered) (s : Side) :
    0<Outward.lengthToVertex w s := by
  by_cases he : (w.sites s∩s.ray).Nonempty
  · obtain ⟨x,hx,hL,hpos,_⟩ := nearest_vertex hw s he
    unfold Outward.lengthToVertex
    rw [hL]
    exact ENNReal.ofReal_pos.2 hpos
  · have htop := (distance_top_iff hw s).2 (not_nonempty_iff_eq_empty.mp he)
    unfold Outward.lengthToVertex
    rw [htop]
    exact bot_lt_top

end IGBlueprint.Lib.N42_1ForwardFresh

#print axioms IGBlueprint.Lib.N42_1ForwardFresh.connector_open_fresh
#print axioms IGBlueprint.Lib.N42_1ForwardFresh.length_positive
