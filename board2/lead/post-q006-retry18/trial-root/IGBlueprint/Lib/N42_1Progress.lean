import IGBlueprint.Lib.N42_1Result
import IGBlueprint.Lib.N42_1MarkOrigin
import IGBlueprint.Lib.N42_1NaturalEnd
import IGBlueprint.Lib.N42_1ForwardGeometry

/-! An automatic finite connector to its actual first vertex strictly
decreases the rank on remaining instructions and unvisited original
boundary changes. Finite natural flow ends must take such a connector
unless the instruction was used. -/

set_option autoImplicit false
noncomputable section

open Set
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1Progress

open N42_1Result N42_1MarkOrigin N42_1RayProfile N42_1ForwardGeometry

/-- A finite unused connector reaches a previously untouched original
mark. The exact nearest-force label supplies that same physical point. -/
theorem connector_decreases {k : ℝ} (hk : flowing k) {b : Steps} {u : BoundaryPlan}
    {c d : Outward} {i : BoundaryTurn} (hi : i∈u) (hheight : c.heights k b u)
    (hc : N42_1RayProfile.Profile c.state.toCursor) (hm : MarkOrigin b c.state.toCursor)
    (hw : c.state.w.ordered) (hn : ¬(c.state.turn k i.θ).ready)
    (hfin : Outward.lengthToVertex (c.state.turn k i.θ) (Outward.forward (c.state.turn k i.θ) i.atTie)≠⊤)
    (hindex : c.index≤d.index)
    (htrace : d.state.past.trace=c.state.past.trace∪(c.state.chart∘realPt) ''
      uIcc 0 ((Outward.forward (c.state.turn k i.θ) i.atTie).sign*
        (Outward.lengthToVertex (c.state.turn k i.θ) (Outward.forward (c.state.turn k i.θ) i.atTie)).toReal)) :
    rank b u d<rank b u c := by
  let w := c.state.turn k i.θ
  let s := Outward.forward w i.atTie
  let L := Outward.lengthToVertex w s
  have hord : w.ordered := N42_1Angle.turn_ordered hw _
  have hnE : (w.sites s∩s.ray).Nonempty := by
    by_contra h
    exact hfin ((distance_top_iff hord s).2 (not_nonempty_iff_eq_empty.mp h))
  obtain ⟨x,hx,hL,hxpos,_⟩ := nearest_vertex hord s hnE
  have hxM : x∈w.marks := by
    obtain ⟨a,ha⟩ := hx.1
    exact (N61_1.entry_props hord ha).1
  have hFresh := N42_1RayProfile.selected_ray_fresh hk hi hheight hc hw hn x hx.2
  obtain ⟨y,hy,hxy⟩ := turn_origin hm k i.θ x hxM hFresh
  have hxy' : x=s.sign*L.toReal := by
    change L=ENNReal.ofReal |x| at hL
    rw [hL,ENNReal.toReal_ofReal (abs_nonneg _)]
    have hsgn : 0<s.sign*x := hx.2
    cases s with
    | left =>
      have hneg : x<0 := by simpa [Side.sign] using hsgn
      simp [Side.sign,abs_of_neg hneg]
    | right =>
      have hpos : 0<x := by simpa [Side.sign] using hsgn
      simp [Side.sign,abs_of_pos hpos]
  have hyfree : realPt y∉c.state.past.trace := hxy ▸ hFresh
  have hynew : realPt y∈d.state.past.trace := by
    rw [htrace]
    apply Or.inr
    refine ⟨x,?_,hxy⟩
    rw [hxy']
    exact right_mem_uIcc
  exact rank_lt_of_vertex hindex (by rw [htrace];exact subset_union_left) hy hyfree hynew

/-- An unused finite natural end retains the same instruction and is
unready at its retained angle, so the next non-ended step is a connector. -/
theorem natural_next_connector {k : ℝ} {u : BoundaryPlan} {d : Outward} {i : BoundaryTurn}
    {a : Stage} {w : Word} {β : ℝ≥0 → ℝ} (hf : a.toDrive.frozen w)
    (hp : InteractingSLE.IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W
      (fun j=>a.toDrive.left w j) (fun j=>a.toDrive.right w j) β a.life)
    {T : ℝ≥0} (hT : 0<T) (hTl : (T:ℝ≥0∞)=a.life)
    (hdw : d.state.w=a.reword w T) (hl : d.state.last=i.θ)
    (hindex : u[d.index]?=some i) (hended : ¬d.ended u) :
    Outward.step k u d=d.goAlong k i := by
  have hn := N42_1NaturalEnd.not_runs_after_natural_end hf hp hT hTl hdw
  rw [hl] at hn
  simp [Outward.step,hended,hindex,hn]

end IGBlueprint.Lib.N42_1Progress

#print axioms IGBlueprint.Lib.N42_1Progress.connector_decreases
#print axioms IGBlueprint.Lib.N42_1Progress.natural_next_connector
