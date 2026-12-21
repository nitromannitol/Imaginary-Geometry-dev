import IGBlueprint.Lib.N42_1Spec
import IGBlueprint.Lib.N5_3
import IGBlueprint.Lib.N42_1ConnectorRead
import IGBlueprint.Lib.N42_1Angle
import IGBlueprint.Lib.N42_1HeightInvariant
import IGBlueprint.Outward

/-! Unmarked outward reads extend to all cumulative radii by their
one-sided finite-word values. A finite set of physical vertices may be
excluded when obtaining the initial strict pinning bound. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N42_1GenericReading

/-- A strict lower bound off a finite set of radii extends to every
nonnegative outward cumulative. -/
theorem cum_gt_of_generic {w : Word} (s : Side) {a : ℝ} {B : Set ℝ} (hB : B.Finite)
    (h : ∀ r>0, r∉B → a<w.cum s r) (r : ℝ) (hr : 0≤r) : a<w.cum s r := by
  have hcl : IsClosed (B \ {r}) := hB.diff.isClosed
  have hn : r ∈ (B \ {r})ᶜ := by simp
  have hev : ∀ᶠ x in 𝓝[>] r, x ∉ B \ {r} := nhdsWithin_le_nhds (hcl.isOpen_compl.mem_nhds hn)
  have hlt : ∀ᶠ x : ℝ in 𝓝[>] r, r<x := self_mem_nhdsWithin
  obtain ⟨x,he,hx,hxx⟩ := (N5_3.eventually_cum w s r).and (hev.and hlt) |>.exists
  have hxB : x∉B := fun hb => hx ⟨hb,ne_of_gt hxx⟩
  rw [←he]
  exact h x (lt_of_le_of_lt hr hxx) hxB

/-- A physical boundary observation outside the already traversed trace
has the strict permitted bound at the current instruction. -/
theorem crit_of_unvisited {k : ℝ} (hk : flowing k) {b : Steps} {u : BoundaryPlan}
    {c : Outward} (hc : N42_1Spec.heights c k b u) (hw : c.state.w.ordered) (ha : b.permits k u)
    {i : BoundaryTurn} (hi : i ∈ u) {s : Side} {x y : ℝ} (hx : x ∈ s.ray)
    (hxm : x∉c.state.w.marks) (hy : y∈s.ray) (hym : y∉b.changes)
    (hxy : c.state.chart (realPt x)=realPt y) (htr : realPt y ∉ c.state.past.trace) :
    crit k < (c.state.turn k i.θ).cum s |x| := by
  have hheight := hc.1 x hxm y hym hxy htr
  have hx' : x ∉ (c.state.turn k i.θ).marks := by rwa [N42_1HeightInvariant.turn_marks_eq]
  have hw' : (c.state.turn k i.θ).ordered := N42_1Angle.turn_ordered hw _
  have he := N42_1ConnectorRead.heights_side hw' k hx hx'
  have hturn := N42_1HeightInvariant.turn_heights hk.1 c.state i.θ x
  have hl : 0<lam k := div_pos Real.pi_pos (Real.sqrt_pos.2 hk.1)
  have hvalue : (c.state.turn k i.θ).heights k x = b.value y+i.θ*chi k := by rw [hturn]; linarith
  have hp := ha i hi s y hy hym
  rw [he] at hvalue
  unfold Steps.reading at hp
  rw [←hvalue,he] at hp
  cases s <;> simp [Side.sign,hl.ne'] at hp <;> simpa [crit,avoid] using hp

end IGBlueprint.Lib.N42_1GenericReading

#print axioms IGBlueprint.Lib.N42_1GenericReading.cum_gt_of_generic
#print axioms IGBlueprint.Lib.N42_1GenericReading.crit_of_unvisited
