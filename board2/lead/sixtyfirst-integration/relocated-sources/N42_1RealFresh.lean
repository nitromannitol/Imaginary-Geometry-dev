import IGBlueprint.OutwardAssertions
import IGBlueprint.Lib.N42_1BankAvoid
import IGBlueprint.Lib.N42_1StrandGeometry
import IGBlueprint.Lib.N42_1Allowed

/-! The actual turned strand cannot land on the old physical trace at
a nonzero local real contact. The permission inequality excludes
marked contacts and the protected-bank bound excludes all other old
bank contacts simultaneously. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1RealFresh

open N42_1RayProfile N42_1Allowed N42_1StrandGeometry N42_1BankAvoid

theorem ae_real_fresh {k : ℝ} (hk : flowing k) {b : Steps} {u : BoundaryPlan}
    (hperm : b.permits k u) {c : Outward} {i : BoundaryTurn} (hi : i∈u)
    (hprofile : Profile c.state.toCursor) (hheight : Outward.heights c k b u)
    (hw : c.state.w.ordered) (hready : (c.state.turn k i.θ).ready)
    {e : Experiment} {X : e.space → Stage}
    (hR : Runs k (c.state.turn k i.θ) e.law X) :
    ∀ᵐ ω ∂e.law, ∀ t : ℝ≥0, 0<t → (t:ℝ≥0∞)≤(X ω).life →
      ∀ x : ℝ, (X ω).η t=(x:ℂ) → c.state.chart (realPt x)∉c.state.past.trace := by
  let w := c.state.turn k i.θ
  have hko : ordinary k := ⟨hk.1,hk.2.le⟩
  have hgeom := ae_closed_geometry hk hready
    (fun s r hr=>cum_gt_crit hk hperm hi hprofile hheight hw s hr) hR
  have hbank := ae_protected hko hready.1 (turn_zero_sites c.state k i.θ) hR
  filter_upwards [hgeom,hbank] with ω hg hb t ht htl x hx hPast
  have him : ((X ω).η t).im=0 := by rw [hx];simp
  obtain ⟨s,hs⟩ := hg.2.1 t ht htl him
  have hxray : x∈s.ray := by simpa [hx] using hs.2.1
  have hxmark : x∉w.marks := by
    intro hm
    exact hg.2.2 t ht htl ⟨x,hm,hx.symm⟩
  have hxsite : x∉w.sites s := by
    rintro ⟨r,hr⟩
    exact hxmark (N61_1.entry_props hready.1 hr).1
  have hav := hheight.2 i hi s x hxray hxsite hPast
  exact hb t htl s x hxray hxmark hav hx

end IGBlueprint.Lib.N42_1RealFresh

#print axioms IGBlueprint.Lib.N42_1RealFresh.ae_real_fresh
