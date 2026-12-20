import IGBlueprint.Lib.N5_3PairCellGeometry
import IGBlueprint.Lib.N6_6Pocket

set_option autoImplicit false
noncomputable section
open Set Topology
open scoped Classical
namespace IGBlueprint.Lib.N5_3
open IGBlueprint N6_6Region

def rationalMark : ℕ → ℚ := (exists_surjective_nat ℚ).choose

theorem rationalMark_surj : Function.Surjective rationalMark := (exists_surjective_nat ℚ).choose_spec

theorem rational_base_exists {c : Curve} {p : Pocket} (hp : p.ofChord c) :
    ∃ x : ℚ, realPt x ∈ p.base := by
  obtain ⟨z,hz⟩ := pocket_base_nonempty hp
  obtain ⟨x,hx,rfl⟩ := hp.2.2.2.2.2.1 hz
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.1 (N6_6.base_nhds hp hz)
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show x-δ < x+δ by linarith)
  refine ⟨q,hd ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem rational_incident_cover {c : Curve} (hc : c.Simple ∧ halfChord c) {p : Pocket}
    (hp : p.ofChord c) :
    ∃ n : ℕ, N9_8.ispec c (rationalMark n) (incident c (rationalMark n)) ∧
      (incident c (rationalMark n)).dom = p.dom := by
  obtain ⟨x,hx⟩ := rational_base_exists hp
  obtain ⟨n,rfl⟩ := rationalMark_surj x
  have hmiss := disjoint_left.1 hp.2.2.2.2.2.2.1 hx
  have hq := N9_8.incident_spec (N6_6Pocket.exists_ispec hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 hmiss)
  have he := region_at (dom_region hp) (dom_region hq.1) (dom_in hp) (dom_in hq.1)
    (dom_closed hp) (dom_closed hq.1) hmiss (base_closure hp hx) (base_closure hq.1 hq.2.1)
  exact ⟨n,hq,SetLike.coe_injective (Set.image_injective.mpr OnePoint.coe_injective he.symm)⟩

end IGBlueprint.Lib.N5_3
