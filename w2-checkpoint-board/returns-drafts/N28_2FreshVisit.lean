import IGBlueprint.Lib.N28_2SingleClearance

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- A locally simple physical visit with no earlier visit of its
point is fresh in the sense of the exact passage history, because the
seed limit makes the remote past compactly separated. -/
theorem fresh_of_unique_past_visit {e : PlaneRay} {a : Passage} {s : ℝ}
    (hg : e.geometricTo s) (hne : e.η s ≠ 0) (ha : a.localArc s)
    (hpos : ∀ t ≤ s, a.pos t = e.η t)
    (hunique : ∀ t < s, e.η t ≠ e.η s) : a.fresh s := by
  obtain ⟨d,hd,hI,_,_,_⟩ := ha
  have hsI : s ∈ a.I := hI ⟨by linarith,by linarith⟩
  refine ⟨ha,⟨hsI,le_rfl⟩,?_⟩
  intro N hN
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.1 hN
  have hsingle (t : ℝ) (ht : t ≤ s) (he : e.η t = e.η s) : t = s := by
    rcases ht.lt_or_eq with h | h
    · exact False.elim (hunique t h he)
    · exact h
  obtain ⟨ε,hε,_,hclear⟩ := exists_single_visit_disk hg le_rfl hδ hne hsingle
  rw [hpos s le_rfl]
  intro hclos
  have hhit := mem_closure_iff.1 hclos (ball (e.η s) ε) isOpen_ball (mem_ball_self hε)
  obtain ⟨z,hz,⟨t,ht,rfl⟩⟩ := hhit
  have htδ : t ∉ Ioo (s-δ) (s+δ) := by
    intro h
    apply ht.2
    apply hball
    rw [mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  apply hclear t ht.1.2 htδ
  rw [← hpos t ht.1.2]
  exact ball_subset_closedBall hz

end IGBlueprint.Lib.N28_2
