import IGBlueprint.Lib.N5_3GeneralPaste

set_option autoImplicit false
noncomputable section
open Set Topology Metric
namespace IGBlueprint.Lib.N5_3
open IGBlueprint

/-- With dense holder gaps, the common wall contacts already follow from
the observed endpoints of every active pocket. -/
theorem contact_mem_of_pocket_ends {c y : Curve} {side : Side} (hc : c.Simple ∧ halfChord c)
    (hm : SideThin side c)
    (hE : ∀ p : Pocket, p.ofChord c → p.side = side → p.entry ∈ y.trace ∧ p.exit ∈ y.trace)
    {t : ℝ} (ht : t ∈ sideContacts side c) : c.run t ∈ y.trace := by
  let E := c.run ⁻¹' y.trace
  have hclosed : IsClosed E := (N9_8.isClosed_trace y).preimage (N17_2Window.continuous_run c)
  by_contra hmiss
  have htO : t ∈ Eᶜ := hmiss
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.1 (hclosed.isOpen_compl.mem_nhds htO)
  obtain ⟨u,hu,huε⟩ := Metric.mem_closure_iff.1 (gaps_dense hc hm ht.1) ε hε
  obtain ⟨p,hp,hs,hgap⟩ := interval_exists hc hu.1 hu.2
  have htp : t ∉ Ioo p.first p.last := fun h => disjoint_left.1 (gap_side hc hp hs) h ht
  have ht' : t ≤ p.first ∨ p.last ≤ t := by
    by_contra! h
    exact htp ⟨h.1,h.2⟩
  rw [Real.dist_eq,abs_lt] at huε
  rcases ht' with h | h
  · have htime : p.first ∈ ball t ε := by
      rw [mem_ball,Real.dist_eq,abs_lt]
      constructor <;> linarith [hgap.1]
    have hY := (hE p hp hs).1
    change p.chart (pt 0) ∈ y.trace at hY
    rw [hp.2.2.2.2.1.1.2.1] at hY
    exact hball htime hY
  · have htime : p.last ∈ ball t ε := by
      rw [mem_ball,Real.dist_eq,abs_lt]
      constructor <;> linarith [hgap.2]
    have hY := (hE p hp hs).2
    change p.chart pole ∈ y.trace at hY
    rw [hp.2.2.2.2.1.1.2.2] at hY
    exact hball htime hY

end IGBlueprint.Lib.N5_3
