import IGBlueprint.Lib.N14_1OpeningPocket
import IGBlueprint.Lib.N14_1RecordLimit

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric

namespace IGBlueprint.Lib.N14_1
open IGBlueprint

attribute [local instance] CurveBorel.sphMetric

/-- A genuine half-plane chord first hits a semicircular cap of positive
radius strictly after its start and strictly before its terminal access. -/
theorem firstTime_semiCap_interior {c : Curve} (hc : halfChord c) {ρ : ℝ} (hρ : 0 < ρ) :
    c.firstTime (N6_3Nest.semiCap ρ).edge.trace ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨z,hz,hlev⟩ := trace_meets_level hc.1 hc.2.1 (Real.log ρ)
  obtain ⟨hp,hn⟩ := norm_value_atLevel hlev
  rw [Real.exp_log hρ] at hn
  have hpt := N17_2Chart.pt_value hp
  have him : 0 ≤ (value z).im := N1_1.mem_closure_half (hpt.symm ▸ hc.2.2 hz)
  let E := (N6_3Nest.arc ρ).trace
  have hzE : z ∈ E := hpt ▸ N6_3Nest.pt_mem_arc_trace hn him
  have hhit : ∃ u : unitInterval, c.rep u ∈ E := by
    obtain ⟨t,ht,he⟩ := hz
    refine ⟨⟨t,ht⟩,?_⟩
    rw [← N1_2.run_eq_rep,he]
    exact hzE
  obtain ⟨u,hu,huE⟩ := N2_9.exists_first (N37_3.isCompact_trace _).isClosed c hhit
  obtain ⟨s,hs,he⟩ := N6_3Nest.mem_arc_trace huE
  have hs0 : c.start ∉ E := by
    intro h
    obtain ⟨a,ha,haz⟩ := N6_3Nest.mem_arc_trace h
    rw [hc.1] at haz
    have h0 := OnePoint.coe_injective haz
    have hn := N6_3Nest.norm_arcF hρ.le a
    rw [← h0,norm_zero] at hn
    exact hρ.ne' hn.symm
  have hs1 : c.finish ∉ E := by
    rw [hc.2.1]
    intro h
    obtain ⟨a,ha,haz⟩ := N6_3Nest.mem_arc_trace h
    exact OnePoint.coe_ne_infty _ haz.symm
  have h0 : (u : ℝ) ≠ 0 := by
    intro he
    have hu0 : u = 0 := Subtype.ext he
    rw [hu0,← N1_2.run_eq_rep] at huE
    exact hs0 huE
  have h1 : (u : ℝ) ≠ 1 := by
    intro he
    have hu1 : u = 1 := Subtype.ext he
    rw [hu1,← N1_2.run_eq_rep] at huE
    exact hs1 huE
  change c.firstTime E ∈ Ioo (0 : ℝ) 1
  rw [← hu]
  exact ⟨lt_of_le_of_ne u.2.1 h0.symm,lt_of_le_of_ne u.2.2 h1⟩

/-- In the actual common-opening coupling, equality through the inner edge
of a nested half-disk implies equality of the full holder traces near the
physical root. -/
theorem exists_common_trace_of_semiCap {c d : Curve} (hc : c.Simple) (hd : d.Simple)
    (hc' : halfChord c) (hd' : halfChord d) {ρ : ℝ} (hρ : 0 < ρ)
    (hpre : c.through (N6_3Nest.semiCap ρ).edge.trace = d.through (N6_3Nest.semiCap ρ).edge.trace) :
    ∃ r > 0, c.trace ∩ ball (pt 0) r = d.trace ∩ ball (pt 0) r := by
  obtain ⟨r,hr,htrace⟩ := exists_common_opening_trace hc hd
    ⟨(firstTime_semiCap_interior hc' hρ).1,(firstTime_semiCap_interior hc' hρ).2.le⟩
    ⟨(firstTime_semiCap_interior hd' hρ).1,(firstTime_semiCap_interior hd' hρ).2.le⟩ hpre
  exact ⟨r,hr,hc'.1 ▸ htrace⟩

end IGBlueprint.Lib.N14_1
