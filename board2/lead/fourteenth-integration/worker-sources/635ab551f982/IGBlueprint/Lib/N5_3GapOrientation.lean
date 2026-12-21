import IGBlueprint.Lib.N5_3GapEnds
import IGBlueprint.Lib.N5_3RoundArcTransport
import IGBlueprint.Lib.N17_2Comp

set_option autoImplicit false
noncomputable section
open Set Topology
namespace IGBlueprint.Lib.N5_3
open IGBlueprint N3_2 N6_6Region

/-- The entry and exit of an intervening gap are ordered along the holder. -/
theorem gap_holder_clocks {c y : Curve} {side : Side} (hc : c.Simple ∧ halfChord c)
    (hy : Pasted c y side) {p q : Pocket} (hp : p.ofChord c) (hs : p.side = side)
    (hq : q.ofChord (p.branch y)) (hg : q.side = p.side.opp) :
    ∃ s ∈ Icc p.first p.last, ∃ t ∈ Icc p.first p.last, s < t ∧
      p.chart q.entry = c.run s ∧ p.chart q.exit = c.run t ∧
      roundBank c p s = sphereRound q.entry ∧ roundBank c p t = sphereRound q.exit := by
  obtain ⟨hB,h₀,h₁,htrace,_⟩ := N6_6Branch.branch_geometry hp hy.2.1 (hy.2.2.2.1 p hp hs)
  have hBc : (p.branch y).Simple ∧ halfChord (p.branch y) := ⟨hB,h₀,h₁,htrace⟩
  have hE : q.entry = (p.branch y).run q.first := hq.2.2.2.2.1.1.2.1
  have hL : q.exit = (p.branch y).run q.last := hq.2.2.2.2.1.1.2.2
  obtain ⟨hfirst,hlast⟩ := side_contacts hq rfl
  have hA : q.entry ∈ sideShore p.side.opp := by rw [hE,←hg]; exact hfirst.2
  have hZ : q.exit ∈ sideShore p.side.opp := by rw [hL,←hg]; exact hlast.2
  obtain ⟨s,hs',hcs⟩ := chart_bank_clock hc.1 hp hA
  obtain ⟨t,ht',hct⟩ := chart_bank_clock hc.1 hp hZ
  have hheight := side_contact_order hBc hfirst hlast hq.2.1
  change heightOf ((p.branch y).run q.first) < heightOf ((p.branch y).run q.last) at hheight
  rw [←hE,←hL] at hheight
  have hInvA := N6_6Branch.inverse_at hp (shore_subset _ hA)
  have hInvZ := N6_6Branch.inverse_at hp (shore_subset _ hZ)
  have hst : s < t := by
    by_contra hn
    have hm := (pocket_bank_height_mono hc.1 hp).monotoneOn ht' hs' (le_of_not_gt hn)
    unfold pocketBankHeight at hm
    rw [←hcs,←hct,hInvA,hInvZ] at hm
    exact hheight.not_ge hm
  refine ⟨s,hs',t,ht',hst,hcs,hct,?_,?_⟩
  · unfold roundBank
    rw [←hcs,hInvA]
  · unfold roundBank
    rw [←hct,hInvZ]

/-- In either order of the two paths, a matched gap has the same directed endpoints. -/
theorem matched_gap_ends {c y : Curve} {side : Side}
    (hc : c.Simple ∧ halfChord c) (hy : y.Simple ∧ halfChord y)
    (hm : SideThin side c) (hn : SideThin side.opp y)
    (hcy : Pasted c y side) (hyc : Pasted y c side.opp)
    {p q r v : Pocket} (hp : p.ofChord c) (hs : p.side = side)
    (hq : q.ofChord (p.branch y)) (hg : q.side = p.side.opp)
    (hr : r.ofChord y) (hrs : r.side = side.opp)
    (hv : v.ofChord (r.branch c)) (hvg : v.side = r.side.opp)
    (he : p.chart '' onSphere q.dom = r.chart '' onSphere v.dom) :
    p.chart q.entry = r.chart v.entry ∧ p.chart q.exit = r.chart v.exit := by
  have hsets := gap_common_ends hc hm hcy hp hs hq hg
  have hsets' := gap_common_ends hy hn hyc hr hrs hv hvg
  rw [he,inter_comm c.trace y.trace,hsets'] at hsets
  obtain ⟨s,hs',t,ht',hst,hcs,hct,_,_⟩ := gap_holder_clocks hc hcy hp hs hq hg
  obtain ⟨u,hu',w,hw',huw,hyu,hyw,_,_⟩ := gap_holder_clocks hy hyc hr hrs hv hvg
  have hcu : s ∈ unitInterval := Icc_subset_Icc hp.1 hp.2.2.1 hs'
  have hct' : t ∈ unitInterval := Icc_subset_Icc hp.1 hp.2.2.1 ht'
  have hyu' : u ∈ unitInterval := Icc_subset_Icc hr.1 hr.2.2.1 hu'
  have hyw' : w ∈ unitInterval := Icc_subset_Icc hr.1 hr.2.2.1 hw'
  have hdiff : p.chart q.entry ≠ p.chart q.exit := fun h =>
    hst.ne (hc.1 hcu hct' (hcs.symm.trans (h.trans hct)))
  have hdiff' : r.chart v.entry ≠ r.chart v.exit := fun h =>
    huw.ne (hy.1 hyu' hyw' (hyu.symm.trans (h.trans hyw)))
  have hmem : p.chart q.entry ∈ ({r.chart v.entry,r.chart v.exit} : Set Sph) := by rw [hsets]; simp
  have hmem' : p.chart q.exit ∈ ({r.chart v.entry,r.chart v.exit} : Set Sph) := by rw [hsets]; simp
  simp only [mem_insert_iff,mem_singleton_iff] at hmem hmem'
  rcases hmem with h | h
  · exact ⟨h,hmem'.resolve_left (fun h' => hdiff (h.trans h'.symm))⟩
  · have h' := hmem'.resolve_right (fun h' => hdiff (h.trans h'.symm))
    exact (huw.not_gt (pasted_common_order hc hm hcy hcu hct' hyw' hyu'
      (hcs.symm.trans (h.trans hyw)) (hct.symm.trans (h'.trans hyu)) hst)).elim

end IGBlueprint.Lib.N5_3
