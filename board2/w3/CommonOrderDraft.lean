import IGBlueprint.Lib.N5_3BankClock

set_option autoImplicit false
noncomputable section
open Set Topology
namespace IGBlueprint.Lib.N5_3
open IGBlueprint N3_2 N6_6Region N4_5B N4_3Rep

private theorem pocket_bank_point {c : Curve} (hc : c.Simple) {p : Pocket} (hp : p.ofChord c)
    {t : ℝ} (ht : t ∈ Ioo p.first p.last) :
    ∃ z ∈ sideShore p.side.opp, p.chart z = c.run t := by
  have hmem : c.run t ∈ (p.arc c).openTrace := by
    rw [Pocket.arc,N4_5B.openTrace_part hc hp.1 hp.2.1 hp.2.2.1]
    have hpos : 0 < p.last-p.first := sub_pos.mpr hp.2.1
    refine ⟨(t-p.first)/(p.last-p.first),⟨div_pos (sub_pos.mpr ht.1) hpos,
      (div_lt_one hpos).2 (by linarith [ht.2])⟩,?_⟩
    congr 1
    field_simp
    ring
  rw [←hp.2.2.2.2.2.2.2.1] at hmem
  obtain ⟨z,hz,he⟩ := hmem
  exact ⟨z,subset_closure hz,he⟩

private theorem chart_clock_order {c : Curve} {p : Pocket} (hp : p.ofChord c)
    {B : Curve} (hB : B.Simple ∧ halfChord B) :
    StrictMonoOn (fun t : ℝ => (B.map p.chart).firstTime {p.chart (B.run t)}) unitInterval := by
  have hc := hp.2.2.2.2.1.1.1.2
  have hm (t : unitInterval) : B.rep t ∈ closure half := hB.2.2.2 (N17_2Chart.rep_mem_trace B t)
  let r := N17_2Chart.comp p.chart B.rep hc hm
  have hr : Function.Injective r := by
    intro t u he
    apply N7_1C.injective_rep hB.1
    exact hp.2.2.2.2.1.2 (hm t) (hm u) he
  have hmap : B.map p.chart = Curve.ofRaw r := N17_2Chart.map_eq isClosed_closure.isCompact hB.2.2.2 hc
  have hclock (t : ℝ) (ht : t ∈ unitInterval) :
      (B.map p.chart).firstTime {p.chart (B.run t)} = (Phi r ⟨t,ht⟩ : ℝ) := by
    have hrun : (B.map p.chart).run (Phi r ⟨t,ht⟩) = p.chart (B.run t) := by
      rw [hmap,run_Phi hr]
      change p.chart (B.rep ⟨t,ht⟩) = p.chart (B.run t)
      rw [N1_2.run_eq_rep B ⟨t,ht⟩]
    obtain ⟨hT,hEq⟩ := N17_2Step.firstTime_spec (show p.chart (B.run t) ∈ (B.map p.chart).trace from
      hrun ▸ N9_8.run_mem_trace _ _)
    have hs : (B.map p.chart).Simple := hmap.symm ▸ simple_ofRaw hr
    exact hs hT (Phi r ⟨t,ht⟩).2 (hEq.trans hrun.symm)
  intro t ht u hu htu
  change (B.map p.chart).firstTime {p.chart (B.run t)} < (B.map p.chart).firstTime {p.chart (B.run u)}
  rw [hclock t ht,hclock u hu]
  exact (Phi_mono r).strictMono_of_injective (Phi_inj hr) htu

/-- In an individual holder gap, common points of the branch and the holder
occur in the same order on their directed clocks. -/
theorem branch_common_order {c y : Curve} {side : Side} (hc : c.Simple)
    (hy : Pasted c y side) {p : Pocket} (hp : p.ofChord c) (hs : p.side = side)
    {s t u v : ℝ} (hsu : s ∈ Ioo p.first p.last) (htu : t ∈ Ioo p.first p.last)
    (hu : u ∈ unitInterval) (hv : v ∈ unitInterval)
    (he₁ : c.run s = ((p.branch y).map p.chart).run u)
    (he₂ : c.run t = ((p.branch y).map p.chart).run v)
    (hst : s < t) : u < v := by
  let B := p.branch y
  obtain ⟨hB,h₀,h₁,htrace,hBtrace⟩ := N6_6Branch.branch_geometry hp hy.2.1 (hy.2.2.2.1 p hp hs)
  have hBc : B.Simple ∧ halfChord B := ⟨hB,h₀,h₁,htrace⟩
  have htraceMap : (B.map p.chart).trace = p.chart '' B.trace :=
    N19_2.trace_map_eq htrace hp.2.2.2.2.1.1.1.2
  have hz₁ : c.run s ∈ (B.map p.chart).trace := he₁.symm ▸ N9_8.run_mem_trace _ _
  have hz₂ : c.run t ∈ (B.map p.chart).trace := he₂.symm ▸ N9_8.run_mem_trace _ _
  rw [htraceMap] at hz₁ hz₂
  obtain ⟨a,ha,hea⟩ := hz₁
  obtain ⟨b,hb,heb⟩ := hz₂
  obtain ⟨a',ha',hea'⟩ := pocket_bank_point hc hp hsu
  obtain ⟨b',hb',heb'⟩ := pocket_bank_point hc hp htu
  have hEqA : a = a' := hp.2.2.2.2.1.2 (htrace ha) (shore_subset _ ha') (hea.trans hea'.symm)
  have hEqB : b = b' := hp.2.2.2.2.1.2 (htrace hb) (shore_subset _ hb') (heb.trans heb'.symm)
  rw [←hEqA] at ha'
  rw [←hEqB] at hb'
  have hheight := pocket_bank_height_mono hc hp (Ioo_subset_Icc_self hsu) (Ioo_subset_Icc_self htu) hst
  unfold pocketBankHeight at hheight
  rw [←hea,←heb,N6_6Branch.inverse_at hp (htrace ha),N6_6Branch.inverse_at hp (htrace hb)] at hheight
  obtain ⟨hta,hra⟩ := N17_2Step.firstTime_spec ha
  obtain ⟨htb,hrb⟩ := N17_2Step.firstTime_spec hb
  have hta' : B.firstTime {a} ∈ sideContacts p.side.opp B := ⟨hta,by change B.run (B.firstTime {a}) ∈ sideShore p.side.opp; rwa [hra]⟩
  have htb' : B.firstTime {b} ∈ sideContacts p.side.opp B := ⟨htb,by change B.run (B.firstTime {b}) ∈ sideShore p.side.opp; rwa [hrb]⟩
  have hlt : B.firstTime {a} < B.firstTime {b} := by
    by_contra hn
    have hm := (side_contact_order hBc).monotoneOn htb' hta' (le_of_not_gt hn)
    rw [Function.comp_apply,Function.comp_apply,hrb,hra] at hm
    exact hheight.not_ge hm
  have horder := chart_clock_order hp hBc hta htb hlt
  change (B.map p.chart).firstTime {p.chart (B.run (B.firstTime {a}))} <
    (B.map p.chart).firstTime {p.chart (B.run (B.firstTime {b}))} at horder
  rw [hra,hrb,hea,heb,he₁,he₂] at horder
  have hmapS : (B.map p.chart).Simple := by
    exact (in_disk hp hB hBc.2).1
  obtain ⟨hU,hUeq⟩ := N17_2Step.firstTime_spec (N9_8.run_mem_trace (B.map p.chart) u)
  obtain ⟨hV,hVeq⟩ := N17_2Step.firstTime_spec (N9_8.run_mem_trace (B.map p.chart) v)
  rw [hmapS hU hu hUeq,hmapS hV hv hVeq] at horder
  exact horder

end IGBlueprint.Lib.N5_3
