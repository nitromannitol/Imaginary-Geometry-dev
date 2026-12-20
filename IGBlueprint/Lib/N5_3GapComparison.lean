import IGBlueprint.Lib.N5_3GapEndLift

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
namespace IGBlueprint.Lib.N5_3
open IGBlueprint N3_2 N6_6Region N4_2 N5_3LiftBase N5_3LiftDivide

/-- Actual composite charts of a matched gap have only a positive scale
ambiguity, with both directed ends preserved. -/
theorem matched_gap_chart {c y : Curve} {side : Side}
    (hc : c.Simple ∧ halfChord c) (hy : y.Simple ∧ halfChord y)
    (hm : SideThin side c) (hn : SideThin side.opp y)
    (hcy : Pasted c y side) (hyc : Pasted y c side.opp)
    {p q r v : Pocket} (hp : p.ofChord c) (hs : p.side = side)
    (hq : q.ofChord (p.branch y)) (hg : q.side = p.side.opp)
    (hr : r.ofChord y) (hrs : r.side = side.opp)
    (hv : v.ofChord (r.branch c)) (hvg : v.side = r.side.opp)
    (he : p.chart '' onSphere q.dom = r.chart '' onSphere v.dom) :
    ∃ a : ℝ, 0 < a ∧ EqOn (p.chart ∘ q.chart) ((r.chart ∘ v.chart) ∘ dilation a) (closure half) := by
  obtain ⟨hE,hL⟩ := matched_gap_ends hc hy hm hn hcy hyc hp hs hq hg hr hrs hv hvg he
  have hP := N17_2Comp.stripChart_comp
    (fun h => N17_2Comp.pole_not_mem_half ((dom_in hp).trans sdiff_subset h))
    hp.2.2.2.2.1 hq.2.2.2.2.1 ((dom_in hq).trans sdiff_subset)
  have hR := N17_2Comp.stripChart_comp
    (fun h => N17_2Comp.pole_not_mem_half ((dom_in hr).trans sdiff_subset h))
    hr.2.2.2.2.1 hv.2.2.2.2.1 ((dom_in hv).trans sdiff_subset)
  rw [←show q.entry = (p.branch y).run q.first from hq.2.2.2.2.1.1.2.1,
    ←show q.exit = (p.branch y).run q.last from hq.2.2.2.2.1.1.2.2] at hP
  rw [←show v.entry = (r.branch c).run v.first from hv.2.2.2.2.1.1.2.1,
    ←show v.exit = (r.branch c).run v.last from hv.2.2.2.2.1.1.2.2] at hR
  rw [he,hE,hL] at hP
  have hpol : pole ∉ r.chart '' onSphere v.dom := by
    rintro ⟨z,hz,hz'⟩
    exact N17_2Comp.pole_not_mem_half ((dom_in hr).trans sdiff_subset
      (hz' ▸ hr.2.2.2.2.1.1.1.1.2.2.1.mapsTo ((dom_in hv).trans sdiff_subset hz)))
  exact N17_2Chart.stripChart_unique hpol hP hR

/-- The two calibrated composite lifts have identical boundary end-pair sums
on a matched physical gap. -/
theorem matched_gap_end_lift {c y : Curve} {side : Side}
    (hc : c.Simple ∧ halfChord c) (hy : y.Simple ∧ halfChord y)
    (hm : SideThin side c) (hn : SideThin side.opp y)
    (hcy : Pasted c y side) (hyc : Pasted y c side.opp)
    {p q r v : Pocket} (hp : p.ofChord c) (hs : p.side = side)
    (hq : q.ofChord (p.branch y)) (hg : q.side = p.side.opp)
    (hr : r.ofChord y) (hrs : r.side = side.opp)
    (hv : v.ofChord (r.branch c)) (hvg : v.side = r.side.opp)
    (he : p.chart '' onSphere q.dom = r.chart '' onSphere v.dom)
    {B C E F : ℂ × ℂ → ℝ}
    (hB : ContinuousOn B (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1))
    (hB' : ∀ z ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1, ArgOf (B z) (dd (roundPocket p) z.1 z.2))
    (hBe : extendFrom (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) B ((-1 : ℂ),1) =
      arg (roundPocket p 1-roundPocket p (-1)))
    (hCe : extendFrom (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) C ((-1 : ℂ),1) =
      arg (roundPocket q 1-roundPocket q (-1)))
    (hE : ContinuousOn E (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1))
    (hE' : ∀ z ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1, ArgOf (E z) (dd (roundPocket r) z.1 z.2))
    (hEe : extendFrom (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) E ((-1 : ℂ),1) =
      arg (roundPocket r 1-roundPocket r (-1)))
    (hFe : extendFrom (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) F ((-1 : ℂ),1) =
      arg (roundPocket v 1-roundPocket v (-1))) :
    extendFrom (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) B (roundPocket q (-1),roundPocket q 1) +
      extendFrom (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) C ((-1 : ℂ),1) =
    extendFrom (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) E (roundPocket v (-1),roundPocket v 1) +
      extendFrom (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) F ((-1 : ℂ),1) := by
  obtain ⟨hγ,hi,h₀,h₁,hd⟩ := roundCurve_facts hc
  obtain ⟨hδ,hj,h₀',h₁',hd'⟩ := roundCurve_facts hy
  obtain ⟨A,hA,hA₀,hA'⟩ := exists_secant_lift hγ hi h₀ h₁
  obtain ⟨G,hG,hG₀,hG'⟩ := exists_secant_lift hδ hj h₀' h₁'
  obtain ⟨s,hs',t,ht',hst,hcs,hct,hAeq⟩ := gap_end_lift hc hcy hp hs hq hg hA hA' hA₀ hB hB' hBe hCe
  obtain ⟨u,hu',w,hw',huw,hyu,hyw,hGeq⟩ := gap_end_lift hy hyc hr hrs hv hvg hG hG' hG₀ hE hE' hEe hFe
  obtain ⟨he₁,he₂⟩ := matched_gap_ends hc hy hm hn hcy hyc hp hs hq hg hr hrs hv hvg he
  have hsU := Icc_subset_Icc hp.1 hp.2.2.1 hs'
  have htU := Icc_subset_Icc hp.1 hp.2.2.1 ht'
  have huU := Icc_subset_Icc hr.1 hr.2.2.1 hu'
  have hwU := Icc_subset_Icc hr.1 hr.2.2.1 hw'
  have htr₁ : (s,t) ∈ orderedTriangle := ⟨hsU.1,hst,htU.2⟩
  have htr₂ : (u,w) ∈ orderedTriangle := ⟨huU.1,huw,hwU.2⟩
  have hh₁ : roundCurve c s = roundCurve y u := congrArg sphereRound (hcs.symm.trans (he₁.trans hyu))
  have hh₂ : roundCurve c t = roundCurve y w := congrArg sphereRound (hct.symm.trans (he₂.trans hyw))
  rw [←hAeq,←hGeq]
  apply N5_3LiftOrder.secant_lifts_agree_of_common_order hγ hδ hi hj h₀ h₀' h₁ h₁' hd hd' hA hG hA' hG' hA₀ hG₀ ?_ htr₁ htr₂ hh₁ hh₂
  intro i hi' j hj' k hk l hl h₁'' h₂'' hik
  exact pasted_common_order hc hm hcy hi' hk hj' hl
    (sphereRound_inj (hc.2.2.2 (N9_8.run_mem_trace c i)) (hy.2.2.2 (N9_8.run_mem_trace y j)) h₁'')
    (sphereRound_inj (hc.2.2.2 (N9_8.run_mem_trace c k)) (hy.2.2.2 (N9_8.run_mem_trace y l)) h₂'') hik

end IGBlueprint.Lib.N5_3
