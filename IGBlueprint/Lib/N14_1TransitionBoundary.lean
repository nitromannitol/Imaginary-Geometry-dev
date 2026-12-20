import IGBlueprint.Lib.N14_1PocketTransition

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric

namespace IGBlueprint.Lib.N14_1
open IGBlueprint

attribute [local instance] CurveBorel.sphMetric

/-- A chart based at the physical root maps a sufficiently small closed
semicircular cap into any prescribed physical neighborhood of that root. -/
theorem exists_small_pocket_chart_cap {c : Curve} {p : Pocket} (hp : p.ofChord c)
    (hentry : p.entry = pt 0) {r : ℝ} (hr : 0 < r) :
    ∃ ρ > 0, MapsTo p.chart (closure (pt '' halfDisk ρ)) (ball (pt 0) r) := by
  have hchart := hp.2.2.2.2.1
  have hc : ContinuousWithinAt (fun z : ℂ => p.chart (pt z)) {z : ℂ | 0 ≤ z.im} 0 :=
    (hchart.1.1.2 (pt 0) N17_2Chart.pt_zero_mem).comp
      OnePoint.continuous_coe.continuousWithinAt (fun z hz => mem_closure_half_of_im hz)
  obtain ⟨δ,hδ,hδ'⟩ := Metric.continuousWithinAt_iff.1 hc r hr
  refine ⟨δ/2,by positivity,?_⟩
  rw [N6_3Nest.closure_semi (by positivity : 0 < δ/2)]
  rintro _ ⟨z,hz,rfl⟩
  rw [Metric.mem_ball,← hentry]
  exact hδ' hz.1 (by rw [dist_zero_right]; exact hz.2.trans_lt (by linarith))

/-- In the common launch transition both normalized rays preserve their
side. The free ray is the same physical base and the other ray is the same
local holder trace. -/
theorem pocket_transition_preserves_ray {c d : Curve} {p q : Pocket}
    (hc : N4_5I.Good c) (hd : N4_5I.Good d) (hp : p.ofChord c) (hq : q.ofChord d)
    (hside : p.side = q.side) (havc : Disjoint c.realTrace p.side.ray)
    (havd : Disjoint d.realTrace q.side.ray) {r ρ : ℝ} (hρ : 0 < ρ)
    (htrace : c.trace ∩ ball (pt 0) r = d.trace ∩ ball (pt 0) r)
    (hcap : localCoord p.chart '' halfDisk ρ ⊆ points q.dom)
    (hsmall : MapsTo p.chart (closure (pt '' halfDisk ρ)) (ball (pt 0) r))
    {side : Side} {x : ℝ} (hx : x ∈ Icc (-ρ) ρ) (hxr : x ∈ side.ray) :
    ∃ y ∈ side.ray, InverseOn q.chart (closure half) (p.chart (realPt x)) = realPt y := by
  have hpf := first_last hc.1 hc.2.1 hc.2.2.1 hp havc
  have hqf := first_last hd.1 hd.2.1 hd.2.2.1 hq havd
  have hp0 : p.entry = pt 0 := by unfold Pocket.entry; rw [hp.2.2.2.2.1.1.2.1,hpf.1,hc.2.1]
  have hq0 : q.entry = pt 0 := by unfold Pocket.entry; rw [hq.2.2.2.2.1.1.2.1,hqf.1,hd.2.1]
  have hp1 : p.exit = pole := by unfold Pocket.exit; rw [hp.2.2.2.2.1.1.2.2,hpf.2,hc.2.2.1]
  have hq1 : q.exit = pole := by unfold Pocket.exit; rw [hq.2.2.2.2.1.1.2.2,hqf.2,hd.2.2.1]
  let K := closure (pt '' halfDisk ρ)
  let F := InverseOn q.chart (closure half) ∘ p.chart
  obtain ⟨hFcont,hFinj,hFmaps,hFS,hF0,hFpole,hFdiff,hFrestore⟩ :=
    pocket_transition_of_cap hp hq hρ hcap (hp0.trans hq0.symm) (hp1.trans hq1.symm)
  have hxK : realPt x ∈ K := by
    change realPt x ∈ closure (pt '' halfDisk ρ)
    rw [N6_3Nest.closure_semi hρ]
    exact ⟨(x : ℂ),⟨by simp,by rw [Complex.norm_real,Real.norm_eq_abs]; exact abs_le.2 hx⟩,rfl⟩
  have hphys : p.chart (realPt x) ∈ bank q.chart side := by
    by_cases hs : side = p.side
    · have hb : p.base = q.base := by
        rw [base_eq hc havc hp rfl,base_eq hd havd hq rfl,hside]
      have hm : p.chart (realPt x) ∈ p.base := ⟨realPt x,⟨x,hs ▸ hxr,rfl⟩,rfl⟩
      have hmq : p.chart (realPt x) ∈ q.base := hb ▸ hm
      simpa only [hs,hside,Pocket.base] using hmq
    · have hs' : side = p.side.opp := by cases side <;> cases h : p.side <;> simp_all [Side.opp]
      have hbankp : bank p.chart p.side.opp = c.openTrace := by
        rw [hp.2.2.2.2.2.2.2.1,Pocket.arc,hpf.1,hpf.2,N1_1.part_zero_one]
      have hbankq : bank q.chart q.side.opp = d.openTrace := by
        rw [hq.2.2.2.2.2.2.2.1,Pocket.arc,hqf.1,hqf.2,N1_1.part_zero_one]
      have hxtr : p.chart (realPt x) ∈ c.openTrace := hbankp ▸
        (show p.chart (realPt x) ∈ bank p.chart p.side.opp from ⟨realPt x,⟨x,hs' ▸ hxr,rfl⟩,rfl⟩)
      have hxtr' : p.chart (realPt x) ∈ c.trace := by
        obtain ⟨t,ht,he⟩ := hxtr
        exact ⟨t,Ioo_subset_Icc_self ht,he⟩
      have hdtr : p.chart (realPt x) ∈ d.trace :=
        (htrace ▸ (show p.chart (realPt x) ∈ c.trace ∩ ball (pt 0) r from ⟨hxtr',hsmall hxK⟩)).1
      have hx0 : x ≠ 0 := by intro he; rw [he] at hxr; simp [Side.ray] at hxr
      have hpne0 : p.chart (realPt x) ≠ pt 0 := by
        intro he
        have he' := hp.2.2.2.2.1.2 (N9_8.realPt_mem_closure_half x) N17_2Chart.pt_zero_mem (he.trans hp0.symm)
        exact hx0 (Complex.ofReal_injective (OnePoint.coe_injective he'))
      have hpne1 : p.chart (realPt x) ≠ pole := by
        intro he
        exact OnePoint.coe_ne_infty _ (hp.2.2.2.2.1.2 (N9_8.realPt_mem_closure_half x) N17_2Chart.pole_mem (he.trans hp1.symm))
      have hdopen : p.chart (realPt x) ∈ d.openTrace := by
        obtain ⟨t,ht,he⟩ := hdtr
        have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun he' => hpne0 (by rw [← he,← he',hd.2.1])
        have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun he' => hpne1 (by rw [← he,he',hd.2.2.1])
        exact ⟨t,⟨ht0,ht1⟩,he⟩
      rw [hs',hside,hbankq]
      exact hdopen
  obtain ⟨_,⟨y,hy,rfl⟩,he⟩ := hphys
  have hEq : F (realPt x) = realPt y := hq.2.2.2.2.1.2 (hFmaps hxK)
    (N9_8.realPt_mem_closure_half y) ((hFrestore hxK).trans he.symm)
  exact ⟨y,hy,hEq⟩

end IGBlueprint.Lib.N14_1
