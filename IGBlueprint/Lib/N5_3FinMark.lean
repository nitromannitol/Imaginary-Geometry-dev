import IGBlueprint.Lib.N5_3FinMatch
import IGBlueprint.Lib.N3_2Select
import IGBlueprint.Lib.N61_1K
import IGBlueprint.Lib.N61_1F

/-! The normalized chart of the pocket at a given wall mark, as one Borel function of the curve. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace IGBlueprint.Lib.N5_3Fin
open IGBlueprint N3_2 N6_6Region
open IGBlueprint.Lib.N4_5J (pocket_facts)

variable {σ : Side} {c y : Curve} {p q : Pocket}

theorem dil_dil {r : ℝ} (hr : r ≠ 0) (z : Sph) : dilation r (dilation r⁻¹ z) = z := by
  have := congrFun (N61_1.dil_inv_comp (inv_ne_zero hr)) z
  rwa [inv_inv] at this

theorem dil_dil' {r : ℝ} (hr : r ≠ 0) (z : Sph) : dilation r⁻¹ (dilation r z) = z :=
  congrFun (N61_1.dil_inv_comp hr) z

theorem dil_inj {r : ℝ} (hr : r ≠ 0) : Function.Injective (dilation r) := N61_1.dilation_injective hr

theorem dil_pole (r : ℝ) : dilation r pole = pole := rfl
theorem dil_pt (r : ℝ) (z : ℂ) : dilation r (pt z) = pt (r * z) := rfl

theorem dil_half {r : ℝ} (hr : 0 < r) {z : Sph} : dilation r z ∈ half ↔ z ∈ half := by
  constructor
  · rintro ⟨w, hw, he⟩
    induction z using OnePoint.rec with
    | infty => exact absurd he (OnePoint.coe_ne_infty _)
    | coe z =>
      have e : w = r * z := OnePoint.coe_injective he
      refine ⟨z, ?_, rfl⟩
      have h1 : 0 < w.im := hw
      rw [e, Complex.im_ofReal_mul] at h1
      exact (pos_iff_pos_of_mul_pos h1).1 hr
  · rintro ⟨w, hw, rfl⟩
    refine ⟨r * w, ?_, rfl⟩
    show 0 < ((r:ℂ) * w).im
    rw [Complex.im_ofReal_mul]
    exact mul_pos hr hw

theorem good_dil (hc : Good c) {r : ℝ} (hr : 0 < r) : Good (c.map (dilation r)) := by
  have hf : Continuous (dilation r) := N17_2Rev.continuous_dilation hr
  have e := N17_2Chart.map_eq (K := closure half) isClosed_closure.isCompact hc.2.2.2 hf.continuousOn
  have ht := N7_1C.trace_map c hf
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e]
    exact N4_5B.simple_ofRaw fun i j h => N7_1C.injective_rep hc.1 (dil_inj hr.ne' h)
  · rw [e, N4_3Rep.start_ofRaw]
    show dilation r (c.rep 0) = pt 0
    rw [N7_1C.rep_zero, show c.run 0 = pt 0 from hc.2.1, dil_pt, mul_zero]
  · rw [e, N4_3Rep.finish_ofRaw]
    show dilation r (c.rep 1) = pole
    rw [N7_1C.rep_one, show c.run 1 = pole from hc.2.2.1, dil_pole]
  · rw [ht]
    exact (image_mono hc.2.2.2).trans (image_subset_iff.2 fun z hz => N15_6P.dil_closure hr hz)

theorem dom_of_base (hp : p.ofChord c) (hq : q.ofChord c) {z : Sph} (h1 : z ∈ p.base)
    (h2 : z ∈ q.base) : p.dom = q.dom := by
  obtain ⟨x, -, rfl⟩ := hp.2.2.2.2.2.1 h1
  have h := region_at (dom_region hp) (dom_region hq) (dom_in hp) (dom_in hq) (dom_closed hp)
    (dom_closed hq) (Set.disjoint_left.1 hp.2.2.2.2.2.2.1 h1) (base_closure hp h1) (base_closure hq h2)
  refine TopologicalSpace.Opens.ext ?_
  exact (OnePoint.coe_injective.image_injective h : points p.dom = points q.dom)

theorem fit_dil (hq : q.ofChord c) {r : ℝ} (hr : 0 < r)
    (hm : q.chart (realPt q.side.sign) = realPt (q.side.sign * r)) :
    Fit (c.map (dilation r⁻¹)) q.side (dilation r⁻¹ ∘ q.chart) := by
  have hr' := inv_pos.2 hr
  have hd := N17_2Rev.continuous_dilation hr'
  have ht := N7_1C.trace_map c hd
  have hin := dil_inj hr'.ne'
  have hf := pocket_facts hq
  have hU : pole ∉ onSphere q.dom := fun a => N17_2Comp.pole_not_mem_half (dom_in hq a).1
  have hi : InjOn (dilation r⁻¹ ∘ q.chart) (closure half) := fun _ hx _ hy h =>
    chart_inj hq hx hy (hin h)
  have hmem {z : Sph} : dilation r⁻¹ (q.chart z) ∈ (c.map (dilation r⁻¹)).trace ↔ q.chart z ∈ c.trace := by
    rw [ht]
    exact hin.mem_set_image
  refine ⟨ext_of_upper (u := fun z => r⁻¹ * localCoord q.chart z) (hf.1.const_mul _) (fun z hz => ?_)
    (hd.comp_continuousOn (chart_cont hq)) hi, hi, ?_, fun t h => ⟨?_, ?_⟩, fun t h => ?_, ?_, ?_, ?_⟩
  · show dilation r⁻¹ (q.chart (pt z)) = _
    rw [N17_2Chart.chart_pt hU hq.2.2.2.2.1 hz, dil_pt]
  · rintro _ ⟨z, hz, rfl⟩
    have h := dom_in hq (hq.2.2.2.2.1.1.1.1.2.2.1.mapsTo hz)
    exact ⟨(dil_half hr').2 h.1, fun a => h.2 (hmem.1 a)⟩
  · have hb : q.chart (realPt t) ∈ q.base := ⟨_, ⟨t, h, rfl⟩, rfl⟩
    exact fun a => Set.disjoint_left.1 (N6_6Compose.base_off hq) hb ((dil_half hr').1 a)
  · have hb : q.chart (realPt t) ∈ q.base := ⟨_, ⟨t, h, rfl⟩, rfl⟩
    exact fun a => Set.disjoint_left.1 hq.2.2.2.2.2.2.1 hb (hmem.1 a)
  · refine hmem.2 (N6_6Compose.opp_mem hq ?_)
    have hx : 0 < q.side.opp.sign * t := h
    rw [N6_6.opp_sign, neg_mul] at hx
    exact neg_pos.1 hx
  · refine hmem.2 ?_
    rw [show realPt 0 = pt 0 by simp [realPt], chart_zero hq]
    exact N9_8.run_mem_trace _ _
  · refine hmem.2 ?_
    rw [chart_pole hq]
    exact N9_8.run_mem_trace _ _
  · show dilation r⁻¹ (q.chart _) = _
    rw [hm, N61_1.dilation_realPt]
    congr 1
    field_simp

section Mark
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
local instance : CompactSpace BankDomain := isCompact_iff_compactSpace.mp isClosed_closure.isCompact

/-- The chart at the wall mark `σ.sign * r`. -/
def markChart (σ : Side) (r : ℝ) (c : Curve) : BankMap :=
  if h : 0 < r then
    (⟨dilation r, N17_2Rev.continuous_dilation h⟩ : C(Sph, Sph)).comp
      (wallChart σ (c.map (dilation r⁻¹)))
  else wallChart σ c

theorem measurable_markChart (σ : Side) (r : ℝ) : Measurable (markChart σ r) := by
  by_cases h : 0 < r
  · have e : markChart σ r = fun c => (⟨dilation r, N17_2Rev.continuous_dilation h⟩ : C(Sph, Sph)).comp
        (wallChart σ (c.map (dilation r⁻¹))) := funext fun c => dite_eq_left h
    rw [e]
    exact (ContinuousMap.continuous_postcomp _).measurable.comp ((measurable_wallChart σ).comp
      (N17_2Chart.continuous_mapCurve (N17_2Rev.continuous_dilation (inv_pos.2 h))).measurable)
  · have e : markChart σ r = wallChart σ := funext fun c => dite_eq_right h
    rw [e]
    exact measurable_wallChart σ

theorem markChart_spec (hc : Good c) {r : ℝ} (hr : 0 < r) (hq : N9_8.ispec c (σ.sign * r) q) :
    q.side = σ ∧ EqOn (fillChart (markChart σ r c)) q.chart (closure half) := by
  have hr' := inv_pos.2 hr
  have hs : q.side = σ := N6_6.side_eq_of_sign (N6_6.ispec_sign hq) (by
    rw [← mul_assoc, N6_6.sign_mul_self, one_mul]; exact hr)
  refine ⟨hs, ?_⟩
  have hg := good_dil hc hr'
  have hn : realPt σ.sign ∉ (c.map (dilation r⁻¹)).trace := by
    rw [N7_1C.trace_map c (N17_2Rev.continuous_dilation hr')]
    rintro ⟨z, hz, he⟩
    have e : z = realPt (σ.sign * r) := by
      rw [← dil_dil hr.ne' z, he, N61_1.dilation_realPt, mul_comm]
    exact Set.disjoint_left.1 hq.1.2.2.2.2.2.2.1 (e ▸ hq.2.1) hz
  obtain ⟨p', hp'⟩ := N6_6Pocket.exists_ispec hg.1 hg.2.1 hg.2.2.1 hg.2.2.2 hn
  obtain ⟨h1, h2⟩ := wallChart_and_fit hp'
  have h3 := fit_dil hq.1 hr (by rw [hq.2.2.1, hs])
  rw [hs] at h3
  intro z hz
  rw [fill_at _ hz, markChart, dite_eq_left hr]
  show dilation r (wallChart σ _ ⟨z, hz⟩) = _
  rw [← fill_at _ hz, h1 hz, h2.unique h3 hz]
  exact dil_dil hr.ne' _

/-- **The mark chart of any pocket whose base contains the mark.** -/
theorem exists_mark (hc : Good c) (hp : p.ofChord c) {r : ℝ} (hr : 0 < r)
    (hb : realPt (σ.sign * r) ∈ p.base) :
    ∃ q : Pocket, q.ofChord c ∧ q.side = σ ∧ q.dom = p.dom ∧
      EqOn (fillChart (markChart σ r c)) q.chart (closure half) := by
  have hn : realPt (σ.sign * r) ∉ c.trace := fun h => Set.disjoint_left.1 hp.2.2.2.2.2.2.1 hb h
  obtain ⟨q, hq⟩ := N6_6Pocket.exists_ispec hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 hn
  obtain ⟨h1, h2⟩ := markChart_spec hc hr hq
  exact ⟨q, hq.1, h1, dom_of_base hq.1 hp hq.2.1 hb, h2⟩

end Mark

end IGBlueprint.Lib.N5_3Fin
