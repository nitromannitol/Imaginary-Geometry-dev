import IGBlueprint.Lib.N3_2ChartUnique

/-! Select the whole continuous chart at a signed wall mark. The chosen
version works simultaneously for every holder admitting a normalized pocket. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace IGBlueprint.Lib.N3_2
open IGBlueprint
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
local instance : CompactSpace BankDomain := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
local instance : LocallyCompactSpace H := N1_1.isOpen_H.locallyCompactSpace

theorem select_data (s : Side) :
    ∃ g : Curve → BankMap, Measurable g ∧ ∀ w ∈ chartDataSet s, w.2.1 = g (Curve.ofRaw w.1) := by
  let ψ := fun c : Curve => Classical.epsilon (fun F : BankMap => Fit c s (fillChart F))
  apply AeFactor.exists_factor (ψ := ψ)
    (CurveBorel.continuous_ofRaw.measurable.comp measurable_fst) measurable_snd.fst
    (chartDataSet_borel s)
  intro w hw
  have hf := datum_fit hw
  have hk : Fit (Curve.ofRaw w.1) s (fillChart (ψ (Curve.ofRaw w.1))) :=
    Classical.epsilon_spec (p := fun F : BankMap => Fit (Curve.ofRaw w.1) s (fillChart F)) ⟨w.2.1,hf⟩
  exact ContinuousMap.ext fun z => (fill_at _ z.2).symm.trans
    ((hf.unique hk z.2).trans (fill_at _ z.2))

def wallChart (s : Side) : Curve → BankMap := (select_data s).choose

theorem measurable_wallChart (s : Side) : Measurable (wallChart s) :=
  (select_data s).choose_spec.1

theorem wallChart_and_fit {c : Curve} {p : Pocket} {s : Side}
    (hp : N9_8.ispec c s.sign p) :
    EqOn (fillChart (wallChart s c)) p.chart (closure half) ∧ Fit c s p.chart := by
  have hs : p.side = s := N6_6.side_eq_of_sign (N6_6.ispec_sign hp)
    (by rw [N6_6.sign_mul_self];norm_num)
  have hc := hp.1.2.2.2.2.1.1.1.2
  let f : BankMap := ⟨_,continuousOn_iff_continuous_restrict.1 hc⟩
  have he (z : H) : f (upperPt z) = pt (localCoord p.chart z) :=
    N17_2Chart.chart_pt (fun a =>
      N17_2Comp.pole_not_mem_half (N6_6Region.dom_in hp.1 a).1) hp.1.2.2.2.2.1 z.2
  have hd : DifferentiableOn ℂ (localCoord p.chart) H :=
    (N17_2Chart.conformal (fun a => N17_2Comp.pole_not_mem_half
      (N6_6Region.dom_in hp.1 a).1) hp.1.2.2.2.2.1).1
  let u : UpperMap := ⟨_,continuousOn_iff_continuous_restrict.1 hd.continuousOn⟩
  have hraw : range c.rep = c.trace := (N7_1C.trace_eq_range c).symm
  have hi (z : H) : f (upperPt z) ∈ half \ c.trace := N6_6Region.dom_in hp.1
    (hp.1.2.2.2.2.1.1.1.1.2.2.1.mapsTo (N6_6.pt_mem_half z.2))
  have hb (t : s.ray) : f (wallPt t) ∈ p.base :=
    ⟨_,⟨(t : ℝ),show t.val ∈ p.side.ray by rw [hs];exact t.2,rfl⟩,rfl⟩
  have h : (c.rep,f,u) ∈ chartDataSet s := by
    change Function.Injective f ∧ DifferentiableOn ℂ (upperVal u) H ∧ _
    refine ⟨fun x y h => Subtype.ext (hp.1.2.2.2.2.1.2 x.2 y.2 h),
      hd.congr (fun z hz => dif_pos hz),he,fun z => (hi z).1,?_,?_,?_,?_,?_,?_,?_⟩
    · intro z
      change f (upperPt z) ∉ range c.rep
      rw [hraw];exact (hi z).2
    · intro t
      exact fun hx => Set.disjoint_left.1 (N6_6Compose.base_off hp.1) (hb t) hx
    · intro t
      change f (wallPt t) ∉ range c.rep
      rw [hraw];exact Set.disjoint_left.1 hp.1.2.2.2.2.2.2.1 (hb t)
    · intro t
      change p.chart (realPt t) ∈ range c.rep
      rw [hraw]
      apply N6_6Compose.opp_mem hp.1
      have hx : 0 < s.opp.sign * t.val := t.2
      rw [N6_6.opp_sign,neg_mul] at hx
      rw [hs];exact neg_pos.1 hx
    · change p.chart (realPt 0) ∈ range c.rep
      rw [hraw,show realPt 0 = pt 0 by simp [realPt],hp.1.2.2.2.2.1.1.2.1]
      exact N9_8.run_mem_trace _ _
    · change p.chart pole ∈ range c.rep
      rw [hraw,hp.1.2.2.2.2.1.1.2.2]
      exact N9_8.run_mem_trace _ _
    · have e := hp.2.2.1
      rw [hs] at e
      exact e
  have hsel : f = wallChart s (Curve.ofRaw c.rep) := (select_data s).choose_spec.2 _ h
  rw [N17_2Chart.ofRaw_rep] at hsel
  rw [← hsel]
  refine ⟨fun _ hz => fill_at f hz,?_⟩
  have a := datum_fit h
  have b : fillChart f = p.chart := by
    funext z
    by_cases hz : z ∈ closure half
    · exact fill_at f hz
    · rw [fillChart,dif_neg hz,hp.2.2.2.1 _ hz]
  rw [N17_2Chart.ofRaw_rep,b] at a
  exact a

theorem wallChart_spec {c : Curve} {p : Pocket} {s : Side}
    (hp : N9_8.ispec c s.sign p) :
    EqOn (fillChart (wallChart s c)) p.chart (closure half) := by
  exact (wallChart_and_fit hp).1

end IGBlueprint.Lib.N3_2
