import IGBlueprint.Lib.N3_2Select

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace IGBlueprint.Lib.N5_3
open IGBlueprint N3_2 N6_6Region
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
local instance : CompactSpace BankDomain := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
local instance : LocallyCompactSpace H := N1_1.isOpen_H.locallyCompactSpace

def chartDataAt (s : Side) (x : ℝ) : Set ChartData :=
  {w | Function.Injective w.2.1 ∧
    DifferentiableOn ℂ (upperVal w.2.2) H ∧
    (∀ z : H, w.2.1 (upperPt z) = pt (w.2.2 z)) ∧
    (∀ z : H, w.2.1 (upperPt z) ∈ half) ∧
    (∀ z : H, w.2.1 (upperPt z) ∉ range w.1) ∧
    (∀ t : s.ray, w.2.1 (wallPt t) ∉ half) ∧
    (∀ t : s.ray, w.2.1 (wallPt t) ∉ range w.1) ∧
    (∀ t : s.opp.ray, w.2.1 (wallPt t) ∈ range w.1) ∧
    w.2.1 (wallPt 0) ∈ range w.1 ∧
    w.2.1 ⟨pole,N17_2Chart.pole_mem⟩ ∈ range w.1 ∧
    w.2.1 (wallPt s.sign) = realPt x}

theorem chartDataAt_borel (s : Side) (x : ℝ) : MeasurableSet (chartDataAt s x) := by
  letI : LocallyCompactSpace s.ray := (ray_open s).locallyCompactSpace
  letI : LocallyCompactSpace s.opp.ray := (ray_open s.opp).locallyCompactSpace
  unfold chartDataAt
  simp only [setOf_and]
  refine (bankMap_injective.preimage measurable_snd.fst).inter
    ((analytic_closed.measurableSet.preimage measurable_snd.snd).inter
      ((all_closed ?_).inter ((all_open ?_).inter ((all_open ?_).inter
        ((all_closed ?_).inter ((all_open ?_).inter ((all_closed ?_).inter
          ((closed_hits ?_ ?_).measurableSet.inter ((closed_hits ?_ ?_).measurableSet.inter
            (isClosed_eq (by fun_prop) continuous_const).measurableSet)))))))))
  · intro z
    exact isClosed_eq (by fun_prop) (OnePoint.continuous_coe.comp (by fun_prop))
  · exact N1_1.isOpen_half.preimage (by fun_prop)
  · exact (closed_hits (f := fun w : ChartData × H => w.1.1)
      (g := fun w => w.1.2.1 (upperPt w.2)) (by fun_prop) (by fun_prop)).isOpen_compl
  · intro t
    exact (N1_1.isOpen_half.preimage (by fun_prop : Continuous
      fun w : ChartData => w.2.1 (wallPt t))).isClosed_compl
  · exact (closed_hits (f := fun w : ChartData × s.ray => w.1.1)
      (g := fun w => w.1.2.1 (wallPt w.2)) (by fun_prop) (by fun_prop)).isOpen_compl
  · intro t
    exact closed_hits (f := fun w : ChartData => w.1) (g := fun w => w.2.1 (wallPt t))
      (by fun_prop) (by fun_prop)
  all_goals fun_prop

structure FitAt (c : Curve) (s : Side) (x : ℝ) (f : SphereMap) : Prop where
  ext : Extended f half (f '' half)
  inj : InjOn f (closure half)
  inside : f '' half ⊆ half \ c.trace
  shore : ∀ t ∈ s.ray, f (realPt t) ∉ half ∧ f (realPt t) ∉ c.trace
  opposite : ∀ t ∈ s.opp.ray, f (realPt t) ∈ c.trace
  entry : f (realPt 0) ∈ c.trace
  exit : f pole ∈ c.trace
  mark : f (realPt s.sign) = realPt x

variable {s : Side} {x : ℝ} {c : Curve} {f g : SphereMap}

theorem FitAt.rel_closed (h : FitAt c s x f) :
    closure (f '' half) ∩ (half \ c.trace) ⊆ f '' half := by
  have hc : closure (f '' half) ⊆ f '' closure half :=
    closure_minimal (image_mono subset_closure)
      (isClosed_closure.isCompact.image_of_continuousOn h.ext.2).isClosed
  rintro y ⟨hy,hw,hn⟩
  obtain ⟨x,hx,rfl⟩ := hc hy
  by_cases hm : x ∈ half
  · exact ⟨x,hm,rfl⟩
  by_cases hp : x = pole
  · exact (hn (hp.symm ▸ h.exit)).elim
  obtain ⟨t,rfl⟩ := N4_5B.frontier_real ⟨hx,hm⟩ hp
  by_cases ht : t = 0
  · subst t;exact (hn h.entry).elim
  rcases N4_5H.ray_cases s ht with h' | h'
  · exact ((h.shore t h').1 hw).elim
  · exact (hn (h.opposite t h')).elim

theorem FitAt.unique (h : FitAt c s x f) (k : FitAt c s x g) : EqOn f g (closure half) := by
  have hs : s.sign ∈ s.ray := by
    change 0 < s.sign * s.sign
    rw [N6_6.sign_mul_self];norm_num
  have hn := (h.shore _ hs).2
  rw [h.mark] at hn
  have hb {F : SphereMap} (a : FitAt c s x F) : realPt x ∈ closure (F '' half) := by
    have h' := a.ext.2.image_closure (mem_image_of_mem F (N9_8.realPt_mem_closure_half s.sign))
    rwa [a.mark] at h'
  have e := region_at h.ext.1.2.1 k.ext.1.2.1 h.inside k.inside h.rel_closed k.rel_closed
    hn (hb h) (hb k)
  have hg := k.ext
  rw [← e] at hg
  have ho (t : ℝ) (ht : s.sign * t < 0) : t ∈ s.opp.ray := by
    change 0 < s.opp.sign * t
    rw [N6_6.opp_sign,neg_mul]
    exact neg_pos.2 ht
  refine N6_6.eqOn_of_signs (T := c.trace) (N6_6.sign_mul_self s) h.ext hg k.inj
    (fun _ hu hp => N17_2Comp.pole_not_mem_half (hp ▸ (h.inside hu).1))
    (fun t ht => (h.shore t ht).2) (fun t ht => h.opposite t (ho t ht))
    (fun t ht => (k.shore t ht).2) (fun t ht => k.opposite t (ho t ht)) ?_
    (h.mark.trans k.mark.symm)
  simpa [realPt] using k.entry

theorem datum_fit_at {s : Side} {x : ℝ} {w : ChartData} (h : w ∈ chartDataAt s x) :
    FitAt (Curve.ofRaw w.1) s x (fillChart w.2.1) := by
  obtain ⟨hi,hd,he,hm,hc,hs,hn,ho,h₀,h₁,hσ⟩ := h
  have h' := fill_inj hi
  have e : ∀ z ∈ H, fillChart w.2.1 (pt z) = pt (upperVal w.2.2 z) := by
    intro z hz
    rw [fill_at _ (subset_closure (N6_6.pt_mem_half hz)),upperVal,dif_pos hz]
    exact he ⟨z,hz⟩
  refine ⟨ext_of_upper hd e (fill_cont _) h',?_,?_,?_,?_,?_,?_,?_⟩
  · exact h'
  · rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    rw [N19_2.trace_ofRaw,fill_at _ (subset_closure (N6_6.pt_mem_half hz))]
    exact ⟨hm ⟨z,hz⟩,hc ⟨z,hz⟩⟩
  · intro t ht
    rw [N19_2.trace_ofRaw,fill_at _ (N9_8.realPt_mem_closure_half t)]
    exact ⟨hs ⟨t,ht⟩,hn ⟨t,ht⟩⟩
  · intro t ht
    rw [N19_2.trace_ofRaw,fill_at _ (N9_8.realPt_mem_closure_half t)]
    exact ho ⟨t,ht⟩
  · rw [N19_2.trace_ofRaw,fill_at _ (N9_8.realPt_mem_closure_half 0)];exact h₀
  · rw [N19_2.trace_ofRaw,fill_at _ N17_2Chart.pole_mem];exact h₁
  · rw [fill_at _ (N9_8.realPt_mem_closure_half s.sign)];exact hσ

theorem select_data_at (s : Side) (x : ℝ) :
    ∃ g : Curve → BankMap, Measurable g ∧ ∀ w ∈ chartDataAt s x, w.2.1 = g (Curve.ofRaw w.1) := by
  let ψ := fun c : Curve => Classical.epsilon (fun F : BankMap => FitAt c s x (fillChart F))
  apply AeFactor.exists_factor (ψ := ψ)
    (CurveBorel.continuous_ofRaw.measurable.comp measurable_fst) measurable_snd.fst
    (chartDataAt_borel s x)
  intro w hw
  have hf := datum_fit_at hw
  have hk : FitAt (Curve.ofRaw w.1) s x (fillChart (ψ (Curve.ofRaw w.1))) :=
    Classical.epsilon_spec (p := fun F : BankMap => FitAt (Curve.ofRaw w.1) s x (fillChart F)) ⟨w.2.1,hf⟩
  exact ContinuousMap.ext fun z => (fill_at _ z.2).symm.trans
    ((hf.unique hk z.2).trans (fill_at _ z.2))

def wallChartAt (s : Side) (x : ℝ) : Curve → BankMap := (select_data_at s x).choose

theorem measurable_wallChartAt (s : Side) (x : ℝ) : Measurable (wallChartAt s x) :=
  (select_data_at s x).choose_spec.1

theorem wallChartAt_and_fit {c : Curve} {p : Pocket} {s : Side} {x : ℝ} (hx : x ∈ s.ray)
    (hp : N9_8.ispec c x p) :
    EqOn (fillChart (wallChartAt s x c)) p.chart (closure half) ∧ FitAt c s x p.chart := by
  have hs : p.side = s := N6_6.side_eq_of_sign (N6_6.ispec_sign hp)
    hx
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
  have h : (c.rep,f,u) ∈ chartDataAt s x := by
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
  have hsel : f = wallChartAt s x (Curve.ofRaw c.rep) := (select_data_at s x).choose_spec.2 _ h
  rw [N17_2Chart.ofRaw_rep] at hsel
  rw [← hsel]
  refine ⟨fun _ hz => fill_at f hz,?_⟩
  have a := datum_fit_at h
  have b : fillChart f = p.chart := by
    funext z
    by_cases hz : z ∈ closure half
    · exact fill_at f hz
    · rw [fillChart,dif_neg hz,hp.2.2.2.1 _ hz]
  rw [N17_2Chart.ofRaw_rep,b] at a
  exact a

theorem wallChartAt_spec {c : Curve} {p : Pocket} {s : Side} {x : ℝ} (hx : x ∈ s.ray)
    (hp : N9_8.ispec c x p) :
    EqOn (fillChart (wallChartAt s x c)) p.chart (closure half) := by
  exact (wallChartAt_and_fit hx hp).1


end IGBlueprint.Lib.N5_3
