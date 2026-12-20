import IGBlueprint.Lib.N3_2ChartData

/-! The image of a witnessed chart is relatively closed in the complement.
This determines the image from the marked point, then the two banks determine
the chart. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace IGBlueprint.Lib.N3_2
open IGBlueprint N6_6Region

structure Fit (c : Curve) (s : Side) (f : SphereMap) : Prop where
  ext : Extended f half (f '' half)
  inj : InjOn f (closure half)
  inside : f '' half ⊆ half \ c.trace
  shore : ∀ t ∈ s.ray, f (realPt t) ∉ half ∧ f (realPt t) ∉ c.trace
  opposite : ∀ t ∈ s.opp.ray, f (realPt t) ∈ c.trace
  entry : f (realPt 0) ∈ c.trace
  exit : f pole ∈ c.trace
  mark : f (realPt s.sign) = realPt s.sign

variable {s : Side} {c : Curve} {f g : SphereMap}

theorem Fit.rel_closed (h : Fit c s f) :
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

theorem Fit.unique (h : Fit c s f) (k : Fit c s g) : EqOn f g (closure half) := by
  have hs : s.sign ∈ s.ray := by
    change 0 < s.sign * s.sign
    rw [N6_6.sign_mul_self];norm_num
  have hn := (h.shore _ hs).2
  rw [h.mark] at hn
  have hb {F : SphereMap} (a : Fit c s F) : realPt s.sign ∈ closure (F '' half) := by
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

theorem open_upper_image {u : ℂ → ℂ} (hd : DifferentiableOn ℂ u H) (hi : InjOn u H) :
    IsOpen (u '' H) := by
  have hH : IsPreconnected H := (convex_halfSpace_im_gt 0).isPreconnected
  rcases (hd.analyticOnNhd N1_1.isOpen_H).is_constant_or_isOpen hH with ⟨w,hw⟩ | ho
  · have h₁ : Complex.I ∈ H := by change 0 < Complex.I.im;simp
    have h₂ : 2 * Complex.I ∈ H := by change 0 < (2 * Complex.I).im;simp
    have he := congrArg Complex.im (hi h₁ h₂ ((hw _ h₁).trans (hw _ h₂).symm))
    norm_num at he
  · exact ho _ Subset.rfl N1_1.isOpen_H

theorem ext_of_upper {u : ℂ → ℂ} (hd : DifferentiableOn ℂ u H)
    (he : ∀ z ∈ H, f (pt z) = pt (u z))
    (hc : ContinuousOn f (closure half)) (hi : InjOn f (closure half)) :
    Extended f half (f '' half) := by
  have hI : InjOn u H := fun z hz w hw e =>
    OnePoint.coe_injective (hi (subset_closure (N6_6.pt_mem_half hz))
      (subset_closure (N6_6.pt_mem_half hw)) (show f (pt z) = f (pt w) by rw [he _ hz,he _ hw,e]))
  have hO : IsOpen (f '' half) := by
    have h : f '' half = pt '' (u '' H) := by
      unfold half
      rw [image_image,image_image]
      exact image_congr he
    rw [h]
    exact OnePoint.isOpenMap_coe _ (open_upper_image hd hI)
  have hR := N1_2.isRegion_half
  have hfc := hc.mono (show half ⊆ closure half from subset_closure)
  refine ⟨⟨hR,⟨hO,hR.2.image f hfc⟩,⟨mapsTo_image _ _,hi.mono subset_closure,
    surjOn_image _ _⟩,hfc,?_⟩,hc⟩
  intro z hz _
  have hz' : z ∈ H := N6_6.mem_of_pt_mem_half hz
  refine (hd.differentiableAt (N1_1.isOpen_H.mem_nhds hz')).congr_of_eventuallyEq ?_
  filter_upwards [N1_1.isOpen_H.mem_nhds hz'] with w hw
  change value (f (pt w)) = u w
  rw [he _ hw];rfl

theorem datum_fit {w : ChartData} (h : w ∈ chartDataSet s) :
    Fit (Curve.ofRaw w.1) s (fillChart w.2.1) := by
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

end IGBlueprint.Lib.N3_2
