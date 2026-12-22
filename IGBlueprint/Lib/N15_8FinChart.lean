import IGBlueprint.Lib.N15_8FinRegion
import IGBlueprint.Lib.N15_8FinInn
import IGBlueprint.Lib.N15_6Q

/-!
# Node 15.8: the regions of the charts

`region_off`: the image of a region off `c` under a chart of a region off `A` is a region off
`A ∪ F(c)`, relatively closed there. `Inc`: the chart `incomingChart r` of the pocket of a landed path
over `-1`, on the three parts of the real line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N15_8Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N17_2Chart
open IGBlueprint.Lib.N5_3Fin (Good)

local notation "I" => unitInterval

theorem not_pole_half : pole ∉ half := N17_2Comp.pole_not_mem_half

theorem strip_up : StripChart up half (realPt 1) pole := by
  have hb : BijOn up half half := ⟨fun _ => up_half, inj_up.injOn, fun q hq =>
    ⟨down q, N5_2L.translate_half (by simp) hq, up_down q⟩⟩
  refine ⟨⟨⟨⟨N1_2.isRegion_half, N1_2.isRegion_half, hb, cont_up.continuousOn, fun z _ _ => ?_⟩,
    cont_up.continuousOn⟩, up_zero, up_pole⟩, inj_up.injOn⟩
  exact (differentiableAt_id.add_const (((1 : ℝ) : ℂ)))

/-- **A strip chart after a chart continuous up to the boundary.** -/
theorem strip_chord_comp {f g : SphereMap} {U V : Region} {x y x' y' : Sph} (hU : pole ∉ U)
    (hf : StripChart f U x y) (hg : ChordChart g V x' y') (hV : V ⊆ half) :
    ChordChart (f ∘ g) (f '' V) (f x') (f y') := by
  have hgU := hg.1.1
  have hfU := hf.1.1.1
  have hgm : MapsTo g (closure half) (closure half) := by
    have h2 := (show MapsTo g half (closure half) from fun z hz =>
      subset_closure (hV (hgU.2.2.1.mapsTo hz))).closure_of_continuousOn hg.1.2
    rwa [closure_closure] at h2
  have hne : ∀ {z : ℂ}, 0 < z.im → g (pt z) ≠ pole := fun hz h =>
    not_pole_half (hV (h ▸ hgU.2.2.1.mapsTo (mem_half.2 hz)))
  have hgp : ∀ {z : ℂ}, 0 < z.im → g (pt z) = pt (localCoord g z) := fun hz =>
    (pt_value (hne hz)).symm
  refine ⟨⟨⟨hgU.1, ⟨N17_2Comp.isOpen_image hU hf hgU.2.1.1 hV,
      hgU.2.1.2.image f (hfU.2.2.2.1.mono hV)⟩,
      (hfU.2.2.1.injOn.mono hV).bijOn_image.comp hgU.2.2.1,
      hfU.2.2.2.1.comp hgU.2.2.2.1 (fun z hz => hV (hgU.2.2.1.mapsTo hz)), ?_⟩,
      hf.1.1.2.comp hg.1.2 hgm⟩, ?_, ?_⟩
  · intro z hz _
    have hz' : 0 < z.im := mem_half.1 hz
    have hGz : 0 < (localCoord g z).im := by
      have h := hV (hgU.2.2.1.mapsTo hz)
      rw [hgp hz'] at h
      exact mem_half.1 h
    have hGd := hgU.2.2.2.2 z hz (hne hz')
    have hFd := hfU.2.2.2.2 (localCoord g z) (mem_half.2 hGz) (chart_ne_pole hU hf hGz)
    refine (hFd.comp z hGd).congr_of_eventuallyEq ?_
    filter_upwards [N1_1.isOpen_H.mem_nhds hz'] with w hw
    show value (f (g (pt w))) = value (f (pt (localCoord g w)))
    rw [← hgp hw]
  · show f (g (pt 0)) = f x'
    rw [hg.2.1]
  · show f (g pole) = f y'
    rw [hg.2.2]

/-- A component is relatively closed. -/
theorem comp_closed {A U : Set Sph} (h : IsComp A U) : U ⊆ A ∧ closure U ∩ A ⊆ U := by
  obtain ⟨z, hz, rfl⟩ := h
  refine ⟨connectedComponentIn_subset _ _, ?_⟩
  refine IsPreconnected.subset_connectedComponentIn ?_
    ⟨subset_closure (mem_connectedComponentIn hz), hz⟩ inter_subset_right
  exact isPreconnected_connectedComponentIn.subset_closure
    (fun w hw => ⟨subset_closure hw, connectedComponentIn_subset _ _ hw⟩) inter_subset_left

/-- **The image of a region off `c` under a chart of a region off `A`.** -/
theorem region_off {F : SphereMap} (hF : ContinuousOn F (closure half)) (hi : InjOn F (closure half))
    {A c V : Set Sph} (h1 : F '' half ⊆ half \ A) (h2 : closure (F '' half) ∩ (half \ A) ⊆ F '' half)
    (hc : c ⊆ closure half) (h3 : V ⊆ half \ c) (h4 : closure V ∩ (half \ c) ⊆ V) :
    F '' V ⊆ half \ (A ∪ F '' c) ∧ closure (F '' V) ∩ (half \ (A ∪ F '' c)) ⊆ F '' V := by
  have hVh : V ⊆ half := h3.trans sdiff_subset
  constructor
  · rintro _ ⟨z, hz, rfl⟩
    have h5 := h1 ⟨z, hVh hz, rfl⟩
    refine ⟨h5.1, ?_⟩
    rintro (h6 | ⟨w, hw, he⟩)
    · exact h5.2 h6
    · exact (h3 hz).2 (hi (hc hw) (subset_closure (hVh hz)) he ▸ hw)
  · rintro z ⟨hz, hzh, hzT⟩
    have h5 : z ∈ F '' half := h2 ⟨closure_mono (image_mono hVh) hz, hzh, fun h => hzT (Or.inl h)⟩
    have hK : IsCompact (F '' closure V) :=
      isClosed_closure.isCompact.image_of_continuousOn (hF.mono (closure_mono hVh))
    obtain ⟨w, hw, rfl⟩ := closure_minimal (image_mono subset_closure) hK.isClosed hz
    obtain ⟨w', hw', he⟩ := h5
    have e : w' = w := hi (subset_closure hw') (closure_mono hVh hw) he
    subst e
    exact ⟨w', h4 ⟨hw, hw', fun h => hzT (Or.inr ⟨w', h, rfl⟩)⟩, rfl⟩

/-- The charts of the two pockets are strip charts of relatively closed regions. -/
theorem Out.strip {x : Curve} {p : Pocket} (h : Out x p) :
    StripChart (out x) (out x '' half) (realPt 1) (out x pole) ∧ out x '' half ⊆ half \ x.trace ∧
      closure (out x '' half) ∩ (half \ x.trace) ⊆ out x '' half := by
  have hp := h.spec.1
  have hd : pole ∉ onSphere p.dom := by
    rintro ⟨z, -, hz⟩
    exact OnePoint.coe_ne_infty z hz
  have h1 := N17_2Comp.stripChart_comp hd hp.2.2.2.2.1 strip_up Subset.rfl
  have e : out x '' half = onSphere p.dom := by
    rw [h.eq, image_comp, strip_up.1.1.1.2.2.1.image_eq, N9_8.image_half hp]
  refine ⟨?_, ?_, ?_⟩
  · rw [← h.eq, N9_8.image_half hp, ← e] at h1
    have h2 := h.zero
    have h3 : p.chart (realPt 1) = realPt 1 := by
      rw [h.eq] at h2
      rwa [show (p.chart ∘ up) (pt 0) = p.chart (up (pt 0)) from rfl, up_zero] at h2
    have h4 : p.chart pole = out x pole := by rw [h.eq]; show _ = p.chart (up pole); rw [up_pole]
    rwa [h3, h4] at h1
  · rw [e]; exact N6_6Region.dom_in hp
  · rw [e]; exact N6_6Region.dom_closed hp

theorem up_strip {f : SphereMap} {U : Region} {a b : Sph} (h : StripChart f U a b) (hU : U ⊆ half) :
    StripChart (up ∘ f) (up '' U) (up a) (up b) :=
  N17_2Comp.stripChart_comp not_pole_half strip_up h hU

theorem trace_map_up (y : Curve) : (y.map up).trace = up '' y.trace := N6_3Fin.map_trace_of cont_up _

/-- **The floor of a left pocket over `-1` begins at the root**, if the holder misses `[-1,0)`. -/
theorem root_of {c : Curve} {p : Pocket} (hp : p.ofChord c) (hs : p.side = .left)
    (h1 : p.chart (realPt (-1)) = realPt (-1)) (hc : ∀ t ∈ Ico (-1 : ℝ) 0, realPt t ∉ c.trace) :
    p.chart (pt 0) = pt 0 := by
  have hray : ∀ {u : ℝ}, u < 0 → u ∈ p.side.ray := fun {u} hu => by
    show 0 < p.side.sign * u
    rw [hs]
    show 0 < (-1 : ℝ) * u
    linarith
  have h2 : p.atReal (-1) = -1 :=
    N9_8.realPt_injective ((N5_3Fin.coord_base hp (hray (by norm_num))).1.symm.trans h1)
  have hcl : IsClosed (realPt '' Icc (-1) 0) := (isCompact_Icc.image contReal).isClosed
  have hcp : ContinuousOn p.chart (closure half) := hp.2.2.2.2.1.1.1.2
  have hlim : Tendsto (fun u : ℝ => p.chart (realPt u)) (𝓝[<] 0) (𝓝 (p.chart (pt 0))) := by
    have h3 : Tendsto realPt (𝓝[<] 0) (𝓝[closure half] (realPt 0)) :=
      tendsto_nhdsWithin_iff.2 ⟨contReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        Eventually.of_forall N9_8.realPt_mem_closure_half⟩
    exact (hcp _ (N9_8.realPt_mem_closure_half 0)).tendsto.comp h3
  have hm : p.chart (pt 0) ∈ realPt '' Icc (-1) 0 := by
    refine hcl.mem_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 0 by norm_num)] with u hu
    have h4 := N5_3Fin.coord_base hp (hray hu.2)
    have h5 := N5_3Fin.atReal_mono hp (hray (by norm_num)) (hray hu.2) hu.1
    rw [h2] at h5
    have h6 : 0 < p.side.sign * p.atReal u := h4.2.2
    rw [hs] at h6
    have h7 : 0 < (-1 : ℝ) * p.atReal u := h6
    exact ⟨p.atReal u, ⟨h5.le, by linarith⟩, h4.1.symm⟩
  obtain ⟨t, ht, he⟩ := hm
  rcases ht.2.lt_or_eq with h | h
  · refine absurd ?_ (hc t ⟨ht.1, h⟩)
    rw [he, N5_3Fin.chart_zero hp]
    exact N9_8.run_mem_trace c _
  · rw [← he, h]; rfl

/-- The chart ends at the root of the second line. -/
theorem Inn.end {y : Curve} {p : Pocket} (h : Inn y p) (hav : ∀ t ∈ Ico (-1 : ℝ) 0, realPt t ∉ y.trace) :
    inn y pole = pt 0 := by
  rw [h.eq]
  show p.chart (turn pole) = _
  rw [turn_pole]
  refine root_of h.spec.1 h.side ?_ hav
  have := h.spec.2.2.1
  rwa [h.sign] at this

theorem Inn.strip {y : Curve} {p : Pocket} (h : Inn y p)
    (hav : ∀ t ∈ Ico (-1 : ℝ) 0, realPt t ∉ y.trace) :
    StripChart (up ∘ inn y) ((up ∘ inn y) '' half) (pt 0) (realPt 1) ∧
      (up ∘ inn y) '' half ⊆ half \ (y.map up).trace ∧
      closure ((up ∘ inn y) '' half) ∩ (half \ (y.map up).trace) ⊆ (up ∘ inn y) '' half := by
  have hp := h.spec.1
  have hd : pole ∉ onSphere p.dom := by
    rintro ⟨z, -, hz⟩
    exact OnePoint.coe_ne_infty z hz
  have h1 := N17_2Comp.stripChart_comp hd (DefectA03.stripChart_exchange hp.2.2.2.2.1) strip_up
    Subset.rfl
  have hi : inn y = p.chart ∘ exchange ∘ up := h.eq
  have e : inn y '' half = onSphere p.dom := by
    rw [hi, ← Function.comp_assoc, image_comp, strip_up.1.1.1.2.2.1.image_eq, image_comp,
      DefectA03.bijOn_exchange.image_eq, N9_8.image_half hp]
  have e1 : (up ∘ inn y) '' half = up '' onSphere p.dom := by rw [image_comp, e]
  have hdh : onSphere p.dom ⊆ half := (N6_6Region.dom_in hp).trans sdiff_subset
  have h2 : StripChart (inn y) (onSphere p.dom) (inn y (pt 0)) (inn y pole) := by
    have h3 : (p.chart ∘ exchange) '' half = onSphere p.dom := by
      rw [image_comp, DefectA03.bijOn_exchange.image_eq, N9_8.image_half hp]
    rw [h3, Function.comp_assoc, ← hi] at h1
    refine ⟨⟨h1.1.1, rfl, rfl⟩, h1.2⟩
  have h4 := up_strip h2 hdh
  have h5 : up (inn y pole) = realPt 1 := by
    rw [h.end hav, up_zero]
  have h6 : up (inn y (pt 0)) = pt 0 := h.pzero
  rw [h5, h6] at h4
  rw [e1, trace_map_up]
  refine ⟨h4, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨up_half (hdh hz), ?_⟩
    rintro ⟨w, hw, he⟩
    exact (N6_6Region.dom_in hp hz).2 (inj_up he ▸ hw)
  · rintro z ⟨hz, hzh, hzT⟩
    refine ⟨down z, N6_6Region.dom_closed hp ⟨?_, ?_, fun h => hzT ⟨_, h, up_down z⟩⟩, up_down z⟩
    · have := image_closure_subset_closure_image cont_down (mem_image_of_mem down hz)
      rw [← image_comp, show down ∘ up = id from funext down_up, image_id] at this
      exact this
    · exact N5_2L.translate_half (by simp) hzh

/-! ### The pocket of a landed path -/

/-- The chart of the pocket of a landed path. -/
structure Inc (r : Curve) (q : Pocket) : Prop where
  land : Lands r
  spec : N9_8.ispec r (-1) q
  eq : incomingChart r = q.chart ∘ exchange
  side : q.side = .left
  last : q.last = 1

theorem exists_inc {r : Curve} (h : landed r) : Inc r (incident r (-1)) := by
  obtain ⟨h1, h2, ⟨y, hy, hf⟩, h4, h5⟩ := h
  have hL : N15_6P.Land r y := ⟨h1, h2, hf.symm, hy, h4⟩
  have hp := N9_8.incident_spec hL.exists_ispec
  exact ⟨⟨h1, h2, ⟨y, hy, hf⟩, h4⟩, hp, rfl, N9_8.side_left hp, hL.last_eq hp⟩

namespace Inc

variable {r : Curve} {q : Pocket} (h : Inc r q)
include h

theorem mark : q.chart (realPt (-1)) = realPt (-1) := by
  have := h.spec.2.2.1
  rw [h.side] at this
  simpa [Side.sign] using this

theorem off {t : ℝ} (ht : t < 0) (hr : -1 ≤ t) : realPt t ∉ r.trace := by
  intro hm
  rcases h.land.cases hm with h1 | h1 | ⟨x, hx, h1⟩
  · obtain ⟨y, hy, hf⟩ := h.land.finish
    have := N9_8.realPt_injective (h1.trans hf.symm)
    linarith [show y < -1 from hy]
  · exact (N4_5B.realPt_mem_frontier t).2 h1
  · have := N9_8.realPt_injective h1
    linarith [show (0 : ℝ) ≤ x from hx]

theorem zero : incomingChart r (pt 0) = r.finish := by
  rw [h.eq]
  show q.chart (exchange (pt 0)) = _
  rw [N6_3.exchange_zero, N5_3Fin.chart_pole h.spec.1, h.last]
  rfl

theorem pole' : incomingChart r pole = pt 0 := by
  rw [h.eq]
  show q.chart (exchange pole) = _
  rw [N6_3.exchange_pole]
  exact root_of h.spec.1 h.side h.mark fun t ht => h.off ht.2 ht.1

theorem ray {t : ℝ} (ht : t < 0) : t ∈ q.side.ray := by
  show 0 < q.side.sign * t
  rw [h.side]
  show 0 < (-1 : ℝ) * t
  linarith

theorem at_mark : q.atReal (-1) = -1 :=
  N9_8.realPt_injective ((N5_3Fin.coord_base h.spec.1 (h.ray (by norm_num))).1.symm.trans h.mark)

/-- The chart on the positive ray. -/
theorem real {s : ℝ} (hs : 0 < s) : ∃ t < 0, incomingChart r (realPt s) = realPt t ∧
    (1 < s → -1 < t) ∧ (s ≤ 1 → t ≤ -1) ∧ (s < 1 → t < -1) := by
  have hn : -s⁻¹ < 0 := neg_lt_zero.2 (inv_pos.2 hs)
  have hb := N5_3Fin.coord_base h.spec.1 (h.ray hn)
  have hmono := N5_3Fin.atReal_mono h.spec.1
  have h1 : (-1 : ℝ) ∈ q.side.ray := h.ray (by norm_num)
  refine ⟨q.atReal (-s⁻¹), ?_, ?_, fun h2 => ?_, fun h2 => ?_, fun h2 => ?_⟩
  · have h6 : 0 < q.side.sign * q.atReal (-s⁻¹) := hb.2.2
    rw [h.side] at h6
    have h7 : 0 < (-1 : ℝ) * q.atReal (-s⁻¹) := h6
    linarith
  · rw [h.eq]
    show q.chart (exchange (realPt s)) = _
    rw [DefectA03.exchange_realPt hs.ne', hb.1]
  · rw [← h.at_mark]
    exact hmono h1 (h.ray hn) (by have := inv_lt_one_of_one_lt₀ h2; linarith)
  · rw [← h.at_mark]
    exact hmono.monotoneOn (h.ray hn) h1 (by have := (one_le_inv₀ hs).2 h2; linarith)
  · rw [← h.at_mark]
    exact hmono (h.ray hn) h1 (by have := (one_lt_inv₀ hs).2 h2; linarith)

theorem mark_one : incomingChart r (realPt 1) = realPt (-1) := by
  rw [h.eq]
  show q.chart (exchange (realPt 1)) = _
  rw [DefectA03.exchange_realPt one_ne_zero, inv_one, h.mark]

theorem strip : StripChart (incomingChart r) (onSphere q.dom) r.finish (pt 0) := by
  have h1 := DefectA03.stripChart_exchange h.spec.1.2.2.2.2.1
  rw [← h.eq] at h1
  exact ⟨⟨h1.1.1, h.zero, h.pole'⟩, h1.2⟩

/-- The mark behind the arc is `1`. -/
theorem old : oldEnd r = 1 := by
  have h1 : (1 : ℝ) ∈ Side.right.ray ∧ incomingChart r (realPt 1) = realPt (-1) := by
    refine ⟨?_, h.mark_one⟩
    show (0 : ℝ) < 1 * 1
    norm_num
  have h2 := Classical.epsilon_spec
    (p := fun x : ℝ => x ∈ Side.right.ray ∧ incomingChart r (realPt x) = realPt (-1)) ⟨1, h1⟩
  exact N9_8.realPt_injective (h.strip.2 (N9_8.realPt_mem_closure_half _)
    (N9_8.realPt_mem_closure_half _) (h2.2.trans h1.2.symm))

end Inc

end IGBlueprint.Lib.N15_8Fin
