import IGBlueprint.Lib.N60_4FinExp
import IGBlueprint.Lib.N14_1Between
import IGBlueprint.Lib.N7_3FinPiece

/-!
# Node 65.3: a conformal map of the half-plane into itself keeps the sides

`half_side`: an injective holomorphic map of the half-plane into itself, continuous up to the boundary, with `0 ↦ 0` and `∞ ↦ ∞`, does not map a point
of one ray to a point of the other ray. No injectivity on the boundary is asked.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Seen exists_seen exists_wedge strip_after run_mem mem0 mem1 open_sub part_arc same_side trace_ends real_cl realPt_front)
open IGBlueprint.Lib.N6_4Fin (pw pw_pt pw_pole pw_injOn continuousOn_pw arg_cpow)
open IGBlueprint.Lib.N60_4Fin (move_ends)

local notation "I" => unitInterval

/-- A simple curve in the half-plane from `0` to `∞`. -/
structure Mid (c : Curve) : Prop where
  simple : c.Simple
  start : c.start = pt 0
  finish : c.finish = pole
  inner : c.openTrace ⊆ half

theorem exists_mid : ∃ d : Curve, Mid d := by
  have hsub : (alongRay .left).trace ⊆ closure half := by
    rw [trace_ends, N14_1.alongRay_start, N14_1.alongRay_finish, N14_1.alongRay_openTrace]
    rintro _ (rfl | rfl | ⟨t, -, rfl⟩)
    exacts [N17_2Chart.pt_zero_mem, N17_2Chart.pole_mem, real_cl t]
  have h2 : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨σ, h⟩ := exists_seen ((continuousOn_pw h2).mono hsub) ((pw_injOn h2 (by norm_num)).mono hsub)
  refine ⟨_, h.simple.2 (N7_3Fin.alongRay_simple .left), ?_, ?_, ?_⟩
  · rw [h.start, N14_1.alongRay_start, pw_pt, Complex.zero_cpow (by norm_num)]
  · rw [h.finish, N14_1.alongRay_finish, pw_pole]
  · rw [h.openTrace, N14_1.alongRay_openTrace]
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    have ht0 : t < 0 := by
      have : 0 < -1 * t := ht
      linarith
    have hne : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne
    show pw (1 / 2) (pt (t : ℂ)) ∈ half
    rw [pw_pt]
    refine N17_2Chart.mem_half.2 ?_
    have h3 := arg_cpow h2 (by norm_num) hne (show 0 ≤ (t : ℂ).im by simp)
    rw [Complex.arg_ofReal_of_neg ht0] at h3
    have h4 := Complex.norm_mul_sin_arg ((t : ℂ) ^ (((1 / 2 : ℝ)) : ℂ))
    rw [h3, show 1 / 2 * π = π / 2 by ring, Real.sin_pi_div_two, mul_one] at h4
    show 0 < Complex.im _
    rw [← h4]
    exact norm_pos_iff.2 (by rw [Complex.cpow_ne_zero_iff]; exact Or.inl hne)

/-- **The region of the half-plane at one side of a middle curve.** -/
theorem mid_side {c : Curve} (h : Mid c) (s : Side) : ∃ f V, StripChart f V (pt 0) pole ∧ V ⊆ half ∧ bank f s = s.physicalRay ∧
    bank f s.opp = c.openTrace := by
  have htr : c.trace ⊆ closure half := by
    rw [trace_ends, h.start, h.finish]
    rintro _ (rfl | rfl | hx)
    exacts [N17_2Chart.pt_zero_mem, N17_2Chart.pole_mem, subset_closure (h.inner hx)]
  have hav : Disjoint c.realTrace s.ray := disjoint_left.2 fun x hx hs => by
    have hx : realPt x ∈ c.trace := hx
    rw [trace_ends, h.start, h.finish] at hx
    rcases hx with e | e | hx
    · rw [← N7_3Fin.realPt_zero] at e
      have := N7_3Fin.realPt_inj e
      subst this
      have h1 : 0 < s.sign * 0 := hs
      rw [mul_zero] at h1; exact lt_irrefl _ h1
    · exact OnePoint.coe_ne_infty _ e
    · exact N7_3Fin.realPt_not_half x (h.inner hx)
  obtain ⟨p, hp, hps, h0, h1⟩ := N14_1.exists_side_pocket h.simple h.start h.finish htr s hav
  have hb := N14_1.base_eq' h.simple h.start h.finish hav hp hps
  obtain ⟨-, -, -, hcomp, hsc, -, -, hbo, -⟩ := hp
  rw [h0, h1] at hsc
  refine ⟨p.chart, onSphere p.dom, ?_, ?_, ?_, ?_⟩
  · have e0 : c.run 0 = pt 0 := h.start
    have e1 : c.run 1 = pole := h.finish
    rw [e0, e1] at hsc; exact hsc
  · obtain ⟨z, -, hz⟩ := hcomp
    show pt '' points p.dom ⊆ _
    rw [hz]
    exact image_mono fun w hw => (connectedComponentIn_subset _ _ hw).1
  · rw [← hb, ← hps]; rfl
  · rw [← hps, hbo]; unfold Pocket.arc; rw [h0, h1, StrongMarkov.part_zero_one']

/-- **The sides are kept.** -/
theorem half_side {G : SphereMap} (hc : ContinuousOn G (closure half)) (hm : MapsTo G half half) (hi : InjOn G half)
    (hd : ∀ z, pt z ∈ half → DifferentiableAt ℂ (localCoord G) z) (h0 : G (pt 0) = pt 0) (h1 : G pole = pole) {σ s : Side} {t t' : ℝ}
    (ht : t ∈ σ.ray) (ht' : t' ∈ s.ray) (he : G (realPt t) = realPt t') : σ = s := by
  obtain ⟨d, D⟩ := exists_mid
  have hpH : pole ∉ half := N17_2Comp.pole_not_mem_half
  have h0H : pt 0 ∉ half := by rw [← N7_3Fin.realPt_zero]; exact N7_3Fin.realPt_not_half 0
  have hdt : d.trace = insert (pt 0) (insert pole d.openTrace) := by rw [trace_ends, D.start, D.finish]
  have hds : d.trace ⊆ closure half := by
    rw [hdt]; rintro _ (rfl | rfl | hx)
    exacts [N17_2Chart.pt_zero_mem, N17_2Chart.pole_mem, subset_closure (D.inner hx)]
  have hdi : InjOn G d.trace := by
    have h0p : pt 0 ≠ pole := OnePoint.coe_ne_infty _
    rw [hdt]
    rintro x (rfl | rfl | hx) y (rfl | rfl | hy) e
    · rfl
    · rw [h0, h1] at e; exact absurd e h0p
    · rw [h0] at e; exact absurd (e ▸ hm (D.inner hy)) h0H
    · rw [h0, h1] at e; exact absurd e.symm h0p
    · rfl
    · rw [h1] at e; exact absurd (e ▸ hm (D.inner hy)) hpH
    · rw [h0] at e; exact absurd (e ▸ hm (D.inner hx)) h0H
    · rw [h1] at e; exact absurd (e ▸ hm (D.inner hx)) hpH
    · exact hi (D.inner hx) (D.inner hy) e
  obtain ⟨τ, S⟩ := exists_seen (hc.mono hds) hdi
  set c := d.map G
  have C : Mid c := ⟨S.simple.2 D.simple, by rw [S.start, D.start, h0], by rw [S.finish, D.finish, h1], by
    rw [S.openTrace]; exact image_subset_iff.2 fun x hx => hm (D.inner hx)⟩
  obtain ⟨k, V, hk, hV, hk1, hk2⟩ := mid_side D σ
  obtain ⟨h, W, hh, hW, hh1, hh2⟩ := mid_side C s
  have hVf := N38_1Fin.frontier_strip hk
  have hWf := N38_1Fin.frontier_strip hh
  have hWo : IsOpen W := hh.1.1.1.2.1.1
  have hVr : IsRegion V := hk.1.1.1.2.1
  have hct : c.trace = insert (pt 0) (insert pole c.openTrace) := by rw [trace_ends, C.start, C.finish]
  -- the two boundary points
  have mV : realPt t ∈ closure V := frontier_subset_closure (by
    rw [hVf.1]
    have : realPt t ∈ bank k σ := hk1 ▸ ⟨t, ht, rfl⟩
    obtain ⟨_, ⟨q, -, rfl⟩, e⟩ := this
    exact ⟨_, realPt_front q, e⟩)
  have mW : realPt t' ∈ closure W := frontier_subset_closure (by
    rw [hWf.1]
    have : realPt t' ∈ bank h s := hh1 ▸ ⟨t', ht', rfl⟩
    obtain ⟨_, ⟨q, -, rfl⟩, e⟩ := this
    exact ⟨_, realPt_front q, e⟩)
  have mc : realPt t' ∉ c.trace := fun hx => by
    rw [hct] at hx
    rcases hx with e | e | hx
    · rw [← N7_3Fin.realPt_zero] at e
      have := N7_3Fin.realPt_inj e
      subst this
      have h1 : 0 < s.sign * 0 := ht'
      rw [mul_zero] at h1; exact lt_irrefl _ h1
    · exact OnePoint.coe_ne_infty _ e
    · exact N7_3Fin.realPt_not_half _ (C.inner hx)
  have grow : ∀ F : Set Sph, IsPreconnected F → F ⊆ half → Disjoint F c.trace → (F ∩ W).Nonempty → F ⊆ W := fun F hF hFh hFc hn => by
    refine N14_1.subset_of_frontier hF hWo (fun y hy hf => ?_) hn
    rw [hWf.1] at hf
    obtain ⟨q, hq, rfl⟩ := hf
    rcases N17_2Far.frontier_half_cases hq with rfl | ⟨x, rfl⟩
    · rw [hh.1.2.2] at hy; exact hpH (hFh hy)
    · by_cases hx : x = 0
      · subst hx
        have e : h (pt ((0:ℝ):ℂ)) = pt 0 := by rw [Complex.ofReal_zero]; exact hh.1.2.1
        rw [e] at hy; exact h0H (hFh hy)
      · rcases N4_5H.ray_cases s hx with hr | hr
        · have h3 : h (realPt x) ∈ bank h s := ⟨_, ⟨x, hr, rfl⟩, rfl⟩
          rw [hh1] at h3
          obtain ⟨y, -, e⟩ := h3
          exact N7_3Fin.realPt_not_half y (e ▸ hFh hy)
        · have h3 : h (realPt x) ∈ bank h s.opp := ⟨_, ⟨x, hr, rfl⟩, rfl⟩
          rw [hh2] at h3
          exact disjoint_left.1 hFc hy (open_sub _ h3)
  -- a small half-disk at the image point
  have hcl : IsClosed (pt ⁻¹' c.trace) := (N9_8.isClosed_trace c).preimage OnePoint.continuous_coe
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl (t' : ℂ) mc
  set B : Set Sph := pt '' (ball (t' : ℂ) ρ ∩ {w : ℂ | 0 < w.im}) with hB
  have hBn : pt '' ball (t' : ℂ) ρ ∈ 𝓝 (realPt t') :=
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds ⟨_, mem_ball_self hρ, rfl⟩
  have near : ∀ x ∈ half, x ∈ pt '' ball (t' : ℂ) ρ → x ∈ B := by
    rintro _ hx ⟨w, hw, rfl⟩
    exact ⟨w, ⟨hw, N17_2Chart.mem_half.1 hx⟩, rfl⟩
  have hBW : B ⊆ W := by
    refine grow B ?_ ?_ ?_ ?_
    · exact ((convex_ball _ _).inter (convex_halfSpace_gt Complex.imLm.isLinear 0)).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
    · rintro _ ⟨w, hw, rfl⟩; exact N17_2Chart.mem_half.2 hw.2
    · refine disjoint_left.2 ?_
      rintro _ ⟨w, hw, rfl⟩ h2; exact hball hw.1 h2
    · obtain ⟨x, hx, hxW⟩ := mem_closure_iff_nhds.1 mW _ hBn
      exact ⟨x, near x (hW hxW) hx, hxW⟩
  have hGV : G '' V ⊆ W := by
    refine grow _ (hVr.2.isPreconnected.image _ (hc.mono (hV.trans subset_closure))) (image_subset_iff.2 fun x hx => hm (hV hx)) ?_ ?_
    · refine disjoint_left.2 ?_
      rintro _ ⟨x, hx, rfl⟩ h2
      rw [hct] at h2
      rcases h2 with e | e | h2
      · exact h0H (e ▸ hm (hV hx))
      · exact hpH (e ▸ hm (hV hx))
      · rw [S.openTrace, ← hk2] at h2
        obtain ⟨y, hy, e⟩ := h2
        have hyH : y ∈ half := D.inner (hk2 ▸ hy)
        have := hi hyH (hV hx) e
        subst this
        obtain ⟨_, ⟨q, -, rfl⟩, e⟩ := hy
        have h3 : k (realPt q) ∈ frontier V := hVf.1 ▸ mem_image_of_mem k (realPt_front q)
        rw [hVr.1.frontier_eq, e] at h3
        exact h3.2 hx
    · have h2 : G ⁻¹' (pt '' ball (t' : ℂ) ρ) ∈ 𝓝[closure half] (realPt t) := (hc _ (real_cl t)) (by rw [he]; exact hBn)
      have h3 : G ⁻¹' (pt '' ball (t' : ℂ) ρ) ∈ 𝓝[V] (realPt t) := nhdsWithin_mono _ (hV.trans subset_closure) h2
      have := mem_closure_iff_nhdsWithin_neBot.1 mV
      obtain ⟨x, hx, hxV⟩ := (Filter.inter_mem h3 self_mem_nhdsWithin |> Filter.nonempty_of_mem)
      exact ⟨G x, ⟨x, hxV, rfl⟩, hBW (near _ (hm (hV hxV)) hx)⟩
  -- a chart near a middle piece
  have i1 : (1/4 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
  have i2 : (3/4 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
  obtain ⟨g, hg, hgb⟩ := move_ends (c := d) (s := σ.opp) (by rw [D.start, D.finish]; exact hk) D.simple hk2 (u := 1/4) (v := 3/4) (by norm_num) (by norm_num) (by norm_num)
  have dH : ∀ u ∈ Ioo (0:ℝ) 1, d.run u ∈ half := fun u hu => D.inner ⟨u, hu, rfl⟩
  have hgcl : MapsTo g (closure half) (closure half) := fun x hx =>
    closure_mono hV ((N38_1Fin.frontier_strip hg).2.1 ▸ mem_image_of_mem g hx)
  set K : Set Sph := closure half ∩ g ⁻¹' frontier half with hK
  have hhalf : IsOpen half := N1_1.isOpen_half
  have offK : ∀ x, g x ∈ half → x ∉ K := fun x hx h2 => by
    have h3 : g x ∈ frontier half := h2.2
    rw [hhalf.frontier_eq] at h3
    exact h3.2 hx
  obtain ⟨g2, V2, hg2, hV2, hb2, hK2, -⟩ := exists_wedge σ.opp (K := K) (hg.1.1.2.preimage_isClosed_of_isClosed isClosed_closure isClosed_frontier)
    inter_subset_left (offK _ (by rw [hg.1.2.1]; exact dH _ ⟨by norm_num, by norm_num⟩)) (offK _ (by rw [hg.1.2.2]; exact dH _ ⟨by norm_num, by norm_num⟩))
    (disjoint_left.2 fun x hx hr => offK x (by
      have h3 : g x ∈ bank g σ.opp := mem_image_of_mem g hr
      rw [hgb] at h3
      obtain ⟨u, hu, e⟩ := h3
      rw [← e]; exact dH u ⟨by linarith [hu.1], by linarith [hu.2]⟩) hx)
  have hpV : pole ∉ V := fun h => hpH (hV h)
  have hs2 := N17_2Comp.stripChart_comp hpV hg hg2 hV2
  have hcl2 : closure (g '' V2) ⊆ half := by
    rw [(N38_1Fin.frontier_strip hs2).2.1]
    rintro _ ⟨x, hx, rfl⟩
    have h2 := N17_2Comp.chart_mapsTo hg2 hV2 hx
    by_contra h3
    exact disjoint_left.1 hK2 (show g2 x ∈ K from ⟨h2, by rw [mem_preimage, hhalf.frontier_eq]; exact ⟨hgcl h2, h3⟩⟩) ⟨x, hx, rfl⟩
  have hs3 := strip_after hs2 (fun h => hpH (hcl2 (subset_closure h))) (hc.mono (hcl2.trans subset_closure)) (hi.mono hcl2)
    fun z hz => ⟨fun e => hpH (e ▸ hm (hcl2 (subset_closure hz))), hd z (hcl2 (subset_closure hz))⟩
  rw [hg.1.2.1, hg.1.2.2] at hs3
  have hτ := S.mono i1 i2 (by norm_num)
  have ha := part_arc C.simple (S.mem i1) (S.mem i2) hτ
  have hop : (c.part (τ (1/4)) (τ (3/4))).openTrace = G '' (d.run '' Ioo (1/4) (3/4)) := by
    rw [N15_1.openTrace_part' C.simple (S.mem i1).1 hτ (S.mem i2).2, S.image_Ioo i1 i2]
  have h6 : (c.part (τ (1/4)) (τ (3/4))).openTrace ⊆ c.openTrace := by
    rw [hop, S.openTrace]
    refine image_mono (image_mono (Ioo_subset_Ioo ?_ ?_)) <;> norm_num
  have key := same_side (s := σ.opp) (s' := s.opp) ha.simple C.simple (by rw [ha.start, ha.finish, S.run _ i1, S.run _ i2]; exact hs3) (by
      rw [hop]; unfold bank at hgb hb2 ⊢; rw [image_comp, image_comp, hb2, hgb])
    (by rw [C.start, C.finish]; exact hh) hh2 (by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact hGV ⟨_, hg.1.1.1.2.2.1.mapsTo (hV2 hx), rfl⟩) (fun h => hpH (hW h)) h6
    (by
      rw [ha.start, S.run _ i1, C.finish]
      intro e; exact hpH (e ▸ hm (dH _ ⟨by norm_num, by norm_num⟩)))
    fun u hu v hv huv => (ha.prec _ (run_mem _ (Ioo_subset_Icc_self hu)) _ (run_mem _ (Ioo_subset_Icc_self hv))).1
      ((N47_2Fin.prec_iff ha.simple (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hv)).2 huv.le)
  cases σ <;> cases s <;> first | rfl | exact absurd key (by decide)

end IGBlueprint.Lib.N65_3Fin
