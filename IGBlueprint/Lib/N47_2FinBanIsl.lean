import IGBlueprint.Lib.N47_2FinBanPre
import IGBlueprint.Lib.N42_1FinOff

/-!
# Node 47.2: no island of the complement in the chart

`no_island`: in the half-plane there is no open set off the chart image of the band whose closure adds only points of this image. The curve
does not meet such a set, since it ends on the image and starts on the real line. If the set misses the chart image of the half-plane, it
is the half-plane without the tip. Otherwise it contains the image of a side of the walks, and the chart would be constant on a real
interval.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N47_2Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE InteractingSLE.Theorem14

local notation "I" => unitInterval
local notation "QH" => QuantumZipper.H

variable {Y q : Curve} {Z : BankPair} {f : SphereMap} {F V : Set Sph} {x : Sph}

/-- The half-plane without a point is connected. -/
theorem punctured {u : ℂ} (hu : u ∈ H) : IsPreconnected (half \ {pt u}) := by
  have h1 : half \ {pt u} = (fun p : ℝ × ℝ => diskToHalf u (pt ((p.1 : ℂ) * Complex.exp (p.2 * Complex.I)))) '' (Ioo (0 : ℝ) 1 ×ˢ univ) := by
    ext x
    constructor
    · rintro ⟨hx, hne⟩
      obtain ⟨-, h2⟩ := dth_roundIn hu (subset_closure hx)
      obtain ⟨z, hz, e⟩ := (bijOn_roundIn hu).mapsTo hx
      have hz0 : z ≠ 0 := by
        rintro rfl
        refine hne (injOn_roundIn hu (subset_closure hx) (subset_closure ⟨u, hu, rfl⟩) ?_)
        rw [roundIn_self hu, ← e]
      refine ⟨(‖z‖, z.arg), ⟨⟨norm_pos_iff.2 hz0, mem_ball_zero_iff.1 hz⟩, mem_univ _⟩, ?_⟩
      show diskToHalf u (pt ((‖z‖ : ℂ) * Complex.exp (z.arg * Complex.I))) = x
      rw [Complex.norm_mul_exp_arg_mul_I, e, h2]
    · rintro ⟨⟨r, θ⟩, ⟨hr, -⟩, rfl⟩
      dsimp only at hr ⊢
      set z : ℂ := (r : ℂ) * Complex.exp (θ * Complex.I) with hz
      have hn : ‖z‖ = r := by rw [hz, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      obtain ⟨y, hy, e⟩ := (bijOn_roundIn hu).surjOn (show pt z ∈ disc from ⟨z, mem_ball_zero_iff.2 (hn ▸ hr.2), rfl⟩)
      rw [← e, (dth_roundIn hu (subset_closure hy)).2]
      refine ⟨hy, fun h => ?_⟩
      rw [h, roundIn_self hu] at e
      have : z = 0 := (OnePoint.coe_injective e).symm
      rw [this, norm_zero] at hn; exact hr.1.ne hn
  rw [h1]
  refine (isPreconnected_Ioo.prod isPreconnected_univ).image _ (Continuous.continuousOn ?_)
  exact (N59_2Fin.continuous_diskToHalf u hu).comp (OnePoint.continuous_coe.comp (by fun_prop))

/-- The closed band is seen by the chart. -/
theorem band_seen (h : frontierOrder (Z .left) (Z .right) Y)
    (hoff : ∀ s : Side, ∀ x : ℝ, x ≠ 0 → realPt x ∈ (Z s).trace → f (realPt x) ∉ q.trace) :
    (⋃ C ∈ gaps Z, C.U) ∪ Z.rim ⊆ N42_1Fin.Seen f q := by
  obtain ⟨-, -, hhL, hhR, -⟩ := h
  have h0 : ∀ {s : Side} {x : ℝ}, x ∈ s.ray → x ≠ 0 := fun {s x} hx => by
    rintro rfl
    have h1 : 0 < s.sign * 0 := hx
    rw [mul_zero] at h1; exact lt_irrefl _ h1
  refine union_subset (iUnion₂_subset fun C hC x hx => Or.inl ((gap_sub hC).1 hx)) (union_subset ?_ ?_)
  · exact N42_1Fin.Geo.seen_of hhL.2.2 fun s x hx => hoff .left x (h0 hx)
  · exact N42_1Fin.Geo.seen_of hhR.2.2 fun s x hx => hoff .right x (h0 hx)

/-- The chart image of a seen point is on the curve only at the tip. -/
theorem seen_tip (hg : N42_1Fin.Geo f q) (hx : x ∈ N42_1Fin.Seen f q) (hq : f x ∈ q.trace) : x = pt 0 := by
  rcases hg.seen_cases hx with ⟨-, -, h⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨s, x, -, y, -, -, -, h⟩
  · exact absurd hq h
  · exact absurd (h ▸ hq) hg.fin
  · exact h
  · exact absurd hq h

/-- The chart of a real point is a point of the curve or a real point. -/
theorem real_img (hg : N42_1Fin.Geo f q) {t : ℝ} (ht : t ≠ 0) (hh : f (realPt t) ∈ half) : f (realPt t) ∈ q.trace := by
  obtain ⟨s, hs⟩ := N9_3Fin.sign_pos_or ht
  rcases hg.bd s t hs with h | ⟨y, -, h⟩
  · exact h
  · rw [h] at hh; exact absurd hh (N7_3Fin.realPt_not_half _)

theorem isOpen_img (hg : N42_1Fin.Geo f q) (hol : DifferentiableOn ℂ (localCoord f) H) : IsOpen (f '' half) := by
  have h1 : f '' half = pt '' (localCoord f '' H) := by
    show f '' (pt '' H) = _
    rw [image_image, image_image]
    exact image_congr fun z hz => (hg.pt_coord hz).2
  rw [h1]
  refine OnePoint.isOpenEmbedding_coe.isOpenMap _ (QuantumZipper.CA.isOpen_image_of_injOn' N1_1.isOpen_H hol fun z hz w hw e => ?_)
  refine OnePoint.coe_injective (hg.inj ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ ?_)
  exact ((hg.pt_coord hz).2.trans (congrArg pt e)).trans (hg.pt_coord hw).2.symm

/-- **No island.** -/
theorem no_island (hg : N42_1Fin.Geo f q) (hol : DifferentiableOn ℂ (localCoord f) H) (htip : q.finish ∈ half)
    (h : frontierOrder (Z .left) (Z .right) Y) (hF : F = (⋃ C ∈ gaps Z, C.U) ∪ Z.rim) (hseen : F ⊆ N42_1Fin.Seen f q)
    (hVo : IsOpen V) (hVh : V ⊆ half) (hVn : V.Nonempty) (hVB : Disjoint V (f '' F)) (hVc : closure V ⊆ V ∪ f '' F) : False := by
  have hw := walls h
  have hh := h
  obtain ⟨-, -, hhL, hhR, -⟩ := hh
  have h0F : pt 0 ∈ F := hF ▸ Or.inr (Or.inl (run_zero hhL ▸ run_mem _ mem0))
  have htB : q.finish ∈ f '' F := ⟨_, h0F, hg.tip⟩
  have htV : q.finish ∉ V := fun h1 => disjoint_left.1 hVB h1 htB
  have hfr : ∀ {x}, x ∈ frontier V → x ∈ f '' F := fun {x} hx => by
    rw [hVo.frontier_eq] at hx; exact (hVc hx.1).resolve_left hx.2
  -- the curve does not meet the island
  have hqV : ∀ x ∈ q.trace, x ∉ V := by
    rintro _ ⟨t₀, ht₀, rfl⟩ hV
    have hst : q.run 0 = pt 0 := hg.start
    have h00 : pt 0 ∉ half := N7_3Fin.realPt_zero ▸ N7_3Fin.realPt_not_half 0
    have hs : q.Simple := hg.simple ⟨q.start, run_mem q mem0, q.finish, run_mem q mem1, fun e => h00 (by
      rw [← hst]; exact (show q.run 0 = q.finish from e) ▸ htip)⟩
    obtain ⟨t, ht, htf⟩ : ∃ t ∈ Icc 0 t₀, q.run t ∈ frontier V := by
      by_contra hn
      push Not at hn
      have h1 := N14_1.subset_of_frontier (isPreconnected_Icc.image q.run (N17_2Window.continuous_run q).continuousOn) hVo
        (by rintro _ ⟨t, ht, rfl⟩; exact hn t ht) ⟨_, mem_image_of_mem _ (right_mem_Icc.2 ht₀.1), hV⟩
      exact h00 (hVh (hst ▸ h1 (mem_image_of_mem _ (left_mem_Icc.2 ht₀.1))))
    have htI : t ∈ I := ⟨ht.1, ht.2.trans ht₀.2⟩
    obtain ⟨b, hb, e⟩ := hfr htf
    have h1 := seen_tip hg (hseen hb) (e ▸ run_mem q htI)
    rw [h1, hg.tip] at e
    have h2 : t = 1 := hs htI mem1 e.symm
    have h3 : t₀ = 1 := le_antisymm ht₀.2 (h2 ▸ ht.2)
    rw [h3] at hV; exact htV hV
  by_cases hne : ∃ z ∈ H, f (pt z) ∈ V
  swap
  · -- the island misses the chart image
    push Not at hne
    obtain ⟨u, hu, hut⟩ := htip
    have h1 : half \ {pt u} ⊆ V := by
      refine N14_1.subset_of_frontier (punctured hu) hVo (fun x hx hxf => ?_) ?_
      · obtain ⟨b, hb, e⟩ := hfr hxf
        have hbs := hseen hb
        have hnq : f b ∉ q.trace := fun h2 => by
          have h3 := seen_tip hg hbs h2
          rw [h3, hg.tip, ← hut] at e
          exact hx.2 e.symm
        rcases hg.seen_cases hbs with ⟨b1, -, -⟩ | ⟨-, b2⟩ | ⟨-, b2, -⟩ | ⟨s, r, -, y, -, -, b2, -⟩
        · have h2 : x ∈ closure V := hxf.1
          obtain ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, h4⟩ := _root_.mem_closure_iff.1 h2 _ (isOpen_img hg hol) (e ▸ mem_image_of_mem f b1)
          exact hne z hz h4
        · exact N17_2Comp.pole_not_mem_half (by rw [← b2, e]; exact hx.1)
        · exact hnq b2
        · exact N7_3Fin.realPt_not_half y (by rw [← b2, e]; exact hx.1)
      · obtain ⟨v, hv⟩ := hVn
        exact ⟨v, ⟨hVh hv, fun e => htV (by rw [← hut]; exact e ▸ hv)⟩, hv⟩
    have h2 := hg.up ⟨Complex.I, by show (0 : ℝ) < Complex.I.im; simp, rfl⟩
    refine hne Complex.I (by show (0 : ℝ) < Complex.I.im; simp) (h1 ⟨h2.1, fun e => h2.2 ?_⟩)
    rw [show f (pt Complex.I) = pt u from e, hut]; exact run_mem q mem1
  -- the island contains the image of a side
  obtain ⟨z₀, hz₀, hz₀V⟩ := hne
  have hoffF : ∀ {z}, pt z ∈ half → f (pt z) ∈ V → pt z ∉ F := fun _ h2 h3 => disjoint_left.1 hVB h2 ⟨_, h3, rfl⟩
  have hz₀F := hoffF ⟨z₀, hz₀, rfl⟩ hz₀V
  rw [hF] at hz₀F
  have hside := beside h hz₀ (fun h1 => hz₀F (Or.inl h1)) fun h1 => hz₀F (Or.inr h1)
  -- one side at a time
  have main : ∀ (c : Curve) (x : ℝ), realPt x ∉ Z.rim → c.trace ⊆ Z.rim → z₀ ∈ QH \ c.finiteTrace →
      (x : ℂ) ∈ closure (connectedComponentIn (QH \ c.finiteTrace) z₀) →
      (∀ w ∈ connectedComponentIn (QH \ c.finiteTrace) z₀, pt w ∉ F) → False := by
    intro c x hx hcr hzc hxc hWF
    set W := connectedComponentIn (QH \ c.finiteTrace) z₀ with hW
    have hWh : W ⊆ QH := fun w hw => (connectedComponentIn_subset _ _ hw).1
    have hcts : ∀ p ∈ half, ContinuousAt f p := fun p hp => (hg.cont.mono subset_closure).continuousAt (N1_1.isOpen_half.mem_nhds hp)
    have hWV : ∀ w ∈ W, f (pt w) ∈ V := by
      have hO : IsOpen {p | p ∈ half ∧ f p ∈ V} := by
        rw [isOpen_iff_mem_nhds]
        rintro p ⟨h1, h2⟩
        exact inter_mem (N1_1.isOpen_half.mem_nhds h1) ((hcts p h1).preimage_mem_nhds (hVo.mem_nhds h2))
      have hz₀W : z₀ ∈ W := mem_connectedComponentIn hzc
      have hWp : IsPreconnected (pt '' W) :=
        isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn
      suffices h9 : pt '' W ⊆ {p | p ∈ half ∧ f p ∈ V} from fun w hw => (h9 (mem_image_of_mem _ hw)).2
      refine N14_1.subset_of_frontier hWp hO (fun p hv hvf => ?_) ⟨pt z₀, mem_image_of_mem _ hz₀W, ⟨z₀, hz₀, rfl⟩, hz₀V⟩
      obtain ⟨v, hv, rfl⟩ := hv
      have hvh : pt v ∈ half := ⟨v, hWh hv, rfl⟩
      rw [hO.frontier_eq] at hvf
      have h1 : f (pt v) ∈ closure V := by
        have h2 := ((hcts _ hvh).continuousWithinAt (s := {p | p ∈ half ∧ f p ∈ V})).mem_closure_image hvf.1
        exact closure_mono (by rintro _ ⟨w, hw, rfl⟩; exact hw.2) h2
      obtain ⟨b, hb, e⟩ := (hVc h1).resolve_left fun h2 => hvf.2 ⟨hvh, h2⟩
      have h3 : b = pt v := hg.inj_seen (hseen hb) (Or.inl hvh) e
      exact hWF v hv (h3 ▸ hb)
    obtain ⟨δ, hδ, hb, hs⟩ := real_near h hx
    have hsub : ball (x : ℂ) δ ∩ QH ⊆ W := by
      obtain ⟨w, h1, h2⟩ := Metric.mem_closure_iff.1 hxc δ hδ
      have hwb : w ∈ ball (x : ℂ) δ ∩ QH := ⟨by rw [mem_ball, dist_comm]; exact h2, hWh h1⟩
      have h3 := (HalfPlaneSep.isPreconnected_ball_inter_H (x : ℂ) δ).subset_connectedComponentIn (F := QH \ c.finiteTrace)
        hwb fun v hv => ⟨hv.2, fun h4 => hb v hv.1 (hcr h4)⟩
      rwa [← connectedComponentIn_eq h1] at h3
    have hconst : ∀ t ∈ Ioo (x - δ) (x + δ), f (realPt t) = q.finish := by
      intro t ht
      have ht' : (t : ℂ) ∈ ball (x : ℂ) δ := by
        rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have htr : realPt t ∉ Z.rim := hb _ ht'
      have ht0 : t ≠ 0 := by
        rintro rfl
        exact htr (Or.inl (by rw [N7_3Fin.realPt_zero, ← run_zero hhL]; exact run_mem _ mem0))
      have htF : realPt t ∉ F := by
        rw [hF]
        rintro (h1 | h1)
        · obtain ⟨C, hC, h2⟩ := mem_iUnion₂.1 h1
          exact N7_3Fin.realPt_not_half t ((gap_sub hC).1 h2)
        · exact htr h1
      have h1 : (t : ℂ) ∈ closure (ball (x : ℂ) δ ∩ QH) := by
        rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at ht'
        exact GB11Conn.ofReal_mem_closure_ball_inter_H ht'
      have h2 : f (realPt t) ∈ closure V := by
        have h3 : ContinuousWithinAt (fun w : ℂ => f (pt w)) (ball (x : ℂ) δ ∩ QH) (t : ℂ) :=
          ContinuousWithinAt.comp (g := f) (t := closure half) (hg.cont _ (real_cl t)) OnePoint.continuous_coe.continuousWithinAt
            fun w hw => subset_closure ⟨w, hw.2, rfl⟩
        refine closure_mono ?_ (h3.mem_closure_image h1)
        rintro _ ⟨w, hw, rfl⟩; exact hWV w (hsub hw)
      have h4 : f (realPt t) ∈ f '' F := (hVc h2).resolve_left fun h5 => hqV _ (real_img hg ht0 (hVh h5)) h5
      obtain ⟨b, hb', e⟩ := h4
      by_cases h5 : f (realPt t) ∈ q.trace
      · rw [← e, seen_tip hg (hseen hb') (e ▸ h5), hg.tip]
      · obtain ⟨s, hs⟩ := N9_3Fin.sign_pos_or ht0
        have h6 : b = realPt t := hg.inj_seen (hseen hb') (Or.inr (Or.inr (Or.inr ⟨s, t, hs, rfl, h5⟩))) e
        exact absurd (h6 ▸ hb') htF
    refine N4_5ZB.not_const_on_interval (F := localCoord f) (p := value q.finish) (fun w hw => ?_) hol (fun z hz w hw e => ?_)
      (show x - δ < x + δ by linarith) fun t ht => congrArg value (hconst t ht)
    · have hwc : pt w ∈ closure half := N4_5.pt_mem_closure_half hw
      have hfin : f (pt w) ≠ pole := by
        rcases N5_2Fin.closure_half_cases' hwc with h1 | h1 | ⟨t, h1⟩
        · intro e; exact N17_2Comp.pole_not_mem_half (e ▸ (hg.up h1).1)
        · exact absurd h1 (OnePoint.coe_ne_infty _)
        · rw [h1]
          by_cases h2 : t = 0
          · rw [h2, N7_3Fin.realPt_zero, hg.tip]; intro e; exact hg.fin (e ▸ run_mem q mem1)
          · obtain ⟨s, hs⟩ := N9_3Fin.sign_pos_or h2
            intro e
            rcases hg.bd s t hs with h3 | ⟨y, -, h3⟩
            · exact hg.fin (e ▸ h3)
            · exact OnePoint.coe_ne_infty _ (h3.symm.trans e)
      refine ContinuousAt.comp_continuousWithinAt (g := value) (f := fun w : ℂ => f (pt w)) (N8_2Fin.continuousAt_value_WS hfin) ?_
      exact ContinuousWithinAt.comp (g := f) (t := closure half) (hg.cont _ hwc) OnePoint.continuous_coe.continuousWithinAt
        fun v hv => N4_5.pt_mem_closure_half hv
    · refine OnePoint.coe_injective (hg.inj ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ ?_)
      exact ((hg.pt_coord hz).2.trans (congrArg pt e)).trans (hg.pt_coord hw).2.symm
  rcases hside with hs | hs
  · obtain ⟨h1, x, hx, hxR, hxc⟩ := id hs
    refine main (Z .right) x (fun h2 => h2.elim (hw.pos x hx hxR) hxR) subset_union_right h1 hxc fun w hw' => ?_
    rw [hF]; exact side_free h (Or.inl (comp_right hs hw'))
  · obtain ⟨h1, x, hx, hxR, hxc⟩ := id hs
    refine main (Z .left) x (fun h2 => h2.elim hxR (hw.neg x hx hxR)) subset_union_left h1 hxc fun w hw' => ?_
    rw [hF]; exact side_free h (Or.inr (comp_left hs hw'))

end IGBlueprint.Lib.N47_2Fin
