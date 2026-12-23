import IGBlueprint.Lib.N11_4ArbBas
import IGBlueprint.Lib.N11_4Aws

/-!
# Node 11.4, the arrival in the new words: `SideStepB` (B9)

The proof of `N11_4Aws.sideStepG`, word for word, with `6L` for `5L`; its lemmas are used from there.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Arb

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Arv
  IGBlueprint.Lib.N11_4Arw IGBlueprint.Lib.N11_4Awt
open IGBlueprint.Lib.N11_4Rdg (bar flk shoreOf)
open IGBlueprint.Lib.N11_4Wlk (Fit twin)
open IGBlueprint.Lib.N11_4Aws
open IGBlueprint.Lib.N11_3Fin (seg run_cont I0 I1)

local notation "I" => unitInterval

/-- **B9.** Near the core the region of the chord and the alternative domain agree. -/
theorem sideStepB : SideStepB := by
  intro J hJ _ P Z S _ _ r N₀ B₀ x ok FA hk hR U Q b ℓ m hd C ⟨N, B, δ, _, hv⟩ hp hcut
  have hL := hJ.pos
  set k := x.key J .redraw with hkd
  set d := x.zoomed J .redraw with hdd
  set T := arrCut J .redraw x with hT
  set K := gcut J k with hK
  set F := (x.back J .redraw).run with hF
  have hcl : ∀ q ∈ fitDom Q, q ∈ closure half := fitDom_subset_closure hv
  have hE : Extended d.f half d.region := ok.good.2.1
  have hD : IsComp Tᶜ d.region := chd_isComp ok
  have hTc : IsClosed T := (arrShift J .redraw x).isClosedMap _ (isClosed_arrBase x)
  have hDT : d.region ⊆ Tᶜ := by obtain ⟨z, -, e⟩ := hD; exact e ▸ connectedComponentIn_subset _ _
  have hUo : IsOpen U := by obtain ⟨z, -, e⟩ := hd.comp; exact e ▸ (isClosed_gcut J k).isOpen_compl.connectedComponentIn
  have hhalf : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ N1_1.isOpen_H
  have hFc : ContinuousOn F I := run_cont _
  have hFi : InjOn F I := chd_back_simple ok
  have hpath : arrPath J .redraw x = F '' I := (chd_back_trace x).symm
  have hTe : T = halfᶜ ∪ (⋃ t, flk J (dep x) t) ∪ F '' I := by rw [hT, arrCut_eq, hpath]
  have hF0 : F 0 = d.f (pt 0) := chd_back_start ok
  have hF1 : F 1 ∉ half := by
    show (x.back J .redraw).finish ∉ half
    rw [show x.back J .redraw = x.P.rev.map (arrShift J .redraw x) from rfl, N6_3Fin.map_finish_of (arrShift J .redraw x).continuous,
      N31_6.finish_rev, shift_half]
    exact ok.path_base
  have ha0 : Q.d.f (pt 0) = d.f (pt 0) := (show Q.d.f (pt 0) = k.2.start from C.launch).trans hR.tip
  have hap : Q.d.f pole = J.e.turn (pt 0) := C.goal
  have hdp : d.f pole = J.e.turn (pt 0) := ok.goal
  have h20 : Win J ⊆ J.e.near (-(20 * J.L)) := near_sub J.e (by linarith)
  have h5W : J.e.near (-(6 * J.L)) ⊆ Win J := near_sub J.e (by linarith)
  -- the two cuts are the same in the open set `O`
  set O := (closure (T \ K))ᶜ ∩ Win J with hO
  have hOo : IsOpen O := isClosed_closure.isOpen_compl.inter (isOpen_near J.e _)
  have hslT : k.2.trace ⊆ T := by
    obtain ⟨h, -, -, hU, -⟩ := hR.rest
    intro q hq
    rw [hT, arrCut_eq]
    exact Or.inr (hU ▸ Or.inl hq)
  have same : ∀ y ∈ O, y ∈ T ↔ y ∈ K := by
    refine fun y hy => ⟨fun h => by_contra fun h' => hy.1 (subset_closure ⟨h, h'⟩), ?_⟩
    rintro (((h | h) | h) | h)
    · exact half_arrCut x h
    · exact absurd hy.2 h
    · exact hslT h
    · obtain ⟨t, ht⟩ := mem_iUnion.1 h
      exact shore_arrCut FA t ht
  have hout : ∀ (s : Side) (y : ℝ), y ∈ s.ray → m s < |y| → Q.d.f (realPt y) ∉ k.2.trace ∧ Q.d.f (realPt y) ∈ Win J ∧
      Q.d.f (realPt y) ∈ J.e.near (-(6 * J.L)) := by
    intro s y hy h
    have h1 := C.outer s |y| ((C.order s).2.2.trans_lt h)
    have h2 := C.low s |y| h
    rw [← ray_abs hy] at h1 h2
    exact ⟨h1.2.1, h1.2.2, h2⟩
  have hOq : ∀ q ∈ fitDom Q, Q.d.f q ∈ O := by
    refine fun q hq => ⟨hcut q hq, ?_⟩
    by_cases hqh : q ∈ half
    · by_contra h
      exact (domB_sub hd) (C.maps hqh) (far_gcut h)
    rcases boundary_cases (hcl q hq) hqh with rfl | rfl | ⟨s, y, hy, rfl⟩
    · rw [show Q.d.f (pt 0) = k.2.start from C.launch]; exact h5W (startB_win hJ hk)
    · rw [hap]; exact point_near J _
    · rcases hp.rail s y hy hq with h | ⟨h, -⟩
      · exact (hout s y hy h).2.1
      · obtain ⟨t, ht, e, h2, -⟩ := C.bank s |y| ⟨abs_nonneg y, h⟩
        rw [← ray_abs hy] at e
        exact (show Q.d.f (realPt y) = _ from e) ▸ h2 t ⟨ht.1, le_rfl⟩
  have haT : ∀ q ∈ fitDom Q, Tendsto Q.d.f (𝓝[half] q) (𝓝 (Q.d.f q)) := fun q hq => (C.cont q (hcl q hq)).mono subset_closure
  have haO : ∀ q ∈ fitDom Q, ∀ᶠ z in 𝓝[half] q, Q.d.f z ∉ T := fun q hq => by
    filter_upwards [haT q hq (hOo.mem_nhds (hOq q hq)), self_mem_nhdsWithin] with z hz hzh h
    exact (domB_sub hd) (C.maps hzh) ((same _ hz).1 h)
  -- the tip is in the fit domain
  obtain ⟨ρ, hρ, hzero⟩ := hp.zero
  have hball : pt '' Metric.ball (0 : ℂ) ρ ∈ 𝓝 (pt 0) :=
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).mem_nhds (mem_image_of_mem _ (Metric.mem_ball_self hρ))
  have hcom : ∀ᶠ z in 𝓝[half] (pt 0), z ∈ Q.common := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hball, self_mem_nhdsWithin] with z ⟨w, hw, e⟩ ⟨w', hw', e'⟩
    rw [← e] at e' ⊢
    exact hzero w hw (OnePoint.coe_injective e' ▸ hw')
  have hne0 : (𝓝[half] (pt 0)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 zero_mem_closure_half
  have h0f : pt 0 ∈ fitDom Q := Or.inl (mem_closure_iff_frequently.2 (hcom.frequently.filter_mono nhdsWithin_le_nhds))
  -- near the tip the image of the core is in the region of the chord
  have hb0 : F 0 ∈ (J.box .free).F.box.area := by
    obtain ⟨z, hz, e⟩ := ok.launch
    rw [hF0]
    exact ⟨z, hz.1, e⟩
  have h0h : F 0 ∈ half := (fit_box_near hJ).1.2.2 hb0
  have hfin := finite_side
  have hBc : IsClosed (halfᶜ ∪ ⋃ t, flk J (dep x) t) := hhalf.isClosed_compl.union (isClosed_iUnion_of_finite (flk_closed x))
  have hdcl : ∀ p ∈ closure half, d.f p ∈ closure d.region := fun p hp => hE.2.image_closure (mem_image_of_mem _ hp)
  have h0B : F 0 ∉ halfᶜ ∪ ⋃ t, flk J (dep x) t := by
    rintro (h | h)
    · exact h h0h
    · obtain ⟨t, w, hw, e⟩ := mem_iUnion.1 h
      have h1 : arrShift J .redraw x w = arrShift J .redraw x x.P.finish := e.trans (hF0.trans (by rw [← ok.tip]; rfl))
      exact ok.tip_off t ((arrShift J .redraw x).injective h1 ▸ hw)
  have htip : ∀ᶠ y in 𝓝 (F 0), y ∉ T → y ∈ d.region :=
    near_tip hFc hFi hBc hTe h0h h0B hD (hF0 ▸ hdcl _ zero_mem_closure_half)
  have h0D : ∀ᶠ z in 𝓝[half] (pt 0), Q.d.f z ∈ d.region := by
    have h1 := haT _ h0f
    rw [ha0, ← hF0] at h1
    filter_upwards [h1 htip, haO _ h0f] with z hz hz' using hz hz'
  refine ⟨?_, ?_⟩
  · obtain ⟨z, h1, h2⟩ := (h0D.and hcom).exists
    exact ⟨z, Or.inl (subset_closure h2), h1⟩
  -- the image of the core is in the region of the chord near its boundary
  have hcore := spread C.cont hD (fitDom_preconnected hv) hcl haO h0f h0D.frequently
  have hDU : ∀ q ∈ fitDom Q, ∃ᶠ y in 𝓝 (Q.d.f q), y ∈ d.region ∧ y ∈ U := fun q hq => by
    have : (𝓝[half] q).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hcl q hq)
    refine (haT q hq).frequently (Eventually.frequently ?_)
    filter_upwards [hcore q hq, self_mem_nhdsWithin] with z hz hzh using ⟨hz, C.maps hzh⟩
  have once : ∀ q ∈ fitDom Q, ∀ p ∈ closure half, d.f p = Q.d.f q → LocalAt d.region (Q.d.f q) → ∀ᶠ z in 𝓝[half] p, d.f z ∈ U := by
    intro q hq p hpc e hl
    refine near_once hE hD hd.comp hpc (e ▸ hl) ?_ (e ▸ hDU q hq)
    rw [e]
    filter_upwards [hOo.mem_nhds (hOq q hq)] with y hy using (same y hy).2
  have hl0 : LocalAt d.region (d.f (pt 0)) := chd_localAt_launch ok
  intro q hq p hpc e
  by_cases hqh : q ∈ half
  · exact ((hE.2 p hpc).mono subset_closure) (hUo.mem_nhds (e ▸ C.maps hqh))
  have hvK : Q.d.f q ∈ K := C.line_cut hd (hcl q hq) hqh
  have hvT : Q.d.f q ∈ T := (same _ (hOq q hq)).2 hvK
  have hvc : Q.d.f q ∈ closure half := C.cl (hcl q hq)
  have hvn : Q.d.f q ∈ J.e.near (-(20 * J.L)) := h20 (hOq q hq).2
  -- a value off the path
  have off : Q.d.f q ∉ F '' I → ∀ᶠ z in 𝓝[half] p, d.f z ∈ U := by
    intro h
    have h1 : Reach (Q.d.f q) (F '' I) := fun y hy _ =>
      ⟨F '' I, fun z hz => ⟨hz, fun e' => h (mem_singleton_iff.1 e' ▸ hz)⟩, isPreconnected_Icc.image _ hFc, hy, F 1, mem_image_of_mem _ I1, hF1⟩
    have h2 := base_conn ok FA hvn hvc h1
    rw [← hTe] at h2
    exact once q hq p hpc e (e ▸ local_of_conn ok hpc (e ▸ hvT) (e ▸ h2))
  rcases boundary_cases (hcl q hq) hqh with rfl | rfl | ⟨s, y, hy, rfl⟩
  · exact once _ hq p hpc e (ha0 ▸ hl0)
  · exact off (by rw [hap, ← hpath]; exact end_path ok)
  rcases hp.rail s y hy hq with h | ⟨h, hrail⟩
  · refine off ?_
    obtain ⟨g1, -, g3⟩ := hout s y hy h
    obtain ⟨h', -, -, hU, h6, -⟩ := hR.rest
    rw [← hpath, ← hU]
    rintro (h1 | ⟨u, hu, e'⟩)
    · exact g1 h1
    · exact h6 u hu (e' ▸ near_sub J.e (by linarith) g3)
  -- a value on the slit
  obtain ⟨t, ht, et, -, hbank⟩ := C.bank s |y| ⟨abs_nonneg y, h⟩
  have et' : Q.d.f (realPt y) = k.2.run t := by rw [← et, ← ray_abs hy]
  obtain ⟨τ, hτ, eτ, hτs⟩ := slit_time hJ ok ht
  have hvF : F τ = Q.d.f (realPt y) := eτ.trans et'.symm
  set v := Q.d.f (realPt y) with hvd
  have hτI : τ ∈ I := ⟨hτ.1, hτ.2.le⟩
  have s1 : Ico 0 τ ⊆ I := fun u hu => ⟨hu.1, hu.2.le.trans hτI.2⟩
  have s1' : Icc 0 τ ⊆ I := fun u hu => ⟨hu.1, hu.2.trans hτI.2⟩
  have s2 : Icc τ 1 ⊆ I := fun u hu => ⟨hτ.1.trans hu.1, hu.2⟩
  set A := F '' Ico 0 τ with hA
  set B' := halfᶜ ∪ (⋃ t, flk J (dep x) t) ∪ F '' Icc τ 1 with hB'
  have hTAB : T = A ∪ B' := by
    rw [hTe, hA, hB', union_left_comm, ← image_union, Ico_union_Icc_eq_Icc hτ.1 hτ.2.le]
  have hvA : v ∉ A := by
    rintro ⟨u, hu, e'⟩
    exact hu.2.ne (hFi (s1 hu) hτI (e'.trans hvF.symm))
  have hBcon : IsPreconnected (B' \ {v}) := by
    refine base_conn ok FA hvn hvc ?_
    rintro _ ⟨u, hu, rfl⟩ hne
    refine ⟨F '' Icc u 1, ?_, isPreconnected_Icc.image _ (hFc.mono fun w hw => s2 ⟨hu.1.trans hw.1, hw.2⟩), mem_image_of_mem _ ⟨le_rfl, hu.2⟩,
      F 1, mem_image_of_mem _ ⟨hu.2, le_rfl⟩, hF1⟩
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨mem_image_of_mem _ ⟨hu.1.trans hw.1, hw.2⟩, fun e' => hne ?_⟩
    have h1 : w = τ := hFi (s2 ⟨hu.1.trans hw.1, hw.2⟩) hτI ((mem_singleton_iff.1 e').trans hvF.symm)
    have h2 : u = τ := le_antisymm (h1 ▸ hw.1) hu.1
    rw [h2]; exact hvF
  have hAcon : IsPreconnected A := isPreconnected_Ico.image _ (hFc.mono s1)
  by_cases hdis : Disjoint A B'
  swap
  · -- the first part of the slit meets the rest
    obtain ⟨w, hwA, hwB⟩ := not_disjoint_iff.1 hdis
    have h1 : IsPreconnected (T \ {v}) := by
      have h2 : T \ {v} = A ∪ B' \ {v} := by
        rw [hTAB, union_sdiff_distrib, sdiff_singleton_eq_self hvA]
      rw [h2]
      exact hAcon.union w hwA ⟨hwB, fun e' => hvA (mem_singleton_iff.1 e' ▸ hwA)⟩ hBcon
    have h2 : LocalAt d.region v := e ▸ local_of_conn ok hpc (e ▸ hvT) (e ▸ h1)
    exact once _ hq p hpc e h2
  -- the first part of the slit is a part of the cut without `v`
  by_cases hv0 : v = d.f (pt 0)
  · have h2 : LocalAt d.region v := hv0 ▸ hl0
    exact once _ hq p hpc e h2
  have hτ0 : 0 < τ := hτ.1.lt_of_ne fun h1 => hv0 (by rw [← hvF, ← h1, hF0])
  have hpD : pole ∉ d.region := fun h1 => N11_4FrC.pole_off (ok.good.2.2 h1)
  have hvD : v ∉ d.region := fun h1 => hDT h1 hvT
  have hph : p ∉ half := fun h1 => hvD (e ▸ hE.1.2.2.1.mapsTo h1)
  have hendA : J.e.turn (pt 0) ∉ F '' I := hpath ▸ end_path ok
  have hvI : v ∈ F '' I := hvF ▸ mem_image_of_mem _ hτI
  have hvp : v ≠ pole := fun h1 => by
    rcases turn_zero J.e with h2 | h2
    · have h3 := goal_out J.e (20 * J.L)
      have h4 : J.e.turn pole = pole := by
        revert h2; cases J.e <;> intro h2
        all_goals first
          | rfl
          | exact absurd (N17_2Ends.exchange_pt_zero.symm.trans h2) (OnePoint.infty_ne_coe (0 : ℂ))
      rw [h4, ← h1] at h3
      exact h3 hvn
    · exact hendA (by rw [h2, ← h1]; exact hvI)
  have hAv : A ∪ {v} = F '' Icc 0 τ := by
    rw [hA, ← hvF, ← image_singleton, ← image_union, Ico_union_right hτ.1]
  rcases boundary_cases hpc hph with rfl | rfl | ⟨s', c, hc, rfl⟩
  · exact absurd e.symm hv0
  · exact absurd (by rw [← hdp, e]; exact hvI) hendA
  rw [ray_abs hc] at e ⊢
  have hc0 : 0 < |c| := abs_pos.2 fun h1 => by rw [h1] at hc; exact absurd hc (by simp [Side.ray])
  have hreal : ∀ y : ℝ, d.f (realPt y) ∈ T := fun y => by
    refine boundary_mem_cut hTc (fun q hq => half_arrCut x hq) hD hE ?_ (N2_9.realPt_mem_closure_half y) ?_
    · rw [hdp]; exact half_arrCut x (turn_line J.e)
    · rintro ⟨w, hw, e'⟩
      rw [OnePoint.coe_injective e'] at hw
      exact lt_irrefl _ (show ((y : ℂ)).im > 0 from hw)
  have hline := near_bank (B := B' \ {v}) hE hpD hvp hvD hAcon hBcon
    (disjoint_left.2 fun w hw h1 => hDT h1 (hTAB ▸ Or.inl hw)) (disjoint_left.2 fun w hw h1 => hDT h1 (hTAB ▸ Or.inr hw.1)) hvA (fun h1 => h1.2 rfl)
    (by rw [hAv]; exact (isCompact_Icc.image_of_continuousOn (hFc.mono s1')).isClosed)
    (by
      rw [sdiff_union_self]
      exact (hBc.union (isCompact_Icc.image_of_continuousOn (hFc.mono s2)).isClosed).union isClosed_singleton)
    (hdis.mono_right sdiff_subset)
    (fun y => by
      have h1 := hreal y
      rw [hTAB] at h1
      by_cases h2 : d.f (realPt y) = v
      · exact Or.inr h2
      · exact Or.inl (h1.imp id fun h3 => ⟨h3, h2⟩))
    (hF0 ▸ mem_image_of_mem _ ⟨le_rfl, hτ0⟩) (fun h1 => hendA (hdp ▸ image_mono s1 h1)) (fun h1 => hendA (by rw [← hdp, h1]; exact hvI)) s' hc0 e
  -- this part of the slit is in the image of the core
  have hfill : F '' Icc 0 τ ⊆ O := by
    refine hτs.trans ?_
    have h1 : k.2.run '' Icc 0 t ⊆ (fun y' => Q.d.f (realPt (s.sign * y'))) '' Icc 0 |y| := by
      have hts : Icc 0 t ⊆ I := Icc_subset_Icc le_rfl ht.2.le
      refine arc_fill (abs_nonneg y) ((N11_3Fin.run_cont k.2).mono hts) (hk.simple.mono hts)
        (C.cont.comp (side_line s).continuousOn fun y' _ => N2_9.realPt_mem_closure_half _) ?_ ?_ et
      · rintro _ ⟨y', hy', rfl⟩
        exact hbank y' hy'
      · show Q.d.f (realPt (s.sign * 0)) = _
        rw [mul_zero, show realPt 0 = pt 0 by simp [realPt]]
        exact C.launch
    refine h1.trans ?_
    rintro _ ⟨y', hy', rfl⟩
    refine hOq _ (hrail _ ?_)
    rw [ray_abs hy]
    cases s
    · rw [uIcc_of_ge (by simp [Side.sign])]
      simp only [Side.sign]
      exact ⟨by linarith [hy'.2], by linarith [hy'.1]⟩
    · rw [uIcc_of_le (by simp [Side.sign])]
      simp only [Side.sign, one_mul]
      exact hy'
  -- along the line from the launch
  have h00 : realPt (s'.sign * 0) = pt 0 := by simp [realPt]
  have hstart : ∀ᶠ z in 𝓝[half] (pt 0), d.f z ∈ U := once _ h0f _ zero_mem_closure_half ha0.symm (ha0 ▸ hl0)
  refine spread (E := (fun y' => realPt (s'.sign * y')) '' Icc 0 |c|) hE.2 hd.comp (isPreconnected_Icc.image _ (side_line s').continuousOn) ?_ ?_
    (w₀ := pt 0) ⟨0, ⟨le_rfl, hc0.le⟩, h00⟩ hstart.frequently _ (mem_image_of_mem _ ⟨hc0.le, le_rfl⟩)
  · rintro _ ⟨y', -, rfl⟩
    exact N2_9.realPt_mem_closure_half _
  · rintro _ ⟨y', hy', rfl⟩
    have h1 : d.f (realPt (s'.sign * y')) ∈ O := hfill (hAv ▸ hline y' hy')
    filter_upwards [((hE.2 _ (N2_9.realPt_mem_closure_half _)).mono subset_closure) (hOo.mem_nhds h1), self_mem_nhdsWithin] with z hz hzh h2
    exact hDT (hE.1.2.2.1.mapsTo hzh) ((same _ hz).2 h2)

end Lib.N11_4Arb
end IGBlueprint
