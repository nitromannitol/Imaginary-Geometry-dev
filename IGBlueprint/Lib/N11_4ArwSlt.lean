import IGBlueprint.Lib.N11_4ArwRoot
import IGBlueprint.Lib.N11_4ArvSlt

/-!
# Node 11.4, the arrival at `redraw` and `walk s`: the slit of a chord (`SlitStepG`)

The proof of `N11_4Arv.slitStep` with `Fit`, `Arcs` and `ChdA`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Arw

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Arv
open IGBlueprint.Lib.N11_4Wlk (Fit)
open IGBlueprint.Lib.N12_2Fin (level_closed)
open IGBlueprint.Lib.N11_3Fin (seg seg_trace seg_ends seg_through seg_through_eq seg_after seg_run seg_cont run_cont I0 I1 w_closed)

local notation "I" => unitInterval

variable {J : Junction} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ} {x : ArrChord}

theorem chd_back_trace (x : ArrChord) : (x.back J .redraw).trace = arrPath J .redraw x := by
  rw [show x.back J .redraw = x.P.rev.map (arrShift J .redraw x) from rfl,
    N6_3Fin.map_trace_of (arrShift J .redraw x).continuous, N14_1.trace_rev_eq]
  rfl

theorem chd_back_start (ok : ChdA J x r N₀ B₀) : (x.back J .redraw).start = (x.zoomed J .redraw).launch := by
  rw [show x.back J .redraw = x.P.rev.map (arrShift J .redraw x) from rfl,
    N6_3Fin.map_start_of (arrShift J .redraw x).continuous, N31_6.start_rev, ← ok.tip]
  rfl

theorem chd_back_simple (ok : ChdA J x r N₀ B₀) : (x.back J .redraw).Simple :=
  N7_4Fin.simple_map' (N7_4.simple_rev_curve ok.path_simple) (arrShift J .redraw x).continuous.continuousOn
    (arrShift J .redraw x).injective.injOn

/-- The box lies within the level `4L`. -/
theorem fit_box_near (hJ : Fit J) : (J.box .free).F.box.valid ∧ (J.box .free).F.box.area ⊆ J.e.near (-(4 * J.L)) := by
  have hB : (J.box .free).F.box = (J.A.mid J.i).B := hJ.box.box
  have hv := hJ.vband
  rw [hB]
  exact ⟨hv.1, fun p hp => Front.band_near J.e hJ.pos (hv.1.2.2 hp) (hv.2.1 hp)⟩

/-- **The times of the slit.** `T` is the first time at the level `20L`, `t` the end of the central arc. -/
theorem chd_times (hJ : Fit J) (ok : ChdA J x r N₀ B₀) : ∃ T t : ℝ, 0 < T ∧ T ≤ t ∧ t ≤ 1 ∧
    (x.back J .redraw).part 0 t ∈ J.midK J.i ∧ (∀ u ∈ Icc t 1, (x.back J .redraw).run u ∉ J.e.near (-(15 * J.L))) ∧
    (∀ y ∈ I, y < T → (x.back J .redraw).run y ∉ extendedLevel J.e (-(20 * J.L))) ∧
    (x.back J .redraw).run T ∈ extendedLevel J.e (-(20 * J.L)) ∧
    (∀ y ∈ Ico 0 T, (x.back J .redraw).run y ∈ J.e.near (-(20 * J.L))) ∧
    (x.key J .redraw).2 = seg (x.back J .redraw).run 0 T := by
  set c := x.back J .redraw with hc
  set F := c.run with hFd
  have hF : ContinuousOn F I := run_cont c
  have hA : IsClosed (extendedLevel J.e (-(20 * J.L))) := level_closed _ _
  obtain ⟨t, ht, hK, hfar, hlate⟩ := ok.central
  obtain ⟨T, hT, a1, a2, a3⟩ := seg_through hF I0 I1 hA
  simp only [sub_zero, one_mul, zero_add] at a1 a2 a3
  have h0 : F 0 ∈ J.e.near (-(20 * J.L)) := by
    have h := ok.launch
    rw [← chd_back_start ok] at h
    obtain ⟨z, hz, e⟩ := h
    exact near_sub J.e (by linarith [hJ.pos]) ((fit_box_near hJ).2 ⟨z, hz.1, e⟩)
  obtain ⟨v, hv, hvA⟩ := meets_level ht.1 (hF.mono (Icc_subset_Icc le_rfl ht.2)) h0 hfar
  have hvI : v ∈ I := ⟨hv.1, hv.2.trans ht.2⟩
  have hTv : T ≤ v := not_lt.1 fun h => a1 v hvI h hvA
  have hTA : F T ∈ extendedLevel J.e (-(20 * J.L)) := by
    rcases hT.2.lt_or_eq with h | h
    · exact a2 h
    · rw [show T = v from le_antisymm hTv (h ▸ hvI.2)]
      exact hvA
  refine ⟨T, t, ?_, hTv.trans hv.2, ht.2, hK, hlate, a1, hTA, fun y hy => ?_, ?_⟩
  · exact hT.1.lt_of_ne fun h => level_off hTA (h ▸ h0)
  · by_contra h
    have hy1 : y ≤ 1 := hy.2.le.trans hT.2
    obtain ⟨w, hw, hwA⟩ := meets_level hy.1 (hF.mono (Icc_subset_Icc le_rfl hy1)) h0 h
    exact a1 w ⟨hw.1, hw.2.trans hy1⟩ (hw.2.trans_lt hy.2) hwA
  · show c.through _ = _
    conv_lhs => rw [seg_run c, a3]

/-- **B3.** -/
theorem slitStepG : SlitStepG := by
  intro J hJ hA r N₀ B₀ x ok
  obtain ⟨T, t, hT0, hTt, ht1, hK, hlate, hoff, hTA, hin, hk⟩ := chd_times hJ ok
  set c := x.back J .redraw with hc
  set F := c.run with hFd
  have hL := hJ.pos
  have hF : ContinuousOn F I := run_cont c
  have hFi : InjOn F I := chd_back_simple ok
  have hTI : T ∈ I := ⟨hT0.le, hTt.trans ht1⟩
  have ht0 : 0 < t := hT0.trans_le hTt
  have htI : t ∈ I := ⟨ht0.le, ht1⟩
  have hTfar : F T ∈ far J := level_off hTA
  have hpt : c.part 0 t = seg F 0 t := rfl
  obtain ⟨-, -, hSt, -⟩ := hA.arc _ hK
  obtain ⟨hB, hBn⟩ := fit_box_near hJ
  have hBe : (J.box .free).F.box = (J.A.mid J.i).B := hJ.box.box
  have hktr : (x.key J .redraw).2.trace = F '' Icc 0 T := by
    rw [hk, seg_trace hF I0 hTI, uIcc_of_le hT0.le]
  have hkst : (x.key J .redraw).2.start = F 0 := by rw [hk]; exact (seg_ends hF I0 hTI).1
  have hkfin : (x.key J .redraw).2.finish = F T := by rw [hk]; exact (seg_ends hF I0 hTI).2
  have hctr : c.trace = F '' I := rfl
  have hstart : F 0 ∈ (J.box .free).F.box.v := by
    have h := ok.launch
    rwa [← chd_back_start ok] at h
  have hptr : (c.part 0 t).trace = F '' Icc 0 t := by rw [hpt, seg_trace hF I0 htI, uIcc_of_le ht0.le]
  -- a central arc does not come back
  have hstage : ∀ y ∈ Icc 0 t, ∀ y' ∈ Icc 0 t, y ≤ y' → F y ∉ J.e.near (-(8 * J.L)) → F y' ∉ J.e.near (-(6 * J.L)) := by
    intro y hy y' hy' hyy h
    obtain ⟨φ, m1, m2, -, -, p3⟩ := seg_clock hF htI
    have h3 : y / t ∈ I := ⟨div_nonneg hy.1 ht0.le, (div_le_one ht0).2 hy.2⟩
    have h4 : y' / t ∈ I := ⟨div_nonneg hy'.1 ht0.le, (div_le_one ht0).2 hy'.2⟩
    have h5 := hSt.2 (φ (y / t)) (m2 h3) (φ (y' / t)) (m2 h4) (m1 h3 h4 (div_le_div_of_nonneg_right hyy ht0.le))
    rw [hpt, p3 _ h3, p3 _ h4, mul_div_cancel₀ _ ht0.ne', mul_div_cancel₀ _ ht0.ne'] at h5
    exact h5 h
  -- the crossing of the box
  obtain ⟨T', hT', b1, b2, b3⟩ := seg_through hF I0 I1 (w_closed hB)
  simp only [sub_zero, one_mul, zero_add] at b1 b2 b3
  have hcw : c.through (J.box .free).F.box.w = seg F 0 T' := by conv_lhs => rw [seg_run c, b3]
  have hcross : Crosses (J.box .free).F.box (seg F 0 T') := by
    have hv := hJ.box.valid
    exact hv.2.2.2.2.2.2.2.1 _ (hcw ▸ ok.crossing)
  have hTw : F T' ∈ (J.box .free).F.box.w := by
    have h := hcross.2.2.1
    rwa [(seg_ends hF I0 hT').2] at h
  have hTT : T' < T := by
    by_contra h
    have h1 : F T ∈ (seg F 0 T').trace := by
      rw [seg_trace hF I0 hT', uIcc_of_le hT'.1]
      exact mem_image_of_mem F ⟨hT0.le, not_lt.1 h⟩
    obtain ⟨z, hz, e⟩ := hcross.2.2.2 h1
    exact hTfar (near_sub J.e (by linarith) (hBn ⟨z, hz.1.1, e⟩))
  have hq : T' / T ∈ I := ⟨div_nonneg hT'.1 hT0.le, (div_le_one hT0).2 hTT.le⟩
  have hqe : 0 + (T - 0) * (T' / T) = T' := by rw [zero_add, sub_zero, mul_div_cancel₀ _ hT0.ne']
  have hkw : (x.key J .redraw).2.through (J.box .free).F.box.w = seg F 0 T' := by
    rw [hk, seg_through_eq hF I0 hTI (w_closed hB) hq ?_ ?_, hqe]
    · intro y hy hlt
      refine b1 _ (N11_3Fin.mid_mem I0 hTI hy) ?_
      rw [zero_add, sub_zero]
      rwa [lt_div_iff₀ hT0, mul_comm] at hlt
    · rw [hqe]; exact hTw
  have hkfrom : (J.box .free).F.box.fromW (x.key J .redraw).2 = seg F T' T := by
    show (x.key J .redraw).2.after ((x.key J .redraw).2.through _) = _
    have h := seg_after hF I0 hTI hq
    rw [hqe] at h
    rw [hkw, hk, h]
  have hcfrom : (J.box .free).F.box.fromW c = seg F T' 1 := by
    show c.after (c.through _) = _
    have h := seg_after hF I0 I1 hT'
    rw [sub_zero, one_mul, zero_add] at h
    rw [hcw]
    conv_lhs => rw [seg_run c]
    exact h
  have hsubt : (x.key J .redraw).2.trace ⊆ (c.part 0 t).trace := by
    rw [hktr, hptr]; exact image_mono (Icc_subset_Icc le_rfl hTt)
  refine ⟨?_, ?_⟩
  · refine
      { fam := ⟨_, hK, ?_, ?_, hsubt⟩
        simple := ?_
        start := hkst ▸ hstart
        finish := hkfin ▸ hTfar
        before := ?_
        low := hSt.1.mono_left hsubt
        late := ?_
        crossing := ?_
        first := ?_
        center := ?_ }
    · rw [hpt, (seg_ends hF I0 htI).1, ← hBe]; exact hstart
    · have hs : T / t ∈ I := ⟨div_nonneg hT0.le ht0.le, (div_le_one ht0).2 hTt⟩
      have he : 0 + (t - 0) * (T / t) = T := by rw [zero_add, sub_zero, mul_div_cancel₀ _ ht0.ne']
      rw [hk, hpt, seg_through_eq hF I0 htI (level_closed _ _) hs ?_ ?_, he]
      · intro y hy hlt
        refine hoff _ (N11_3Fin.mid_mem I0 htI hy) ?_
        rw [zero_add, sub_zero]
        rwa [lt_div_iff₀ ht0, mul_comm] at hlt
      · rw [he]; exact hTA
    · rw [hk]
      refine N11_3Fin.simple_ofFun (seg_cont hF I0 hTI) fun u hu v hv e => ?_
      have h := hFi (N11_3Fin.mid_mem I0 hTI hu) (N11_3Fin.mid_mem I0 hTI hv) e
      rw [zero_add, zero_add, sub_zero] at h
      exact mul_left_cancel₀ hT0.ne' h
    · intro u hu
      obtain ⟨φ, -, -, p1, p2, p3⟩ := seg_clock hF hTI
      obtain ⟨s, hs, rfl⟩ := p2 u (Ico_subset_Icc_self hu)
      rw [hk, p3 s hs]
      have hs1 : s < 1 := hs.2.lt_of_ne fun h => hu.2.ne (by rw [h, p1])
      exact hin _ ⟨mul_nonneg hT0.le hs.1, mul_lt_of_lt_one_right hT0 hs1⟩
    · intro u hu v hv huv
      obtain ⟨φ, m1, -, -, p2, p3⟩ := seg_clock hF hTI
      obtain ⟨s, hs, rfl⟩ := p2 u hu
      obtain ⟨s', hs', rfl⟩ := p2 v hv
      have hmem : ∀ s ∈ I, T * s ∈ Icc 0 t := fun s hs =>
        ⟨mul_nonneg hT0.le hs.1, (mul_le_of_le_one_right hT0.le hs.2).trans hTt⟩
      have key : ∀ s₁ ∈ I, ∀ s₂ ∈ I, s₁ ≤ s₂ → F (T * s₁) ∉ Win J → F (T * s₂) ∉ J.e.near (-(6 * J.L)) := fun s₁ h₁ s₂ h₂ hle h =>
        hstage _ (hmem s₁ h₁) _ (hmem s₂ h₂) (mul_le_mul_of_nonneg_left hle hT0.le)
          fun h' => h (near_sub J.e (by linarith) h')
      rcases le_total s s' with h | h
      · rw [hk, p3 s hs, p3 s' hs']
        exact key s hs s' hs' h
      · rw [le_antisymm huv (m1 hs' hs h), hk, p3 s' hs']
        exact key s' hs' s' hs' le_rfl
    · rw [hkw, ← hcw]
      exact ok.crossing
    · rw [hktr, hkst]
      refine Subset.trans (inter_subset_inter_left _ ?_) ok.first
      exact image_mono (Icc_subset_Icc le_rfl hTI.2)
    · refine ok.center.mono_left ?_
      show ((J.box .free).F.box.fromW (x.key J .redraw).2).trace ⊆ ((J.box .free).F.box.fromW c).trace
      rw [hkfrom, hcfrom, seg_trace hF hT' hTI, seg_trace hF hT' I1, uIcc_of_le hTT.le, uIcc_of_le hT'.2]
      exact image_mono (Icc_subset_Icc le_rfl hTI.2)
  · have hmem : ∀ u ∈ I, T + (1 - T) * u ∈ Icc T 1 := fun u hu =>
      ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 hTI.2) hu.1),
        by nlinarith [mul_le_of_le_one_right (sub_nonneg.2 hTI.2) hu.2]⟩
    have hsub : Icc T 1 ⊆ I := Icc_subset_Icc hT0.le le_rfl
    refine
      { tip := hkst.trans (chd_back_start ok)
        rest := ⟨fun u => F (T + (1 - T) * u), seg_cont hF hTI I1, ?_, ?_, ?_, ?_⟩ }
    · rw [hkfin]
      show F (T + (1 - T) * 0) = F T
      rw [mul_zero, add_zero]
    · have h1 : (fun u => F (T + (1 - T) * u)) '' Icc 0 1 = F '' Icc T 1 := by
        have h2 := seg_trace hF hTI I1
        rw [N11_3Fin.seg, N5_2.trace_ofFun (seg_cont hF hTI I1), uIcc_of_le hTI.2] at h2
        exact h2
      rw [h1, hktr, ← image_union, Icc_union_Icc_eq_Icc hT0.le hTI.2, ← chd_back_trace, ← hc, hctr]
    · intro u hu
      have h1 := hmem u hu
      show F (T + (1 - T) * u) ∉ _
      rcases le_total (T + (1 - T) * u) t with h2 | h2
      · exact hstage T ⟨hT0.le, hTt⟩ _ ⟨hT0.le.trans h1.1, h2⟩ h1.1 fun h => hTfar (near_sub J.e (by linarith) h)
      · exact fun h => hlate _ ⟨h2, h1.2⟩ (near_sub J.e (by linarith) h)
    · intro u hu h
      have h1 := hmem u hu
      rw [hktr] at h
      obtain ⟨v, hv, e⟩ := h
      have h2 : v = T + (1 - T) * u := hFi ⟨hv.1, hv.2.trans hTI.2⟩ (hsub h1) e
      rw [hkfin]
      show F (T + (1 - T) * u) = F T
      rw [le_antisymm (h2 ▸ hv.2) h1.1]

end Lib.N11_4Arw
end IGBlueprint
