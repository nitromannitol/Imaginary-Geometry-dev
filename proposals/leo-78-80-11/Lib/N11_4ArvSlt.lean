import IGBlueprint.Lib.N11_4ArvRoot
import IGBlueprint.Lib.N12_2FinRec
import IGBlueprint.Lib.S2_N11_4Front
import IGBlueprint.Lib.N7_4FreeLeft
import IGBlueprint.Lib.N7_4FinC

/-!
# Node 11.4, the arrival: the slit of a chord (`SlitStep`)

The path drawn so far, read from the tip backwards, starts with a central arc. The key is its part up to the level `20L`.
That level is reached within the central arc, after the crossing of the box. From there on the path stays beyond the
level `6L`: within the central arc by `Staged`, after it by `startIn`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Arv

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre
open IGBlueprint.Lib.N12_2Fin (level_iff near_iff level_closed tip)
open IGBlueprint.Lib.N11_3Fin (seg seg_trace seg_ends seg_through seg_through_eq seg_after seg_run seg_cont run_cont I0 I1 w_closed)

local notation "I" => unitInterval

/-! ### Levels -/

theorem level_off {e : End} {d : ℝ} {p : Sph} (h : p ∈ extendedLevel e d) : p ∉ e.near d := fun hn => by
  obtain ⟨h0, h1, h2⟩ := level_iff.1 h
  rcases near_iff.1 hn with h3 | ⟨-, -, h3⟩
  · cases e
    exacts [h0 h3, h1 h3]
  · exact absurd h2 h3.ne'

theorem level_of_closure {e : End} {D : ℝ} {p : Sph} (h : p ∈ closure (e.near (-D))) (hn : p ∉ e.near (-D)) :
    p ∈ extendedLevel e (-D) := by
  have h1 : ∀ D' > D, p ∈ e.near (-D') := fun D' hD => closure_near e hD h
  have ht : p ≠ tip e := fun h2 => hn (near_iff.2 (Or.inl h2))
  obtain ⟨h0, hp, -⟩ := (near_iff.1 (h1 (D + 1) (by linarith))).resolve_left ht
  refine level_iff.2 ⟨h0, hp, le_antisymm (not_lt.1 fun h2 => hn (near_iff.2 (Or.inr ⟨h0, hp, h2⟩))) ?_⟩
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  have h2 := ((near_iff.1 (h1 (D + ε) (by linarith))).resolve_left ht).2.2
  linarith

/-- A path which leaves the levels within `D` meets the level `D`. -/
theorem meets_level {e : End} {D : ℝ} {F : ℝ → Sph} {s : ℝ} (hs : 0 ≤ s) (hF : ContinuousOn F (Icc 0 s))
    (h0 : F 0 ∈ e.near (-D)) (h1 : F s ∉ e.near (-D)) : ∃ v ∈ Icc 0 s, F v ∈ extendedLevel e (-D) := by
  by_contra hn
  push Not at hn
  have hc : IsPreconnected (F '' Icc 0 s) := isPreconnected_Icc.image _ hF
  obtain ⟨p, ⟨v, hv, rfl⟩, h2, h3⟩ := hc (e.near (-D)) (closure (e.near (-D)))ᶜ (isOpen_near e _) isClosed_closure.isOpen_compl
    (by
      rintro _ ⟨v, hv, rfl⟩
      by_contra h
      rw [mem_union, not_or, mem_compl_iff, not_not] at h
      exact hn v hv (level_of_closure h.2 h.1))
    ⟨_, mem_image_of_mem _ ⟨le_rfl, hs⟩, h0⟩
    ⟨_, mem_image_of_mem _ ⟨hs, le_rfl⟩, fun h => hn s ⟨hs, le_rfl⟩ (level_of_closure h h1)⟩
  exact h3 (subset_closure h2)

/-! ### The path read backwards -/

variable {J : Junction} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ} {x : ArrChord}

theorem back_eq (x : ArrChord) : x.back J .free = x.P.rev.map (arrShift J .free x) := rfl

theorem back_trace (x : ArrChord) : (x.back J .free).trace = arrPath J .free x := by
  rw [back_eq, N6_3Fin.map_trace_of (arrShift J .free x).continuous, N14_1.trace_rev_eq]
  rfl

theorem back_start (ok : x.OK J .free r N₀ B₀) : (x.back J .free).start = (x.zoomed J .free).launch := by
  rw [back_eq, N6_3Fin.map_start_of (arrShift J .free x).continuous, N31_6.start_rev, ← ok.tip]
  rfl

theorem back_simple (ok : x.OK J .free r N₀ B₀) : (x.back J .free).Simple :=
  N7_4Fin.simple_map' (N7_4.simple_rev_curve ok.path_simple) (arrShift J .free x).continuous.continuousOn
    (arrShift J .free x).injective.injOn

/-- In the window a flank is on the real line. -/
theorem arr_window (ok : x.OK J .free r N₀ B₀) (t : Side) :
    arrShift J .free x '' (x.c t).trace ∩ J.e.near (-(20 * J.L)) ⊆ closure t.physicalRay := by
  rintro _ ⟨⟨w, hw, rfl⟩, hz⟩
  have hf : (x.c t).trace ∩ J.e.near (x.height J .free - 20 * J.L) ⊆ closure t.physicalRay := ok.flanks t
  have hw' : w ∈ J.e.near (-(20 * J.L) + x.height J .free) := (near_dil _ _ _ _).1 hz
  rw [neg_add_eq_sub] at hw'
  have hmem := hf ⟨hw, hw'⟩
  refine closure_mono ?_ (image_closure_subset_closure_image (arrShift J .free x).continuous (mem_image_of_mem _ hmem))
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  have ha : (0 : ℝ) < Real.exp (-(J.e.sign * x.height J .free)) := Real.exp_pos _
  refine ⟨Real.exp (-(J.e.sign * x.height J .free)) * u, ?_, ?_⟩
  · show 0 < t.sign * (Real.exp (-(J.e.sign * x.height J .free)) * u)
    rw [mul_left_comm]
    exact mul_pos ha hu
  · show pt ((Real.exp (-(J.e.sign * x.height J .free)) * u : ℝ) : ℂ) =
      pt ((Real.exp (-(J.e.sign * x.height J .free)) : ℂ) * (u : ℂ))
    rw [Complex.ofReal_mul]

/-- The box lies within the level `20L`. -/
theorem box_near (hJ : J.OK) : (J.box .free).F.box.valid ∧ (J.box .free).F.box.area ⊆ J.e.near (-(4 * J.L)) := by
  have hbox := hJ.models.midBox J.i
  have hval := hJ.valid.1 J.i
  have hB : (J.box .free).F.box = (J.A.mid J.i).B := hbox.box
  rw [hB]
  exact ⟨hval.1, fun p hp => Front.band_near J.e hJ.pos (hval.1.2.2 hp) (hval.2.1 hp)⟩

/-- The run of a piece in its own clock. -/
theorem seg_clock {F : ℝ → Sph} (hF : ContinuousOn F I) {b : ℝ} (hb : b ∈ I) :
    ∃ φ : ℝ → ℝ, MonotoneOn φ I ∧ MapsTo φ I I ∧ φ 1 = 1 ∧ (∀ t ∈ I, ∃ s ∈ I, φ s = t) ∧
      ∀ s ∈ I, (seg F 0 b).run (φ s) = F (b * s) := by
  obtain ⟨φ, h1, -, h3, -, h4, h5, h6⟩ := N11_1FinFin.clock_exists (seg_cont hF I0 hb)
  exact ⟨φ, h1, h3, h4, h5, fun s hs => (h6 s hs).trans (by rw [zero_add, sub_zero])⟩

/-- **The times of the slit.** `T` is the first time at the level `20L`, `t` the end of the central arc. -/
theorem exists_times (hJ : J.OK) (ok : x.OK J .free r N₀ B₀) : ∃ T t : ℝ, 0 < T ∧ T ≤ t ∧ t ≤ 1 ∧
    (x.back J .free).part 0 t ∈ J.midK J.i ∧ (∀ u ∈ Icc t 1, (x.back J .free).run u ∉ J.e.near (-(15 * J.L))) ∧
    (∀ y ∈ I, y < T → (x.back J .free).run y ∉ extendedLevel J.e (-(20 * J.L))) ∧
    (x.back J .free).run T ∈ extendedLevel J.e (-(20 * J.L)) ∧
    (∀ y ∈ Ico 0 T, (x.back J .free).run y ∈ J.e.near (-(20 * J.L))) ∧
    (x.key J .free).2 = seg (x.back J .free).run 0 T := by
  set c := x.back J .free with hc
  set F := c.run with hFd
  have hF : ContinuousOn F I := run_cont c
  have hA : IsClosed (extendedLevel J.e (-(20 * J.L))) := level_closed _ _
  obtain ⟨t, ht, hK, hfar, hlate⟩ := ok.central
  obtain ⟨T, hT, a1, a2, a3⟩ := seg_through hF I0 I1 hA
  simp only [sub_zero, one_mul, zero_add] at a1 a2 a3
  have h0 : F 0 ∈ J.e.near (-(20 * J.L)) := by
    have h := ok.launch
    rw [← back_start ok] at h
    obtain ⟨z, hz, e⟩ := h
    exact near_sub J.e (by linarith [hJ.pos]) ((box_near hJ).2 ⟨z, hz.1, e⟩)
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

/-- **A1.** -/
theorem slitStep : SlitStep := by
  intro J hJ r N₀ B₀ x ok
  obtain ⟨T, t, hT0, hTt, ht1, hK, hlate, hoff, hTA, hin, hk⟩ := exists_times hJ ok
  set c := x.back J .free with hc
  set F := c.run with hFd
  have hF : ContinuousOn F I := run_cont c
  have hFi : InjOn F I := back_simple ok
  have hTI : T ∈ I := ⟨hT0.le, hTt.trans ht1⟩
  have ht0 : 0 < t := hT0.trans_le hTt
  have htI : t ∈ I := ⟨ht0.le, ht1⟩
  have hTfar : F T ∈ far J := level_off hTA
  have hpt : c.part 0 t = seg F 0 t := rfl
  obtain ⟨-, hKhalf, -, -, hSt, -⟩ := (hJ.central.midCompact J.i).2 _ hK
  obtain ⟨hB, hBn⟩ := box_near hJ
  have hktr : (x.key J .free).2.trace = F '' Icc 0 T := by
    rw [hk, seg_trace hF I0 hTI, uIcc_of_le hT0.le]
  have hkst : (x.key J .free).2.start = F 0 := by rw [hk]; exact (seg_ends hF I0 hTI).1
  have hkfin : (x.key J .free).2.finish = F T := by rw [hk]; exact (seg_ends hF I0 hTI).2
  have hctr : c.trace = F '' I := rfl
  -- the crossing of the box
  obtain ⟨T', hT', b1, b2, b3⟩ := seg_through hF I0 I1 (w_closed hB)
  simp only [sub_zero, one_mul, zero_add] at b1 b2 b3
  have hcw : c.through (J.box .free).F.box.w = seg F 0 T' := by conv_lhs => rw [seg_run c, b3]
  have hcross : Crosses (J.box .free).F.box (seg F 0 T') := by
    have hv := (hJ.models.midBox J.i).valid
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
    exact hTfar (near_sub J.e (by linarith [hJ.pos]) (hBn ⟨z, hz.1.1, e⟩))
  have hq : T' / T ∈ I := ⟨div_nonneg hT'.1 hT0.le, (div_le_one hT0).2 hTT.le⟩
  have hqe : 0 + (T - 0) * (T' / T) = T' := by rw [zero_add, sub_zero, mul_div_cancel₀ _ hT0.ne']
  have hkw : (x.key J .free).2.through (J.box .free).F.box.w = seg F 0 T' := by
    rw [hk, seg_through_eq hF I0 hTI (w_closed hB) hq ?_ ?_, hqe]
    · intro y hy hlt
      refine b1 _ (N11_3Fin.mid_mem I0 hTI hy) ?_
      rw [zero_add, sub_zero]
      rwa [lt_div_iff₀ hT0, mul_comm] at hlt
    · rw [hqe]; exact hTw
  have hkfrom : (J.box .free).F.box.fromW (x.key J .free).2 = seg F T' T := by
    show (x.key J .free).2.after ((x.key J .free).2.through _) = _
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
  refine ⟨?_, ?_⟩
  · refine
      { fam := ⟨_, hK, ?_⟩
        simple := ?_
        half := ?_
        start := ?_
        finish := hkfin ▸ hTfar
        before := ?_
        crossing := ?_
        first := ?_
        center := ?_ }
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
    · rw [hktr]
      refine Subset.trans ?_ hKhalf
      rw [hpt, seg_trace hF I0 htI, uIcc_of_le ht0.le]
      exact image_mono (Icc_subset_Icc le_rfl hTt)
    · rw [hkst]
      have h := ok.launch
      rwa [← back_start ok] at h
    · intro u hu
      obtain ⟨φ, -, -, p1, p2, p3⟩ := seg_clock hF hTI
      obtain ⟨s, hs, rfl⟩ := p2 u (Ico_subset_Icc_self hu)
      rw [hk, p3 s hs]
      have hs1 : s < 1 := hs.2.lt_of_ne fun h => hu.2.ne (by rw [h, p1])
      exact hin _ ⟨mul_nonneg hT0.le hs.1, mul_lt_of_lt_one_right hT0 hs1⟩
    · rw [hkw, ← hcw]
      exact ok.crossing
    · rw [hktr, hkst]
      refine Subset.trans (inter_subset_inter_left _ ?_) ok.first
      exact image_mono (Icc_subset_Icc le_rfl hTI.2)
    · refine ok.center.mono_left ?_
      rw [hkfrom, hcfrom, seg_trace hF hT' hTI, seg_trace hF hT' I1, uIcc_of_le hTT.le, uIcc_of_le hT'.2]
      exact image_mono (Icc_subset_Icc le_rfl hTI.2)
  · have hmem : ∀ u ∈ I, T + (1 - T) * u ∈ Icc T 1 := fun u hu =>
      ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 hTI.2) hu.1),
        by nlinarith [mul_le_of_le_one_right (sub_nonneg.2 hTI.2) hu.2]⟩
    have hsub : Icc T 1 ⊆ I := Icc_subset_Icc hT0.le le_rfl
    refine
      { tip := hkst.trans (back_start ok)
        rest := ⟨fun u => F (T + (1 - T) * u), seg_cont hF hTI I1, ?_, ?_, ?_, ?_⟩
        flank := arr_window ok }
    · rw [hkfin]
      show F (T + (1 - T) * 0) = F T
      rw [mul_zero, add_zero]
    · have h1 : (fun u => F (T + (1 - T) * u)) '' Icc 0 1 = F '' Icc T 1 := by
        have h2 := seg_trace hF hTI I1
        rw [N11_3Fin.seg, N5_2.trace_ofFun (seg_cont hF hTI I1), uIcc_of_le hTI.2] at h2
        exact h2
      rw [h1, hktr, ← image_union, Icc_union_Icc_eq_Icc hT0.le hTI.2, ← back_trace, ← hc, hctr]
    · intro u hu
      have h1 := hmem u hu
      set s := T + (1 - T) * u with hsd
      show F s ∉ _
      rcases le_total s t with h2 | h2
      · obtain ⟨φ, m1, m2, -, -, p3⟩ := seg_clock hF htI
        have h3 : T / t ∈ I := ⟨div_nonneg hT0.le ht0.le, (div_le_one ht0).2 hTt⟩
        have h4 : s / t ∈ I := ⟨div_nonneg (hT0.le.trans h1.1) ht0.le, (div_le_one ht0).2 h2⟩
        have h5 := hSt.2 (φ (T / t)) (m2 h3) (φ (s / t)) (m2 h4)
          (m1 h3 h4 (div_le_div_of_nonneg_right h1.1 ht0.le))
        rw [hpt, p3 _ h3, p3 _ h4, mul_div_cancel₀ _ ht0.ne', mul_div_cancel₀ _ ht0.ne'] at h5
        exact h5 fun h => hTfar (near_sub J.e (by linarith [hJ.pos]) h)
      · exact fun h => hlate s ⟨h2, h1.2⟩ (near_sub J.e (by linarith [hJ.pos]) h)
    · intro u hu h
      have h1 := hmem u hu
      rw [hktr] at h
      obtain ⟨v, hv, e⟩ := h
      have h2 : v = T + (1 - T) * u := hFi ⟨hv.1, hv.2.trans hTI.2⟩ (hsub h1) e
      rw [hkfin]
      show F (T + (1 - T) * u) = F T
      rw [le_antisymm (h2 ▸ hv.2) h1.1]

end Lib.N11_4Arv
end IGBlueprint
