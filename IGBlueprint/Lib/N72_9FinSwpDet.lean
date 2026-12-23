import IGBlueprint.Lib.N72_9FinSwpFil
import IGBlueprint.Lib.N80_3FinLocMrk
import IGBlueprint.Lib.N61_2Fin
import IGBlueprint.Lib.N35_3TurnPath
import IGBlueprint.Lib.N38_3FinWin

/-!
# Node 72.9, `SweepStep`: the full fusion (deterministic)

`full_trace`: let `Fl` hold for the driver after every rational time. At the time `T` of a full fusion every point of the circle is on the trace.
A point which is not visited is free up to `T` (`Fl` from `0`). A restart just before `T` has still a free point at `T` (`restart_free`: its trace is small),
so by `Fl` for the restart the point is free at `T`. But at a full fusion the circle has no free point (`no_free`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N72_9FinSwp
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen ForceEq coverStep_near tip_step radialCoverTip_im_nonneg')
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverInv radialCoverTip_exp radialCoverInv_spec)
open IGBlueprint.Lib.RadSew (shiftW)

variable {W : Angle}

theorem cis_exp (u : ℝ) : cis u = Complex.exp (Complex.I * u) := by unfold cis; rw [mul_comm]

theorem cis_mem (u : ℝ) : cis u ∈ closure D := by rw [D, closure_ball _ one_ne_zero, mem_closedBall_zero_iff, norm_cis]

theorem cis_not (u : ℝ) : cis u ∉ D := by rw [D, mem_ball_zero_iff, norm_cis]; exact lt_irrefl _

/-- A point of the circle in the closure of the domain is the image of a point of the circle. -/
theorem circle_pre {t : ℝ≥0} (hg : diskGenerated W t) {y : ℝ} (h : cis y ∈ closure (radialDomain W t)) : ∃ u : ℝ, radialInv W t (cis u) = cis y := by
  have h1 : closure (radialDomain W t) ⊆ radialInv W t '' closure D := by
    refine closure_minimal ?_ ((isCompact_of_isClosed_isBounded isClosed_closure isBounded_ball.closure).image_of_continuousOn hg.1).isClosed
    rw [← hg.2.2.1.image_eq]
    exact image_mono subset_closure
  obtain ⟨v, hv, e⟩ := h1 h
  have h2 : v ∉ D := fun h2 => by
    have h3 := hg.2.2.1.mapsTo h2
    rw [e, hg.2.2.2.2.2] at h3
    exact cis_not y (connectedComponentIn_subset _ _ h3).1
  have h3 : ‖v‖ = 1 := by
    rw [D, closure_ball _ one_ne_zero, mem_closedBall_zero_iff] at hv
    rw [D, mem_ball_zero_iff, not_lt] at h2
    exact le_antisymm hv h2
  obtain ⟨u, hu⟩ := (Complex.norm_eq_one_iff _).1 h3
  exact ⟨u, by rw [← e, ← hu]; rfl⟩

/-- **At a full fusion the circle has no free point.** -/
theorem no_free (hA : AllGen W) {P : Angle} (hP : ForceEq W P) {T : ℝ≥0} (h : (P 0 = 0 ∧ P T = 2 * π) ∨ (P 0 = 2 * π ∧ P T = 0)) {y : ℝ}
    (hy : cis y ∈ closure (radialDomain W T)) : cis y ∈ radialTip W '' Icc 0 T := by
  have hg := hA.gen0 T
  obtain ⟨u, hu⟩ := circle_pre hg hy
  have fin : ∀ u' : ℝ, cis u' = cis u → radialCoverInv W T u' ∈ radialCoverTip W '' Icc 0 T ∪ {((W 0 : ℝ) : ℂ)} → cis y ∈ radialTip W '' Icc 0 T := fun u' h1 h2 => by
    have h3 := (radialCoverInv_spec hA.cont hg).2.2.2.2.2.1 (u' : ℂ) (by simp)
    rw [← cis_exp, h1, hu] at h3
    rcases h2 with ⟨s, hs, e⟩ | h2
    · exact ⟨s, hs, by rw [← radialCoverTip_exp hA.cont (hA.gen0 s), e, h3]⟩
    · refine ⟨0, ⟨le_rfl, zero_le⟩, ?_⟩
      rw [mem_singleton_iff] at h2
      rw [N38_3Fin.tip_zero hA, cis_exp, ← h2, h3]
  have turn : ∀ a : ℝ, cis (toIcoMod Real.two_pi_pos a u) = cis u := fun a => by
    unfold cis
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-toIcoDiv Real.two_pi_pos a u, ?_⟩
    rw [toIcoMod]; push_cast; rw [zsmul_eq_mul]; ring
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have hm := toIcoMod_mem_Ico Real.two_pi_pos (W T) u
    have := N80_3Fin.Loc.arc_left hA hP T (toIcoMod Real.two_pi_pos (W T) u) ⟨hm.1, by rw [h1]; exact hm.2.le⟩
    rw [h0, add_zero, Icc_self, image_singleton] at this
    exact fin _ (turn _) this
  · have hm := toIcoMod_mem_Ico Real.two_pi_pos (W T - 2 * π) u
    have := N80_3Fin.Loc.arc_right hA hP T (toIcoMod Real.two_pi_pos (W T - 2 * π) u) ⟨by rw [h1, add_zero]; exact hm.1, by linarith [hm.2]⟩
    rw [h0, add_sub_cancel_right, Icc_self, image_singleton] at this
    exact fin _ (turn _) this

/-- **A short piece of the path is on one side of the center**, and the opposite point of the circle is free. -/
theorem restart_free (hA : AllGen W) {s T₀ : ℝ≥0} (h : ∀ t ≤ T₀, ‖radialCoverTip (shiftW W s) t - W s‖ ≤ 1) :
    cis (W s + π) ∈ closure (radialDomain (shiftW W s) T₀) \ radialTip (shiftW W s) '' Icc 0 T₀ := by
  have hA' := N28_1Fin.allGen_shift hA s
  let f : ℂ → ℝ := fun z => (cis (-W s) * z).re
  have hpos : ∀ t ≤ T₀, 0 < f (radialTip (shiftW W s) t) := fun t ht => by
    show 0 < (cis (-W s) * radialTip (shiftW W s) t).re
    rw [← radialCoverTip_exp hA'.cont (hA'.gen0 t), cis_exp, ← Complex.exp_add]
    set ζ := radialCoverTip (shiftW W s) t
    rw [Complex.exp_re]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
    have h1 : (Complex.I * ((-W s : ℝ) : ℂ) + Complex.I * ζ).im = (ζ - W s).re := by simp; ring
    have h2 := abs_le.1 ((Complex.abs_re_le_norm _).trans (h t ht))
    rw [h1]
    constructor <;> linarith [h2.1, h2.2, Real.pi_gt_three]
  have hray : ∀ x : ℝ, f (x * cis (W s + π)) = -x := fun x => by
    show (cis (-W s) * (x * cis (W s + π))).re = -x
    have : cis (-W s) * cis (W s + π) = -1 := by
      unfold cis
      rw [← Complex.exp_add, ← Complex.exp_pi_mul_I]
      congr 1; push_cast; ring
    rw [mul_left_comm, this]; simp
  let G : Set ℂ := (fun x : ℝ => (x : ℂ) * cis (W s + π)) '' Ico 0 1
  have hG : G ⊆ radialDomain (shiftW W s) T₀ := by
    rw [(hA'.gen0 T₀).2.2.2.2.2]
    refine IsPreconnected.subset_connectedComponentIn ((isPreconnected_Ico).image _ (by fun_prop)) ⟨0, ⟨le_rfl, one_pos⟩, by simp⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨by rw [D, mem_ball_zero_iff, norm_mul, norm_cis, mul_one, Complex.norm_real, Real.norm_of_nonneg hx.1]; exact hx.2, ?_⟩
    rintro ⟨t, ht, e⟩
    have h1 := hpos t ht.2
    rw [e, hray] at h1
    linarith [hx.1]
  refine ⟨closure_mono hG ?_, ?_⟩
  · have hc : Continuous fun x : ℝ => (x : ℂ) * cis (W s + π) := by fun_prop
    have h1 : (1 : ℝ) ∈ closure (Ico (0 : ℝ) 1) := by rw [closure_Ico zero_ne_one]; exact ⟨zero_le_one, le_rfl⟩
    simpa using image_closure_subset_closure_image hc ⟨1, h1, rfl⟩
  · rintro ⟨t, ht, e⟩
    have h1 := hpos t ht.2
    have h2 := hray 1
    rw [Complex.ofReal_one, one_mul] at h2
    rw [e, h2] at h1
    linarith

/-- **`Fl` for the restarted driver**, read without the turn. -/
theorem fl_shift (hA : AllGen W) {s : ℝ≥0} (hF : Fl fun t => W (s + t) - W s) {t : ℝ≥0} {e y : ℝ}
    (he : cis e ∈ closure (radialDomain (shiftW W s) t) \ radialTip (shiftW W s) '' Icc 0 t) (hy : cis y ∉ closure (radialDomain (shiftW W s) t)) :
    cis y ∈ radialTip (shiftW W s) '' Icc 0 t := by
  have hA' := N28_1Fin.allGen_shift hA s
  have e1 : (fun t => W (s + t) - W s) = fun t => -W s + shiftW W s t := funext fun t => by show _ = -W s + W (s + t); ring
  have e2 : (fun t => W (s + t) - W s) = fun t => shiftW W s t + -W s := funext fun t => by show _ = W (s + t) + -W s; ring
  have hne : cis (-W s) ≠ 0 := Complex.exp_ne_zero _
  have hadd : ∀ x : ℝ, cis (x - W s) = cis (-W s) * cis x := fun x => by unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hcl : ∀ x : ℝ, cis (x - W s) ∈ closure (radialDomain (fun t => W (s + t) - W s) t) ↔ cis x ∈ closure (radialDomain (shiftW W s) t) := fun x => by
    rw [e1, N20_1.closure_radialDomain_rotate, hadd]
    exact (mul_right_injective₀ hne).mem_set_image
  have htr : ∀ x : ℝ, cis (x - W s) ∈ radialTip (fun t => W (s + t) - W s) '' Icc 0 t ↔ cis x ∈ radialTip (shiftW W s) '' Icc 0 t := fun x => by
    have : radialTip (fun t => W (s + t) - W s) = fun u => cis (-W s) * radialTip (shiftW W s) u := funext fun u => by
      rw [e2]; exact N35_3.tip_turn hA'.cont (hA'.gen0 u) _
    rw [this, hadd]
    constructor
    · rintro ⟨u, hu, h⟩; exact ⟨u, hu, mul_right_injective₀ hne h⟩
    · rintro ⟨u, hu, h⟩; exact ⟨u, hu, congrArg (cis (-W s) * ·) h⟩
  by_cases h1 : cis (y - W s) = 1
  · refine ⟨0, ⟨le_rfl, zero_le⟩, ?_⟩
    rw [N38_3Fin.tip_zero hA']
    show cis (W (s + 0)) = _
    rw [add_zero]
    refine mul_right_injective₀ hne ?_
    show cis (-W s) * cis (W s) = cis (-W s) * cis y
    rw [← hadd, ← hadd, h1, sub_self]; simp [cis]
  · exact (htr y).1 (hF t (e - W s) (y - W s) ⟨(hcl e).2 he.1, fun h => he.2 ((htr e).1 h)⟩ (fun h => hy ((hcl y).1 h)) h1)

/-- **At a full fusion the circle is on the trace.** -/
theorem full_trace (hA : AllGen W) (h0 : W 0 = 0) (hF : ∀ s : ℚ, Fl fun t => W ((s : ℝ).toNNReal + t) - W (s : ℝ).toNNReal) {P : Angle} (hP : ForceEq W P) {T : ℝ≥0}
    (h : (P 0 = 0 ∧ P T = 2 * π) ∨ (P 0 = 2 * π ∧ P T = 0)) (hfree : ∀ t < T, ∃ e : ℝ, cis e ∈ closure (radialDomain W t) \ radialTip W '' Icc 0 t) (y : ℝ) :
    cis y ∈ radialTip W '' Icc 0 T := by
  by_contra hn
  have hT : 0 < T := pos_iff_ne_zero.2 fun hT => by
    rw [hT] at h
    have := Real.pi_pos
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  obtain ⟨δ, hδ, hnear⟩ := coverStep_near hA T (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨δ', hδ', hc⟩ := Metric.continuous_iff.1 hA.cont T (1 / 4) (by norm_num)
  -- a rational time just before `T`
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 0 ((T : ℝ) - min δ δ') < T from max_lt (NNReal.coe_pos.2 hT) (by linarith [lt_min hδ hδ']))
  have hq0 : (0 : ℝ) ≤ q := (le_max_left _ _).trans hq1.le
  have hqd : (T : ℝ) - q < min δ δ' := by linarith [(le_max_right 0 ((T : ℝ) - min δ δ')).trans_lt hq1]
  have hFs := hF q
  set s : ℝ≥0 := (q : ℝ).toNNReal with hs
  have hsq : (s : ℝ) = q := Real.coe_toNNReal _ hq0
  have hsT : s < T := NNReal.coe_lt_coe.1 (by rw [hsq]; exact hq2)
  have hW : ∀ v : ℝ≥0, s ≤ v → v ≤ T → |W v - W T| < 1 / 4 := fun v h1 h2 => by
    have := hc v (by
      rw [NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 h2))]
      have h3 : (s : ℝ) ≤ v := NNReal.coe_le_coe.2 h1
      linarith [min_le_right δ δ'])
    rwa [Real.dist_eq] at this
  have hsum : s + (T - s) = T := add_tsub_cancel_of_le hsT.le
  have hcont := (hA.gen0 s).1
  have hA' := N28_1Fin.allGen_shift hA s
  -- the point is free at the time `s`
  have h1 : cis y ∈ closure (radialDomain W s) := by
    by_contra h1
    obtain ⟨e, he⟩ := hfree s hsT
    have hF0 := hF 0
    have e0 : (fun t => W (((0 : ℚ) : ℝ).toNNReal + t) - W ((0 : ℚ) : ℝ).toNNReal) = W := funext fun t => by simp [h0]
    rw [e0] at hF0
    refine hn (image_mono (Icc_subset_Icc_right hsT.le) (hF0 s e y he h1 fun h => hn ⟨0, ⟨le_rfl, zero_le⟩, ?_⟩))
    rw [N38_3Fin.tip_zero hA, h0, h]; simp [cis]
  obtain ⟨y₁, hy₁⟩ := circle_pre (hA.gen0 s) h1
  -- after the restart
  have h2 : cis y₁ ∉ radialTip (shiftW W s) '' Icc 0 (T - s) := by
    rintro ⟨t, ht, e⟩
    refine hn ⟨s + t, ⟨zero_le, by rw [← hsum]; exact add_le_add_right ht.2 s⟩, ?_⟩
    rw [RadSew.radialTip_add hA.cont hcont (hA'.gen0 t).1, e, hy₁]
  have h3 := restart_free hA (s := s) (T₀ := T - s) fun t ht => by
    have hv : s + t ≤ T := by rw [← hsum]; exact add_le_add_right ht s
    have e1 := tip_step (W := W) s (s + t) le_self_add
    rw [add_tsub_cancel_left] at e1
    have e2 := hnear s (s + t) le_self_add hv (by
      have : ((s + t : ℝ≥0) : ℝ) ≤ T := NNReal.coe_le_coe.2 hv
      linarith [min_le_left δ δ']) (W (s + t)) (by simp)
    rw [← e1] at e2
    have e3 : ‖((W (s + t) : ℝ) : ℂ) - W s‖ ≤ 1 / 2 := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have a1 := abs_lt.1 (hW (s + t) le_self_add hv)
      have a2 := abs_lt.1 (hW s le_rfl hsT.le)
      exact abs_le.2 ⟨by linarith [a1.1, a2.2], by linarith [a1.2, a2.1]⟩
    calc _ = ‖(radialCoverTip (shiftW W s) t - W (s + t)) + ((W (s + t) : ℝ) - W s)‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
      _ ≤ 1 := by linarith
  have h4 : cis y₁ ∈ closure (radialDomain (shiftW W s) (T - s)) := by
    by_contra h4
    exact h2 (fl_shift hA hFs h3 h4)
  have h5 : cis y ∈ closure (radialDomain W T) := by
    have hD : radialDomain (shiftW W s) (T - s) ⊆ closure D := by
      rw [(hA'.gen0 (T - s)).2.2.2.2.2]
      exact ((connectedComponentIn_subset _ _).trans sdiff_subset).trans subset_closure
    rw [← hsum, N20_1.radialDomain_add hA.cont, ← hy₁]
    exact ((hcont _ (cis_mem y₁)).mono hD).mem_closure_image h4
  exact hn (no_free hA hP h h5)

end IGBlueprint.Lib.N72_9FinSwp
