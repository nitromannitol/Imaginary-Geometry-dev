import IGBlueprint.Lib.N28_1FinClose
import IGBlueprint.Lib.N28_1FinRadGood
import IGBlueprint.Lib.N20_0GapShifts

/-!
# Node 28.2, piece P4: the direction of the contacts along a loop

A simple radial strand returns at time `v` to its starting point and at a later time `v'` to
another point of the loop drawn before `c < v`. If the force sits at the driver at time `c`, this
order is impossible: the backward images of the two contacts keep their order, and the force lies
between the first one and the driver. For the plane ray this says that the contacts after a loop
run along the loop in the direction of time.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N28_2P4
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 RadSew IGBlueprint.Lib.N23_1Fin
open IGBlueprint.Lib.N28_1Fin

variable {W X : Angle}

/-! ### Reading from a later base time -/

theorem forceEq_shift (hF : ForceEq W X) (c : ℝ≥0) : ForceEq (shiftW W c) (shiftW X c) := by
  refine ⟨hF.cont.comp (continuous_const.add continuous_id), fun t => hF.mem _,
    fun t => N20_0.noCollisionTime_shift hF.coll c t, fun t => ?_⟩
  have h := hF.integral c.coe_nonneg (c + t).coe_nonneg
  rw [Real.toNNReal_coe, Real.toNNReal_coe] at h
  have h1 : cotInt (shiftW X c) t = ∫ u in (c : ℝ)..((c + t : ℝ≥0) : ℝ), Real.cot (X u.toNNReal / 2) := by
    unfold cotInt
    rw [show ((c + t : ℝ≥0) : ℝ) = (c : ℝ) + t by push_cast; ring]
    rw [show (c : ℝ) = c + 0 by ring, add_assoc, zero_add,
      ← intervalIntegral.integral_comp_add_left (fun u : ℝ => Real.cot (X u.toNNReal / 2))]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le t.coe_nonneg] at hu
    simp only [shiftW, RadSew.toNNReal_add hu.1]
  rw [h1, h]
  simp only [shiftW, add_zero]
  ring

theorem sideRule_shift (hS : SideRule W X) (c : ℝ≥0) : SideRule (shiftW W c) (shiftW X c) := by
  intro v hv ε hε
  obtain ⟨r, hr1, hr2, hr3⟩ := hS (c + v) (add_pos_of_nonneg_of_pos bot_le hv) (min ε v)
    (lt_min hε (NNReal.coe_pos.2 hv))
  have h1 : c < r := by
    rw [← NNReal.coe_lt_coe]
    push_cast at hr2
    linarith [min_le_right ε (v : ℝ)]
  obtain ⟨q, rfl⟩ := exists_add_of_le h1.le
  have hq : q < v := lt_of_add_lt_add_left hr1
  refine ⟨q, hq, ?_, ?_⟩
  · push_cast at hr2
    linarith [min_le_left ε (v : ℝ)]
  · rw [add_tsub_add_eq_tsub_left] at hr3
    rw [N23_1Fin.shiftW_shiftW]
    exact hr3

theorem backGap_shift {c v a : ℝ≥0} (hcv : c ≤ v) (hca : c ≤ a) :
    backGap (shiftW W c) (v - c) ((a - c : ℝ≥0) : ℝ) = backGap W v a := by
  unfold backGap coverStep
  rw [Real.toNNReal_coe, Real.toNNReal_coe, N23_1Fin.shiftW_shiftW, add_tsub_cancel_of_le hca,
    tsub_tsub_tsub_cancel_right hca]
  simp only [shiftW, add_tsub_cancel_of_le hca, add_tsub_cancel_of_le hcv]

theorem tip_shift_circle (hA : AllGen W) {c v : ℝ≥0} (hcv : c ≤ v) (hv : radialTip W v ∈ circle) :
    radialTip (shiftW W c) (v - c) ∈ circle := by
  have hA' := allGen_shift hA c
  rw [← radialCoverTip_exp hA'.cont (hA'.gen0 _), tip_step c v hcv, back_coe_of_circle hA hv hcv,
    ← N23_1Fin.cis_eq_exp]
  exact cis_mem_circle _

theorem tip_shift_ne (hA : AllGen W) {c u v : ℝ≥0} (hcu : c ≤ u) (hcv : c ≤ v)
    (h : radialTip W u ≠ radialTip W v) : radialTip (shiftW W c) (u - c) ≠ radialTip (shiftW W c) (v - c) := by
  intro he
  have hA' := allGen_shift hA c
  have key : ∀ w : ℝ≥0, c ≤ w → radialTip W w = radialInv W c (radialTip (shiftW W c) (w - c)) := fun w hw => by
    rw [← radialCoverTip_exp hA.cont (hA.gen0 w), ← radialCoverTip_exp hA'.cont (hA'.gen0 _),
      tip_step c w hw, ← back_read hA hw]
    exact ((radialCoverInv_spec hA.cont (hA.gen0 c)).2.2.2.2.2.1 _ (coverStep_im hA (by simp)))
  exact h (by rw [key u hcu, key v hcv, he])

/-! ### The direction -/

/-- **No backward contact.** -/
theorem no_backward (hA : AllGen W) (hF : ForceEq W X) (hS : SideRule W X) {c v v' : ℝ≥0}
    (hcv : c < v) (hvv : v < v') (hc : X c = 0 ∨ X c = 2 * π) (hv : radialTip W v ∈ circle)
    (hv' : radialTip W v' ∈ circle) (h0 : radialTip W v = radialTip W 0)
    (h1 : ∀ u < v', radialTip W u ≠ radialTip W v') (h2 : ∀ u, c ≤ u → u < v → radialTip W u ≠ radialTip W v) :
    False := by
  have hpi := Real.pi_pos
  have hA' := allGen_shift hA c
  have hF' := forceEq_shift hF c
  have hS' := sideRule_shift hS c
  have hcv' := hcv.trans hvv
  have t1 := tip_shift_circle hA hcv.le hv
  have t2 := tip_shift_circle hA hcv'.le hv'
  have p1 : 0 < v - c := tsub_pos_of_lt hcv
  have p2 : v - c < v' - c := tsub_lt_tsub_right_of_le hcv.le hvv
  have i1 : ∀ u < v - c, radialTip (shiftW W c) u ≠ radialTip (shiftW W c) (v - c) := fun u hu => by
    have h3 := tip_shift_ne hA (c := c) (u := c + u) (v := v) le_self_add hcv.le
      (h2 _ le_self_add (lt_tsub_iff_left.1 hu))
    rwa [add_tsub_cancel_left] at h3
  have i2 : ∀ u < v' - c, radialTip (shiftW W c) u ≠ radialTip (shiftW W c) (v' - c) := fun u hu => by
    have h3 := tip_shift_ne hA (c := c) (u := c + u) (v := v') le_self_add hcv'.le
      (h1 _ (lt_tsub_iff_left.1 hu))
    rwa [add_tsub_cancel_left] at h3
  have hord := contact_order hA' p2 t1 t2 (i2 _ p2)
  have e0 (w : ℝ≥0) (hw : c ≤ w) : backGap (shiftW W c) (w - c) 0 = backGap W w c := by
    have := backGap_shift (W := W) hw (le_refl c)
    rwa [tsub_self, NNReal.coe_zero] at this
  rw [backGap_shift hcv'.le hcv.le, e0 v hcv.le, e0 v' hcv'.le] at hord
  have hX0 : shiftW X c 0 = X c := by simp only [shiftW, add_zero]
  have q1 : ((v - c : ℝ≥0) : ℝ) ∈ Ico (0 : ℝ) ((v' - c : ℝ≥0) : ℝ) :=
    ⟨NNReal.coe_nonneg _, NNReal.coe_lt_coe.2 p2⟩
  have q0 (w : ℝ≥0) (hw : c < w) : (0 : ℝ) ∈ Ico (0 : ℝ) ((w - c : ℝ≥0) : ℝ) :=
    ⟨le_rfl, NNReal.coe_pos.2 (tsub_pos_of_lt hw)⟩
  -- the two backward gaps on `[0, c]`
  have hcI : (c : ℝ) ∈ Ico (0 : ℝ) v' := ⟨c.coe_nonneg, NNReal.coe_lt_coe.2 hcv'⟩
  have hc0 : (0 : ℝ) ∈ Icc (0 : ℝ) c := ⟨le_rfl, c.coe_nonneg⟩
  have hcc : (c : ℝ) ∈ Icc (0 : ℝ) c := ⟨c.coe_nonneg, le_rfl⟩
  have hsub : ∀ u ∈ Icc (0 : ℝ) c, u ∈ Ico (0 : ℝ) v' := fun u hu => ⟨hu.1, hu.2.trans_lt hcI.2⟩
  have hcvR : (c : ℝ) ≤ v := NNReal.coe_le_coe.2 hcv.le
  have hne := fun u hu k => backGap_ne hA hv' h1 (u := u) hu k
  have g1 : ContinuousOn (backGap W v) (Icc 0 (c : ℝ)) := (backGap_continuousOn hA).mono (Icc_subset_Icc_right hcvR)
  have g2 : ContinuousOn (backGap W v') (Icc 0 (c : ℝ)) :=
    (backGap_continuousOn hA).mono (Icc_subset_Icc_right hcI.2.le)
  have hle : ∀ u ∈ Icc (0 : ℝ) c, u.toNNReal ≤ c := fun u hu => Real.toNNReal_le_iff_le_coe.2 hu.2
  have hsep : ∀ u ∈ Icc (0 : ℝ) c, backGap W v' u - backGap W v u ≠ 0 := by
    intro u hu h
    have hu1 := (hle u hu).trans hcv.le
    have hu2 := (hle u hu).trans hcv'.le
    have h3 : (coverStep W u.toNNReal v' (W v')).re = (coverStep W u.toNNReal v (W v)).re := by
      unfold backGap at h
      linarith
    have h4 : coverStep W u.toNNReal v' (W v') = coverStep W u.toNNReal v (W v) := by
      rw [back_coe_of_circle hA hv' hu2, back_coe_of_circle hA hv hu1, h3]
    have h5 := back_read hA hu2
    rw [h4, back_read hA hu1] at h5
    apply h1 v hvv
    rw [← radialCoverTip_exp hA.cont (hA.gen0 v), ← radialCoverTip_exp hA.cont (hA.gen0 v'), h5]
  have hfc := g2.sub g1
  have hiv := intermediate_value_Icc c.coe_nonneg hfc
  have hiv' := intermediate_value_Icc' c.coe_nonneg hfc
  -- the first contact returns to the driver
  obtain ⟨k, hk⟩ : ∃ k : ℤ, backGap W v 0 = 2 * π * k := by
    have h3 := h0
    have h4 : radialCoverTip W 0 = (W 0 : ℂ) := radialCoverTip_zero hA.cont (hA.gen0 0)
    rw [← radialCoverTip_exp hA.cont (hA.gen0 v), ← radialCoverTip_exp hA.cont (hA.gen0 0),
      coverTip_eq_backGap hA hv, h4] at h3
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h3
    have h5 : ((W 0 + backGap W v 0 : ℝ) : ℂ) = ((W 0 + 2 * π * m : ℝ) : ℂ) := by
      refine mul_left_cancel₀ Complex.I_ne_zero (hm.trans ?_)
      push_cast; ring
    exact ⟨m, by linarith [Complex.ofReal_injective h5]⟩
  have hreal : ∀ u ∈ Icc (0 : ℝ) c, (coverStep W u.toNNReal v (W v)).im = 0 := fun u hu =>
    back_real_of_circle hA hv ((hle u hu).trans hcv.le)
  have hXc : Continuous fun u : ℝ => X u.toNNReal := hF.cont.comp continuous_real_toNNReal
  rcases hc with hc | hc
  · have b1 := backGap_right hA' hF' hS' (hX0.trans hc) p1 t1 i1 0 (q0 v hcv)
    have b2 := backGap_right hA' hF' hS' (hX0.trans hc) (p1.trans p2) t2 i2
    have b3 := b2 0 (q0 v' hcv')
    have b4 := b2 _ q1
    rw [e0 v hcv.le] at b1
    rw [e0 v' hcv'.le] at b3
    rw [backGap_shift hcv'.le hcv.le] at b4
    have h3 := hord.1 b4.1
    have hall := stay_between (backGap_continuousOn hA) hcI b3 (fun u hu => by simpa using hne u hu 0)
      (fun u hu => by simpa using hne u hu 1)
    have hlt : ∀ u ∈ Icc (0 : ℝ) c, backGap W v u < backGap W v' u := by
      intro u hu
      by_contra! hn
      have hg : ContinuousOn (fun a => backGap W v' a - backGap W v a) (Icc u c) := hfc.mono (Icc_subset_Icc_left hu.1)
      obtain ⟨a, ha, he⟩ := intermediate_value_Icc hu.2 hg
        (show (0 : ℝ) ∈ Icc (backGap W v' u - backGap W v u) (backGap W v' c - backGap W v c) from
          ⟨by linarith, by linarith⟩)
      exact hsep a ⟨hu.1.trans ha.1, ha.2⟩ he
    have h4 := hlt 0 hc0
    have h5 := (hall 0 (hsub 0 hc0)).2
    have h6 : k ≤ 0 := by
      by_contra! hk0
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
      nlinarith
    have h7 : backGap W v 0 ≤ 0 := by
      have : (k : ℝ) ≤ 0 := by exact_mod_cast h6
      rw [hk]; nlinarith
    have h8 := no_separation (f := fun u => backGap W v u - X u.toNNReal) c.coe_nonneg
      (g1.sub hXc.continuousOn) (by
        have := (hF.mem (0 : ℝ).toNNReal).1
        show backGap W v 0 - _ ≤ 0
        linarith) (fun a ha hpos =>
        gap_mono_right hA hF v (W v) ha.1 ha.2 hcvR (fun u hu => hreal u ⟨ha.1.trans hu.1, hu.2⟩) (fun u hu => by
          have hu' : u ∈ Icc (0 : ℝ) c := ⟨ha.1.trans hu.1, hu.2⟩
          have h9 := hpos u hu
          have h10 := hlt u hu'
          have h11 := (hall u (hsub u hu')).2
          exact ⟨by unfold backGap at h9; linarith, show backGap W v u < _ by linarith⟩))
    simp only [Real.toNNReal_coe, hc, sub_zero] at h8
    linarith [b1.1]
  · have b1 := backGap_left hA' hF' hS' (hX0.trans hc) p1 t1 i1 0 (q0 v hcv)
    have b2 := backGap_left hA' hF' hS' (hX0.trans hc) (p1.trans p2) t2 i2
    have b3 := b2 0 (q0 v' hcv')
    have b4 := b2 _ q1
    rw [e0 v hcv.le] at b1
    rw [e0 v' hcv'.le] at b3
    rw [backGap_shift hcv'.le hcv.le] at b4
    have h3 := hord.2 b4.2
    have hall := stay_between (backGap_continuousOn hA) hcI b3 (fun u hu => by simpa using hne u hu (-1))
      (fun u hu => by simpa using hne u hu 0)
    have hlt : ∀ u ∈ Icc (0 : ℝ) c, backGap W v' u < backGap W v u := by
      intro u hu
      by_contra! hn
      have hg : ContinuousOn (fun a => backGap W v' a - backGap W v a) (Icc u c) := hfc.mono (Icc_subset_Icc_left hu.1)
      obtain ⟨a, ha, he⟩ := intermediate_value_Icc' hu.2 hg
        (show (0 : ℝ) ∈ Icc (backGap W v' c - backGap W v c) (backGap W v' u - backGap W v u) from
          ⟨by linarith, by linarith⟩)
      exact hsep a ⟨hu.1.trans ha.1, ha.2⟩ he
    have h4 := hlt 0 hc0
    have h5 := (hall 0 (hsub 0 hc0)).1
    have h6 : 0 ≤ k := by
      by_contra! hk0
      have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk0
      nlinarith
    have h7 : 0 ≤ backGap W v 0 := by
      have : (0 : ℝ) ≤ k := by exact_mod_cast h6
      rw [hk]; positivity
    have hd (u : ℝ) : coverStep W u.toNNReal v ((W v+2*π : ℝ) : ℂ) = coverStep W u.toNNReal v (W v)+2*π := by
      have h := coverStep_deck hA (u := u.toNNReal) (v := v) (W v : ℂ) 1
      push_cast at h ⊢
      simpa using h
    have hre (u : ℝ) : (coverStep W u.toNNReal v ((W v+2*π : ℝ) : ℂ)).re-W u.toNNReal = backGap W v u+2*π := by
      rw [hd,Complex.add_re]
      unfold backGap
      simp only [Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,Complex.ofReal_re,Complex.ofReal_im]
      ring
    have h8 := no_separation (f := fun u => X u.toNNReal - (backGap W v u + 2 * π)) c.coe_nonneg
      (hXc.continuousOn.sub (g1.add continuousOn_const)) (by
        have := (hF.mem (0 : ℝ).toNNReal).2
        show _ - (backGap W v 0 + _) ≤ 0
        linarith) (fun a ha hpos => by
        have h2 := gap_mono_left hA hF v (W v + 2 * π) ha.1 ha.2 hcvR (fun u hu => by
          rw [hd, Complex.add_im, hreal u ⟨ha.1.trans hu.1, hu.2⟩]
          simp) (fun u hu => by
          have hu' : u ∈ Icc (0 : ℝ) c := ⟨ha.1.trans hu.1, hu.2⟩
          have h9 := hpos u hu
          have h10 := hlt u hu'
          have h11 := (hall u (hsub u hu')).1
          rw [hre]
          exact ⟨by linarith, by linarith⟩)
        rw [hre, hre] at h2
        exact h2)
    simp only [Real.toNNReal_coe, hc] at h8
    linarith [b1.2]

/-! ### The plane ray -/

variable {e : PlaneRay}

theorem eta_of_tip (hg : e.generated) (s : ℝ) {a b : ℝ≥0}
    (h : radialTip (e.inward s).W a = radialTip (e.inward s).W b) : e.η (s + a) = e.η (s + b) := by
  have h1 := (step_at hg s a).2.1
  have h2 := (step_at hg s b).2.1
  change e.inv s (pt (radialTip (e.inward s).W a)) = _ at h1
  change e.inv s (pt (radialTip (e.inward s).W b)) = _ at h2
  rw [h, h2] at h1
  exact (OnePoint.coe_injective h1).symm

/-- The two times of a repeat, in the reciprocal chart at the first one. -/
theorem tip_of_repeat (h : GoodPlane e) {y : ℝ} {v : ℝ≥0} (he : e.η y = e.η (y + v)) :
    radialTip (e.inward y).W v = radialTip (e.inward y).W 0 := by
  have hA := inward_allGen h.gen y
  have hc : radialTip (e.inward y).W v ∈ circle :=
    tip_circle_of_trace h.gen (he ▸ mem_insert_of_mem _ ⟨y, mem_Iic.2 le_rfl, rfl⟩)
  have h1 : e.inv y (pt (radialTip (e.inward y).W v)) = pt (e.η (y + v)) := (step_at h.gen y v).2.1
  rw [access_unique h y hc (by rw [h1, he]), ← radialCoverTip_exp hA.cont (hA.gen0 0),
    radialCoverTip_zero hA.cont (hA.gen0 0), inward_W0, N23_1Fin.cis_eq_exp]

/-- **The contacts after a loop follow the loop in the direction of time.** -/
theorem contact_direction (h : GoodPlane e) {u t s : ℝ} (hut : u < t) (hl : e.η u = e.η t)
    (hi : InjOn e.η (Ico u t)) (hs : InjOn e.η (Icc t s)) {r r' y y' : ℝ} (hr : r ∈ Ioc t s)
    (hr' : r' ∈ Ioc t s) (hy : y ∈ Icc u t) (hy' : y' ∈ Icc u t) (he : e.η r = e.η y)
    (he' : e.η r' = e.η y') : u < y ∧ y < t ∧ (r < r' → y < y') := by
  have hts : t ≤ s := hr.1.le.trans hr.2
  have key : ∀ {r y : ℝ}, r ∈ Ioc t s → y ∈ Icc u t → e.η r = e.η y → u < y ∧ y < t := by
    intro r y hr hy he
    have h0 : e.η r ≠ e.η t := fun h1 => hr.1.ne' (hs ⟨hr.1.le, hr.2⟩ ⟨le_rfl, hts⟩ h1)
    exact ⟨hy.1.lt_of_ne fun h1 => h0 (by rw [he, ← h1, hl]), hy.2.lt_of_ne fun h1 => h0 (by rw [he, h1])⟩
  obtain ⟨h1, h2⟩ := key hr hy he
  obtain ⟨h1', h2'⟩ := key hr' hy' he'
  refine ⟨h1, h2, fun hrr => ?_⟩
  by_contra! hle
  have hne : y' < y := hle.lt_of_ne fun h3 => hrr.ne (hs ⟨hr.1.le, hr.2⟩ ⟨hr'.1.le, hr'.2⟩ (by rw [he, he', h3]))
  -- the chart at the first time of the first contact
  have nn : ∀ {x : ℝ}, y ≤ x → ∃ v : ℝ≥0, y + (v : ℝ) = x := fun {x} hx =>
    ⟨⟨x - y, by linarith⟩, by change y + (x - y) = x; ring⟩
  obtain ⟨c, hc⟩ := nn h2.le
  obtain ⟨v, hv⟩ := nn (h2.le.trans hr.1.le)
  obtain ⟨v', hv'⟩ := nn (h2.le.trans hr'.1.le)
  have hcv : c < v := NNReal.coe_lt_coe.1 (by linarith [hr.1])
  have hvv : v < v' := NNReal.coe_lt_coe.1 (by linarith)
  have hX : gapOf e y c = 0 ∨ gapOf e y c = 2 * π := by
    unfold gapOf
    rw [hc]
    rcases collision_of_repeat h hut hl with h3 | h3
    · exact Or.inr (by rw [h3, sub_zero])
    · exact Or.inl (by rw [h3]; unfold fullTurn; ring)
  refine no_backward (inward_allGen h.gen y) (inward_forceEq (h.passive y)) (inward_sideRule h y) hcv hvv hX
    (tip_circle_of_trace h.gen ?_) (tip_circle_of_trace h.gen ?_) (tip_of_repeat h ?_) ?_ ?_
  · rw [hv, he]; exact mem_insert_of_mem _ ⟨y, mem_Iic.2 le_rfl, rfl⟩
  · rw [hv', he']; exact mem_insert_of_mem _ ⟨y', mem_Iic.2 hle, rfl⟩
  · rw [hv, he]
  · intro w hw h3
    have h4 := eta_of_tip h.gen y h3
    rw [hv'] at h4
    have hw' : y + (w : ℝ) < r' := by rw [← hv']; linarith [NNReal.coe_lt_coe.2 hw]
    have hw0 := w.coe_nonneg
    rcases lt_or_ge (y + (w : ℝ)) t with h5 | h5
    · have h6 := hi ⟨by linarith, h5⟩ ⟨h1'.le, h2'⟩ (h4.trans he')
      linarith
    · exact hw'.ne (hs ⟨h5, hw'.le.trans hr'.2⟩ ⟨hr'.1.le, hr'.2⟩ h4)
  · intro w hw1 hw2 h3
    have h4 := eta_of_tip h.gen y h3
    rw [hv] at h4
    have hw' : y + (w : ℝ) < r := by rw [← hv]; linarith [NNReal.coe_lt_coe.2 hw2]
    have hw0 : t ≤ y + (w : ℝ) := by rw [← hc]; linarith [NNReal.coe_le_coe.2 hw1]
    exact hw'.ne (hs ⟨hw0, hw'.le.trans hr.2⟩ ⟨hr.1.le, hr.2⟩ h4)

end IGBlueprint.Lib.N28_2P4
