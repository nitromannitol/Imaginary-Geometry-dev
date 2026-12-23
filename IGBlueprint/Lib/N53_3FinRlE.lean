import IGBlueprint.Lib.N53_3FinRlD

/-!
# Node 53.3: the secants of the flank along the right bank

`bank_sec`: the secants of the flank from a point `y` on the right bank to the new right end have the turn of the cell as argument.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_3Fin.Ba

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2FinLaw (isOpen_H convex_H)
open IGBlueprint.Lib.N59_2Fin (RH)
open IGBlueprint.Lib.N48_2Fin (Cut Fc Ac Ex vp vp_edge Fc_eq)
open IGBlueprint.Lib.N53_2Fin (CCut Fl Fl_H Fl_diff exch_H vp_extent)

variable {l : Lens} {A : Curve} {W : ℝ}

/-- The chart of the cut is continuous up to the line. -/
theorem Fc_cont (C : CCut A W) : ContinuousOn (Fc A) {z | 0 ≤ z.im} := by
  have hHo : IsOpen H := isOpen_H
  intro z hz
  have hz' : z ∈ H ∪ Complex.ofReal '' univ := by
    rcases (show 0 ≤ z.im from hz).eq_or_lt with h | h
    · exact Or.inr ⟨z.re, trivial, Complex.ext (by simp) (by simp [← h])⟩
    · exact Or.inl h
  have h1 : ContinuousOn A.hydroChart (closure half) := C.cut.hydroAt.hydro.1.2
  have h2 : ContinuousOn (fun w : ℂ => A.hydroChart (pt w)) {w | 0 ≤ w.im} :=
    h1.comp OnePoint.continuous_coe.continuousOn fun w hw => N59_2Fin.pt_mem_closure hw
  have h3 : ContinuousWithinAt (fun w : ℂ => pt (Fc A w)) {w | 0 ≤ w.im} z :=
    (h2 z hz).congr (fun w hw => (C.chart w hw).symm) (C.chart z hz).symm
  exact OnePoint.isOpenEmbedding_coe.isInducing.continuousWithinAt_iff.2 h3

/-- The right bank. -/
theorem Fc_right (C : CCut A W) {y : ℝ} (hy : A.endImage .right ≤ y) : ∃ x : ℝ, 0 < x ∧ Fc A y = x ∧
    ∀ w : ℝ, A.endImage .right ≤ w → w ≠ y → Fc A w ≠ Fc A y := by
  have hv := C.cut.valid
  have key : ∀ w : ℝ, A.endImage .right < w → ∃ x : ℝ, A.halfCut.extent .right 1 < x ∧ Fc A w = x ∧ N29_4Fin.Bv (vp A) 1 x = w := fun w hw => by
    obtain ⟨x, h1, h2⟩ := N29_8Fin.exists_Bv hv (d := .right) (t := 1) (y := w) (by rw [vp_edge]; simpa [Side.sign] using hw)
    refine ⟨x, by rw [← vp_extent]; simpa [Side.sign] using h1, ?_, h2⟩
    rw [Fc_eq, ← h2]; exact N29_8Fin.Fi_Bv hv h1
  have he : Fc A (A.endImage .right) = ((A.halfCut.extent .right 1 : ℝ) : ℂ) := by rw [C.edge]; simp [Side.sign]
  have hp := C.pos .right
  rcases hy.eq_or_lt with rfl | hy
  · refine ⟨_, hp, he, fun w h1 h2 e => ?_⟩
    obtain ⟨x, a1, a2, -⟩ := key w (lt_of_le_of_ne h1 h2.symm)
    rw [a2, he] at e
    exact a1.ne' (Complex.ofReal_injective e)
  · obtain ⟨x, a1, a2, a3⟩ := key y hy
    refine ⟨x, hp.trans a1, a2, fun w h1 h2 e => ?_⟩
    rcases h1.eq_or_lt with rfl | h1
    · rw [a2, he] at e
      exact a1.ne (Complex.ofReal_injective e)
    · obtain ⟨x', b1, b2, b3⟩ := key w h1
      rw [a2, b2] at e
      exact h2 (by rw [← b3, ← a3, Complex.ofReal_injective e])

theorem Fc_adm (C : CCut A W) {y : ℝ} (hy : A.endImage .right < y) : Adm (Fc A) (Ac A) y (A.endImage .right) := by
  obtain ⟨x, -, h2, h3⟩ := Fc_right C hy.le
  obtain ⟨x', -, h2', -⟩ := Fc_right C le_rfl
  have hs : ∀ t : ℝ, Hx t ⊆ {z | 0 ≤ z.im} := fun t z hz => Hx_cl hz
  have hr : ∀ (t : ℝ), ∀ z ∈ H, ((t : ℝ) : ℂ) ≠ Fc A z := fun t z hz e => real_notMem t (e ▸ N48_2Fin.Fc_mem C.cut hz)
  exact ⟨C.cut.conf.1, C.cut.conf.2.injOn, C.cut.lift, (Fc_cont C).mono (hs _), (Fc_cont C).mono (hs _), fun z hz => h2 ▸ hr x z hz,
    fun z hz => h2' ▸ hr x' z hz, hy.ne', (h3 _ le_rfl hy.ne).symm⟩

/-- **The secants of the hydrodynamic chart along the right bank are positive.** -/
theorem Fc_sec (C : CCut A W) {y : ℝ} (hy : A.endImage .right < y) {S : ℂ × ℂ → ℝ} (hS : Sc2 (Fc A) (Ac A) y (A.endImage .right) S) :
    S (y, A.endImage .right) = 0 := by
  have hA := Fc_adm C hy
  have hcc := Fc_cont C
  have hR : 0 < y - A.endImage .right := sub_pos.2 hy
  have hb : ∀ t : ℝ, (t : ℂ) ∈ ball (y : ℂ) (y - A.endImage .right) → A.endImage .right < t := fun t ht => by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at ht; linarith [ht.1]
  obtain ⟨κ, R, h1, -, h3, -, -, -, h7, h8, h9⟩ := germ_at (G := Fc A) hR (hcc.mono inter_subset_right) (C.cut.conf.1.mono inter_subset_right)
    (C.cut.conf.2.injOn.mono inter_subset_right) (fun z hz => N48_2Fin.Fc_mem C.cut hz.2) (fun t ht => by
      obtain ⟨x, -, e, -⟩ := Fc_right C (hb t ht).le; rw [e]; simp)
  have hI : ∀ w ∈ Ico (A.endImage .right) y, A.endImage .right ≤ w ∧ w ≠ y := fun w hw => ⟨hw.1, hw.2.ne⟩
  have hreal : ∀ w : ℝ, A.endImage .right ≤ w → (Fc A w).im = 0 := fun w hw => by
    obtain ⟨x, -, e, -⟩ := Fc_right C hw; rw [e]; simp
  have k := real_sec hA hS (I := Ico (A.endImage .right) y) (convex_Ico _ _) (by simp) ⟨le_rfl, hy⟩
    (by rw [closure_Ico hy.ne]; exact ⟨hy.le, le_rfl⟩)
    (hcc.mono (by
      rintro z (hz | ⟨w, -, rfl⟩)
      · exact le_of_lt (show 0 < z.im from hz)
      · show (0 : ℝ) ≤ ((w : ℝ) : ℂ).im; simp))
    (by rintro w (rfl | hw); exacts [hreal _ hy.le, hreal _ hw.1])
    (fun w hw => (Fc_right C hy.le).choose_spec.2.2 w hw.1 hw.2.ne)
    (fun w hw z hz e => by
      have h0 := hreal w hw.1
      rw [e] at h0
      exact absurd h0 (ne_of_gt (N48_2Fin.Fc_mem C.cut hz))) h1 h3 h7 h9
  have := N29_3R.neBot y
  have k1 : Tendsto (Ac A) (𝓝[H] (y : ℂ)) (𝓝 0) := (C.cut.out (d := .right) (y := y) (by simpa [Side.sign] using hy)).2
  have k2 : Tendsto (fun z => S (y, A.endImage .right) + (deriv κ z).arg) (𝓝[H] (y : ℂ)) (𝓝 (S (y, A.endImage .right) + 0)) := by
    refine tendsto_const_nhds.add ?_
    have h5 : ContinuousAt (deriv κ) y := (h3.diff.deriv isOpen_ball).continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self h1))
    have h6 : ContinuousAt Complex.arg (deriv κ y) := Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl h7))
    have h10 := (h6.comp h5).tendsto
    rw [Function.comp_apply, Complex.arg_eq_zero_iff.2 ⟨h7.le, h8⟩] at h10
    exact h10.mono_left nhdsWithin_le_nhds
  rw [add_zero] at k2
  exact tendsto_nhds_unique (k2.congr' (by filter_upwards [k] with z hz using hz.symm)) k1

/-- **The secants of the flank along the right bank.** -/
theorem bank_sec (hv : l.valid) (C : CCut A W) {y : ℝ} (hy : A.endImage .right < y) (hB : Adm (Fl l A) (thF l A) y (A.endImage .right))
    (hF : ∀ t : ℝ, Fl l A t = l.liftMap (-(Fc A t)⁻¹)) {S : ℂ × ℂ → ℝ} (hS : Sc2 (Fl l A) (thF l A) y (A.endImage .right) S) :
    S (y, A.endImage .right) = l.turn (-(Fc A y)⁻¹) (-(Fc A (A.endImage .right))⁻¹) := by
  have hc := Fc_adm C hy
  obtain ⟨V, hV⟩ := hc.exists_sc2
  have hv0 := Fc_sec C hy hV
  have hne : ∀ t : ℝ, ∀ z ∈ Hx t, Fc A z ≠ 0 := by
    rintro t z (rfl | hz)
    · exact C.ne t
    · exact Fc_ne C hz
  have him : ∀ t : ℝ, A.endImage .right ≤ t → ∀ z ∈ Hx t, 0 ≤ (Fc A z).im := by
    rintro t ht z (rfl | hz)
    · obtain ⟨x, -, e, -⟩ := Fc_right C ht; rw [e]; simp
    · exact le_of_lt (N48_2Fin.Fc_mem C.cut hz)
  have hmi : ∀ t : ℝ, A.endImage .right ≤ t → ∀ z ∈ Hx t, -(Fc A z)⁻¹ ∈ closure H \ {0} := fun t ht z hz => by
    refine ⟨?_, by simpa using hne t z hz⟩
    have h1 : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
    rw [h1]
    show 0 ≤ (-(Fc A z)⁻¹).im
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_nonneg (him t ht z hz) (Complex.normSq_nonneg _)
  have hEq : ∀ t : ℝ, ∀ z ∈ Hx t, Fl l A z = l.liftMap (-(Fc A z)⁻¹) := by
    rintro t z (rfl | hz)
    · exact hF t
    · exact (Fl_H hv C hz).2.1
  have hFi : ∀ p ∈ Hx y ×ˢ Hx (A.endImage .right), p.1 ≠ p.2 → Fc A p.1 ≠ Fc A p.2 := fun p hp h => by
    rcases hc.cases hp.1 hp.2 with ⟨h1, h2⟩ | ⟨-, h2⟩
    · exact fun e => h (C.cut.conf.2.injOn h1 h2 e)
    · exact h2.symm
  have hT := hv.2.2.2.2
  have ci : ∀ t : ℝ, ContinuousOn (fun z => -(Fc A z)⁻¹) (Hx t) := fun t => (((Fc_cont C).mono fun z hz => Hx_cl hz).inv₀ (hne t)).neg
  have ca : ∀ t : ℝ, A.endImage .right ≤ t → ContinuousOn (fun z => (Fc A z).arg) (Hx t) := fun t ht =>
    (argc_cont (S := {z | 0 ≤ z.im ∧ z ≠ 0}) (fun z hz => hz.1) fun z hz => hz.2).comp ((Fc_cont C).mono fun z hz => Hx_cl hz)
      fun z hz => ⟨him t ht z hz, hne t z hz⟩
  have key := sc2_gen (L := fun p => l.turn (-(Fc A p.1)⁻¹) (-(Fc A p.2)⁻¹) + (-(Fc A p.1).arg - (Fc A p.2).arg) + V p) hB hS ?_ ?_ ?_
  · rw [key]
    obtain ⟨x, h1, h2, -⟩ := Fc_right C hy.le
    obtain ⟨x', h1', h2', -⟩ := Fc_right C le_rfl
    dsimp only
    rw [hv0, h2, h2', Complex.arg_ofReal_of_nonneg h1.le, Complex.arg_ofReal_of_nonneg h1'.le]; ring
  · refine ContinuousOn.add (ContinuousOn.add ?_ ?_) (hV.cont.mono fun p hp => hp.1)
    · refine hT.1.comp (((ci y).comp continuous_fst.continuousOn fun p hp => hp.1.1).prodMk ((ci _).comp continuous_snd.continuousOn fun p hp => hp.1.2)) ?_
      exact fun p hp => ⟨hmi y hy.le _ hp.1.1, hmi _ le_rfl _ hp.1.2, fun e => hFi p hp.1 hp.2 (inv_injective (neg_injective e))⟩
    · exact (((ca y hy.le).comp continuous_fst.continuousOn fun p hp => hp.1.1).neg).sub ((ca _ le_rfl).comp continuous_snd.continuousOn fun p hp => hp.1.2)
  · rintro ⟨z, w⟩ ⟨hz, hw⟩ hzw
    have h0 := hne _ z hz
    have h0' := hne _ w hw
    have hne' : Fc A z ≠ Fc A w := hFi (z, w) ⟨hz, hw⟩ hzw
    have hine : -(Fc A z)⁻¹ ≠ -(Fc A w)⁻¹ := fun e => hne' (inv_injective (neg_injective e))
    have b1 := (hT.2 _ (hmi y hy.le z hz) _ (hmi _ le_rfl w hw) hine).1
    have b2 := argOf_inv h0 h0'
    have b3 := hV.arg z hz w hw
    rw [dslope_of_ne _ (Ne.symm hzw), slope_def_field] at b3
    have b4 := N4_1.argOf_mul' (N4_1.argOf_mul' b1 b2) b3
    dsimp only
    rw [hEq y z hz, hEq _ w hw]
    convert b4 using 1
    rw [← slope_inv h0 h0' hne', div_mul_div_cancel₀ (sub_ne_zero.2 hine.symm), div_mul_div_cancel₀ (sub_ne_zero.2 hne'.symm)]
  · intro z hz
    have h0 := Fc_ne C hz
    have cF : ContinuousAt (Fc A) z := (C.cut.conf.1.differentiableAt (isOpen_H.mem_nhds hz)).continuousAt
    have c1 : Tendsto (fun w => l.turn (-(Fc A z)⁻¹) (-(Fc A w)⁻¹)) (𝓝[≠] z) (𝓝 (l.argument (-(Fc A z)⁻¹))) := by
      refine (N36_2Fin.arg_tend hv (exch_H (N48_2Fin.Fc_mem C.cut hz)).2).comp (tendsto_nhdsWithin_iff.2 ⟨((cF.inv₀ h0).neg.tendsto).mono_left nhdsWithin_le_nhds, ?_⟩)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_H.mem_nhds hz)] with w hw hwH e
      exact hw (C.cut.conf.2.injOn hwH hz (inv_injective (neg_injective e)))
    have c2 : Tendsto (fun w => -(Fc A z).arg - (Fc A w).arg) (𝓝[≠] z) (𝓝 (-(Fc A z).arg - (Fc A z).arg)) := by
      have h1 : ContinuousWithinAt Complex.arg H (Fc A z) := argc_cont (S := H) (fun z hz => le_of_lt hz) (fun z hz => N43_5Fin.ne_zero_of_H hz) _ (N48_2Fin.Fc_mem C.cut hz)
      have h2 : ContinuousAt Complex.arg (Fc A z) := h1.continuousAt (isOpen_H.mem_nhds (N48_2Fin.Fc_mem C.cut hz))
      exact (tendsto_const_nhds.sub (h2.comp cF).tendsto).mono_left nhdsWithin_le_nhds
    have c3 : Tendsto (fun w => V (z, w)) (𝓝[≠] z) (𝓝 (Ac A z)) := by
      have h1 : ContinuousOn (fun w => V (z, w)) H := hV.cont.comp (by fun_prop) fun w hw => ⟨Or.inr hz, Or.inr hw⟩
      have h2 := (h1.continuousAt (isOpen_H.mem_nhds hz)).tendsto
      rw [hV.diag z hz] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    exact (c1.add c2).add c3

end IGBlueprint.Lib.N53_3Fin.Ba
