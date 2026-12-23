import IGBlueprint.Lib.N72_7FinKsiCut
import IGBlueprint.Lib.N38_3FinDet
import IGBlueprint.Lib.N15_3Restart
import IGBlueprint.Lib.N15_1RetD
import IGBlueprint.Lib.ExtMillerWuSw
import InteractingSLE.Spec.Sec7.SideHeightGeom

/-!
# Node 72.7, `MeetP`: the inverse map at two times (not random)

`F` is the continuous extension of the inverse of the centred Loewner map at a fixed time. `gap_real`: if the last swallowed point is `Q` and the gap `T` is zero, the path is at `Q`.
`past`: when the restarted path is at `-b`, with `b` below the driver, the path is at a point of its past.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open InteractingSLE InteractingSLE.MartChar.RealFlow
open QuantumZipper (Hbar fwdMapInv IsForwardSol)
open QuantumZipper.RS (shiftDrive)
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Kme

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.ExtMillerWu
open IGBlueprint.Lib.N38_3Fin (dead_visit visit_dead alive_before gen_cont)

variable {W T V : ℝ → ℝ}

/-- **The gap to the last swallowed point.** At a time with `T = 0` the points just beyond the last swallowed point are near the driver. -/
theorem gap_small (hP : Pth W T V) {Q r : ℝ} (hQ : 0 < Q) (hr : 0 ≤ r) (hd : ¬ Alive W Q r) (hal : ∀ y, Q < y → Alive W y r) (hT : T r = 0) {c : ℝ} (hc : 0 < c) :
    ∃ y ∈ Ioo Q (Q + c), cflow W y r < c := by
  by_contra! hno
  have key : ∀ y ∈ Ioo Q (Q + c), ∀ s ∈ Icc 0 r, c ≤ regFlow W c y s := fun y hy s hs => by
    obtain ⟨δ, hδ, hreg⟩ := exists_reg hP.wc (hal y hy.1) hr
    have hy0 : 0 < y := hQ.trans hy.1
    have h1 : ∀ u ∈ Icc 0 r, c ≤ regFlow W δ y u := fun u hu => by
      have a1 := hreg.c_eq hP hδ hu
      have a2 := hreg.c_eq hP hδ (s := r) ⟨hr, le_rfl⟩
      have a3 := hP.cc_anti hδ hy0 hu.1 hu.2
      unfold cc at a3
      have a4 := hno y hy
      rw [← hreg.fl_cflow hP.wc hδ (s := r) ⟨hr, le_rfl⟩] at a4
      rw [← hreg.fl_eq hu]
      linarith [hP.Tnn u]
    rw [(isPosSol_regFlow hP.wc hδ hreg).eqOn_regFlow hP.wc hc hr h1 hs]
    exact h1 s hs
  refine hd (Reg.alive hP.wc hc fun s hs => ?_)
  have h2 : Tendsto (fun y => regFlow W c y s) (𝓝[>] Q) (𝓝 (regFlow W c Q s)) :=
    ((continuous_regFlow_start hP.wc hc hs.1).tendsto Q).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto h2 ?_
  filter_upwards [Ioo_mem_nhdsGT (show Q < Q + c by linarith)] with y hy using key y hy s hs

theorem Pth.zero (hP : Pth W T V) : W 0 = 0 := by
  rw [hP.w_eq 0 le_rfl, hP.V_eq 0 le_rfl, intervalIntegral.integral_same, hP.T0, sub_zero]

/-- The driver is positive at a zero of the gap. -/
theorem Pth.pos (hP : Pth W T V) {r : ℝ} (hr : 0 < r) (hT : T r = 0) : 0 < W r := by
  rw [hP.w_eq r hr.le, hT, sub_zero, hP.V_eq r hr.le]
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := 0) (b := r)).exists_bound_of_continuousOn hP.Tc.continuousOn
  have hM0 : 0 < |M| + 1 := by positivity
  have h1 : ∫ _ in (0 : ℝ)..r, 2 / (|M| + 1) ≤ ∫ u in (0 : ℝ)..r, 2 / T u := by
    refine intervalIntegral.integral_mono_ae_restrict hr.le intervalIntegrable_const (hP.int r hr.le) ?_
    filter_upwards [ae_restrict_of_ae hP.ae_pos, ae_restrict_mem measurableSet_Icc] with u hu hm
    refine div_le_div_of_nonneg_left zero_le_two (hu hm.1) ?_
    have := hM u hm
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self (T u), le_abs_self M]
  refine lt_of_lt_of_le ?_ h1
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  positivity

variable {w : ℝ≥0 → ℝ} {η : ℝ≥0 → ℂ}

/-- The driver on the real line. -/
abbrev dr (w : ℝ≥0 → ℝ) : ℝ → ℝ := fun s => w s.toNNReal

/-- **If the last swallowed point is `Q` and the gap is zero, the path is at `Q`.** -/
theorem gap_real (hW : Continuous w) (h : IsGeneratingTrace w ⊤ η) (hP : Pth (dr w) T V) {Q : ℝ} (hQ : 0 < Q) {r : ℝ≥0}
    (hd : ¬ Alive (dr w) Q r) (hal : ∀ y, Q < y → Alive (dr w) y r) (hT : T r = 0) : η r = Q := by
  have hWr : Continuous (dr w) := hW.comp continuous_real_toNNReal
  have hW0 : dr w 0 = 0 := Pth.zero hP
  have hη : IsLoewnerTrace (dr w) fun s => η s.toNNReal := isLoewnerTrace_of_isGeneratingTrace h
  have hB := hη.hasBdryLimits hWr hW0 r.coe_nonneg
  have hF := hB.continuousOn
  have h0 : extendFrom QuantumZipper.H (fwdMapInv (dr w) r) 0 = η r := by
    have := hη.loewnerTip_eq hWr hW0 r.coe_nonneg
    exact this.trans (by rw [Real.toNNReal_coe])
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨δ, hδ, h1⟩ := Metric.continuousWithinAt_iff.1 (hF 0 zero_mem_Hbar) (ε / 2) (half_pos hε)
  obtain ⟨y, hy, hyc⟩ := gap_small hP hQ r.2 hd hal hT (lt_min hδ (half_pos hε))
  have hpos : 0 < cflow (dr w) y r := ((hal y hy.1).isPosSol hWr).2 r ⟨r.2, le_rfl⟩ |>.1
  have h2 := Sec7.SideHeight.extendFrom_eq_of_isForwardSol' hB hWr hW0 r.2 (show (y : ℂ) ∈ Hbar by simp [Hbar]) (WangWu.isForwardSol_of_alive hWr (hal y hy.1))
  have h3 := h1 (x := ((cflow (dr w) y r : ℝ) : ℂ)) (by simp [Hbar]) (by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    exact hyc.trans_le (min_le_left _ _))
  rw [h0] at h3
  have h4 : dist (y : ℂ) (η r) < ε / 2 := by rwa [← h2]
  have h5 : dist (y : ℂ) (Q : ℂ) < ε / 2 := by
    rw [Complex.dist_of_im_eq (by simp), Complex.ofReal_re, Complex.ofReal_re, Real.dist_eq, abs_of_pos (sub_pos.2 hy.1)]
    linarith [hy.2, min_le_right δ (ε / 2)]
  linarith [dist_triangle_left (η r) (Q : ℂ) (y : ℂ)]

/-- **The restarted path at a point between the driver and the image of `0⁻`** is at a point of the past. -/
theorem past (hW : Continuous w) (hW0' : w 0 = 0) (h : IsGeneratingTrace w ⊤ η) {t u : ℝ≥0} {b : ℝ} (hb : 0 < b) (hbw : b < w t)
    (hu : loewnerTip (shiftDrive (dr w) t) u = ((-b : ℝ) : ℂ)) : ∃ s ≤ t, η s = η (t + u) := by
  have hWr : Continuous (dr w) := hW.comp continuous_real_toNNReal
  have hW0 : dr w 0 = 0 := by show w (0 : ℝ).toNNReal = 0; rw [Real.toNNReal_zero, hW0']
  have hη : IsLoewnerTrace (dr w) fun s => η s.toNNReal := isLoewnerTrace_of_isGeneratingTrace h
  obtain ⟨-, h1, -⟩ := hη.extendFrom_shift_tip hWr hW0 t.coe_nonneg u.coe_nonneg
  rw [hu, ← NNReal.coe_add, Real.toNNReal_coe] at h1
  by_contra! hno
  have hLT : IsLoewnerTraceLT (dr w) ((t + 1 : ℝ≥0) : ℝ) (fun s : ℝ => η s.toNNReal) := GB7a.isLoewnerTraceLT_of_agree h le_top fun _ _ _ => rfl
  have ht1 : (t : ℝ) < ((t + 1 : ℝ≥0) : ℝ) := NNReal.coe_lt_coe.2 (lt_add_of_pos_right t one_pos)
  rcases N15_1.extendFrom_real_LT hLT hWr hW0 t.coe_nonneg ht1 (-b) with ⟨s, hs, e⟩ | h2
  · exact hno s.toNNReal (Real.toNNReal_le_iff_le_coe.2 hs.2) (e.trans h1)
  replace h2 : (η (t + u)).im = 0 := (congrArg Complex.im h1).symm.trans h2
  set x : ℝ := (η (t + u)).re with hx
  have hxe : η (t + u) = (x : ℂ) := Complex.ext (by simp [hx]) (by simp [h2])
  have hhit : (fun s : ℝ => η s.toNNReal) ((t : ℝ) + u) = x := by
    show η ((t : ℝ) + u).toNNReal = x; rw [← NNReal.coe_add, Real.toNNReal_coe, hxe]
  rcases lt_trichotomy x 0 with hx0 | hx0 | hx0
  · -- a point of the left line which is not swallowed: its image is too far to the left
    have h' := LP.isGeneratingTrace_reflect h
    have e : ∀ (s : ℝ≥0) (y : ℝ), LP.reflectC (η s) = ((-y : ℝ) : ℂ) ↔ η s = y := fun s y => by
      rw [← LP.reflectC_ofReal]; exact LP.reflectC_injective.eq_iff
    have hWn : Continuous (-w) := hW.neg
    have hW0n : (-w) 0 = 0 := by simp [hW0']
    have hal : Alive (fun s : ℝ => (-w) s.toNNReal) (-x) t := by
      by_contra hd
      obtain ⟨s, hs, a, ha, he⟩ := dead_visit hWn hW0n h' (neg_pos.2 hx0) hd
      rcases ha.eq_or_lt with rfl | ha
      · exact hno s hs (((e s x).1 he).trans hxe.symm)
      · exact Theorem14.GW4Leaf.trace_ne_of_real_swallowed hWn hW0n h' he (Or.inr ⟨neg_pos.2 hx0, ha⟩)
          (fun q hq he' => hno q (hq.trans hs) (((e q x).1 he').trans hxe.symm)) (t + u) ((e _ x).2 hxe)
    obtain ⟨X, hXc, hX⟩ := hal
    have hXe : ∀ s ∈ Icc (0 : ℝ) t, X s = -x + w s.toNNReal + ∫ q in (0 : ℝ)..s, 2 / X q := fun s hs => by
      refine (hX s hs).2.trans ?_
      show -x - -(w s.toNNReal) + _ = _
      rw [sub_neg_eq_add]
    have hv : IsForwardSol (dr w) (x : ℂ) t fun s => ((-X s : ℝ) : ℂ) := by
      refine ⟨Complex.continuous_ofReal.comp_continuousOn hXc.neg, fun s hs => ⟨Complex.ofReal_ne_zero.2 (neg_ne_zero.2 (hX s hs).1.ne'), ?_⟩⟩
      have hI : ∫ q in (0 : ℝ)..s, 2 / ((-X q : ℝ) : ℂ) = ((-∫ q in (0 : ℝ)..s, 2 / X q : ℝ) : ℂ) := by
        rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_ofReal]
        refine intervalIntegral.integral_congr fun q _ => ?_
        push_cast; rw [div_neg]
      have hXs := hXe s hs
      show ((-X s : ℝ) : ℂ) = (x : ℂ) - ((w s.toNNReal : ℝ) : ℂ) + _
      rw [hI, hXs]
      push_cast; ring
    have h3 := N15_3.tip_eq_of_hit hη hWr hW0 t.coe_nonneg u.coe_nonneg hv hhit
    rw [hu] at h3
    have h4 : -b = -X t := by exact_mod_cast h3
    have h5 := hXe t ⟨t.2, le_rfl⟩
    have h6 : 0 ≤ ∫ q in (0 : ℝ)..t, 2 / X q := intervalIntegral.integral_nonneg t.2 fun q hq => div_nonneg zero_le_two (hX q hq).1.le
    rw [Real.toNNReal_coe] at h5
    linarith
  · exact hno 0 bot_le (by rw [hxe, hx0, h.1, Complex.ofReal_zero])
  · -- a point of the right line which is not swallowed: its image is on the right
    have hal : Alive (dr w) x t := by
      by_contra hd
      obtain ⟨s, hs, a, ha, he⟩ := dead_visit hW hW0' h hx0 hd
      rcases ha.eq_or_lt with rfl | ha
      · exact hno s hs (he.trans hxe.symm)
      · exact Theorem14.GW4Leaf.trace_ne_of_real_swallowed hW hW0' h he (Or.inr ⟨hx0, ha⟩)
          (fun q hq he' => hno q (hq.trans hs) (he'.trans hxe.symm)) (t + u) hxe
    have h3 := N15_3.tip_eq_of_hit hη hWr hW0 t.coe_nonneg u.coe_nonneg (WangWu.isForwardSol_of_alive hWr hal) hhit
    rw [hu] at h3
    have h4 : -b = cflow (dr w) x t := by exact_mod_cast h3
    linarith [((hal.isPosSol hWr).2 t ⟨t.2, le_rfl⟩).1]

end IGBlueprint.Lib.N72_7Fin.Kme
