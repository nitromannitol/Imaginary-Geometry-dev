import IGBlueprint.Lib.N8_3FinHalf
import IGBlueprint.Lib.N5_4FinLog
import IGBlueprint.Lib.N6_1Word
import InteractingSLE.Spec.Supplement.CounterflowNoReturnBack

/-!
# Node 8.3: small boundary values lie near the two images of zero

For a Loewner trace that stays outside the ball of radius `R` on `[s, t]`, the real points whose
boundary value at time `t` has modulus below `R` lie within a distance fixed at time `s` of one of
the two images of zero. With `half_disc` the same follows for all points of the closed half plane
(`near_image`).
-/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_3Fin

open QuantumZipper (H Hbar fwdHull fwdMap fwdMapInv IsForwardSol)
open QuantumZipper.RS (shiftDrive)
open InteractingSLE InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow

variable {W : ℝ → ℝ} {η : ℝ → ℂ}

/-- The boundary extension of the inverse map. -/
def ext (W : ℝ → ℝ) (t : ℝ) : ℂ → ℂ := extendFrom H (fwdMapInv W t)

theorem ext_eq (hW : Continuous W) (hW0 : W 0 = 0) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : z ∈ H) :
    ext W t z = fwdMapInv W t z :=
  extendFrom_H_eq (QuantumZipper.RS.differentiableOn_fwdMapInv hW hW0 ht).continuousOn hz

theorem ext_diff (hW : Continuous W) (hW0 : W 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    DifferentiableOn ℂ (ext W t) H :=
  (QuantumZipper.RS.differentiableOn_fwdMapInv hW hW0 ht).congr fun _ hz => ext_eq hW hW0 ht hz

theorem im_le_inv (hW : Continuous W) (hW0 : W 0 = 0) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : z ∈ H) :
    z.im ≤ (fwdMapInv W t z).im := by
  have h1 := QuantumZipper.RS.im_fwdMap_le_im hW ht (QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hW0 ht hz)
  rwa [QuantumZipper.RS.fwdMap_fwdMapInv hW hW0 ht hz] at h1

theorem im_le_ext (hη : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0) {t : ℝ}
    (ht : 0 ≤ t) {z : ℂ} (hz : z ∈ Hbar) : z.im ≤ (ext W t z).im := by
  have : (𝓝[H] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (closure_H ▸ hz)
  have h1 := (hη.hasBdryLimits hW hW0 ht).tendsto hz
  have h2 : Tendsto (fun w : ℂ => w.im) (𝓝[H] z) (𝓝 z.im) :=
    (Complex.continuous_im.tendsto z).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto h2 ((Complex.continuous_im.tendsto _).comp h1)
    (eventually_nhdsWithin_of_forall fun w hw => im_le_inv hW hW0 ht hw)

theorem norm_ext_sub_le (hη : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0) {t ε : ℝ}
    (ht : 0 ≤ t) (hε : ∀ r ∈ Icc 0 t, |W r| ≤ ε) {z : ℂ} (hz : z ∈ Hbar) :
    ‖ext W t z - z‖ ≤ 24 * ε + 8 * Real.sqrt t :=
  N5_4.norm_lim_le (N5_4.mem_closure_H hz) ((hη.hasBdryLimits hW hW0 ht).tendsto hz)
    fun _ hw => norm_fwdMapInv_sub_le hW hW0 ht hε hw

/-- **A real boundary value off the trace is an alive point, and the boundary point is its image.** -/
theorem alive_of_value (hη : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0) {t : ℝ}
    (ht : 0 ≤ t) {x y : ℝ} (hxy : ext W t x = y) (hy : (y : ℂ) ∉ η '' Icc 0 t) :
    (∃ u, IsForwardSol W (y : ℂ) t u) ∧ fwdMap W t y = x := by
  set A := η '' Icc 0 t with hA
  have hAc : IsCompact A := isCompact_Icc.image_of_continuousOn
    (hη.2.1.mono fun s hs => hs.1)
  have hlim : Tendsto (fwdMapInv W t) (𝓝[H] (x : ℂ)) (𝓝 (y : ℂ)) := by
    rw [← hxy]
    exact (hη.hasBdryLimits hW hW0 ht).tendsto (ofReal_mem_Hbar x)
  have : (𝓝[H] (x : ℂ)).NeBot := Exist.StagedLaw.neBot_nhdsWithin_H_real x
  have hy0 : y ≠ W 0 := by
    rw [hW0]
    rintro rfl
    exact hy ⟨0, ⟨le_rfl, ht⟩, by simpa using hη.1⟩
  obtain ⟨r, hr, hd⟩ := Metric.isOpen_iff.1 hAc.isClosed.isOpen_compl _ hy
  set D : Set ℂ := ball (y : ℂ) r ∩ H with hD
  have hDA : D ⊆ H \ A := fun z hz => ⟨hz.2, hd hz.1⟩
  have hDc : IsPreconnected D :=
    ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hfar : Disjoint D (fwdHull W t) := by
    rw [Set.disjoint_left]
    intro z hz hzK
    rw [hη.2.2 t ht, ← hA] at hzK
    have hzK := hzK.2
    rw [hAc.isClosed.closure_eq] at hzK
    have hb := hzK.resolve_left (hDA hz).2
    have hsub : D ⊆ connectedComponentIn (H \ A) z := hDc.subset_connectedComponentIn hz hDA
    have hev : ∀ᶠ w in 𝓝[H] (x : ℂ), fwdMapInv W t w ∈ ball (y : ℂ) r :=
      hlim.eventually (isOpen_ball.mem_nhds (mem_ball_self hr))
    obtain ⟨w, hwb, hwH⟩ := (hev.and self_mem_nhdsWithin).exists
    have hwn := QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hW0 ht hwH
    have hwD : fwdMapInv W t w ∈ D := ⟨hwb, hwn.1⟩
    apply hwn.2
    rw [hη.2.2 t ht, ← hA]
    refine ⟨hwn.1, Or.inr ?_⟩
    rw [hAc.isClosed.closure_eq]
    exact (connectedComponentIn_eq (hsub hwD) : _ = _) ▸ hb
  have hyK : (y : ℂ) ∉ closure (fwdHull W t) := by
    intro h
    obtain ⟨z, hzK, hz⟩ := Metric.mem_closure_iff.1 h r hr
    exact Set.disjoint_left.1 hfar ⟨by rwa [mem_ball, dist_comm], hzK.1⟩ hzK
  have hal := N5_4Fin.Alive.of_real hW hy0 ht hyK
  refine ⟨hal, ?_⟩
  have h1 : Tendsto (fun w => fwdMap W t (fwdMapInv W t w)) (𝓝[H] (x : ℂ)) (𝓝 (fwdMap W t y)) :=
    (hal.differentiableAt hW ht).continuousAt.tendsto.comp hlim
  have h2 : Tendsto (fun w => fwdMap W t (fwdMapInv W t w)) (𝓝[H] (x : ℂ)) (𝓝 (x : ℂ)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).congr' (eventually_nhdsWithin_of_forall fun w hw =>
      (QuantumZipper.RS.fwdMap_fwdMapInv hW hW0 ht hw).symm)
  exact tendsto_nhds_unique h1 h2

/-- The gap of the two images in the shifted flow decreases. -/
theorem image_gap (hW : Continuous W) (hW0 : W 0 = 0) {r : ℝ} (hr : 0 ≤ r) {y p : ℝ}
    (hy : 0 < y) (hp : 0 ≤ p) {u : ℝ → ℂ} (hu : IsForwardSol W (y : ℂ) r u) :
    |(fwdMap W r y).re - (rightImg W p r - W r)| ≤ |y - p| := by
  rw [← WangWu.rightImg_sub_eq_re_fwdMap hW hW0 hr hy hu]
  have hy0 := rightImg_zero hW hW0 hy.le
  have hp0 := rightImg_zero hW hW0 hp
  rcases le_total p y with h | h
  · have h1 := Restart.FCDet.rightImg_sub_anti hW h le_rfl hr
    have h2 := rightImg_mono_index hW hr h
    rw [hy0, hp0] at h1
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · have h1 := Restart.FCDet.rightImg_sub_anti hW h le_rfl hr
    have h2 := rightImg_mono_index hW hr h
    rw [hy0, hp0] at h1
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith

/-- The right gap `V₊ - W` of the image of `0`. -/
def gapR (W : ℝ → ℝ) (t : ℝ) : ℝ := rightImg W 0 t - W t

/-- The left gap `W - V₋` of the image of `0`. -/
def gapL (W : ℝ → ℝ) (t : ℝ) : ℝ := rightImg (fun s => -W s) 0 t + W t

theorem gapR_nonneg (hW : Continuous W) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ gapR W t :=
  sub_nonneg.2 (le_rightImg hW 0 ht)

theorem gapL_nonneg (hW : Continuous W) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ gapL W t := by
  have h : -W t ≤ rightImg (fun s => -W s) 0 t := le_rightImg hW.neg 0 ht
  simp only [gapL]
  linarith

theorem gapR_shift (hW : Continuous W) {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) :
    gapR W (s + r) = rightImg (shiftDrive W s) (gapR W s) r - shiftDrive W s r := by
  have h := Sec5.Prop59NodeTree.rightImg_shiftDrv hW hs hr 0
  have h' : rightImg (shiftDrive W s) (gapR W s) r = rightImg W 0 (s + r) - W s := h
  rw [h']
  simp only [gapR, shiftDrive]
  ring

theorem gapL_shift (hW : Continuous W) {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) :
    gapL W (s + r) =
      rightImg (fun v => -shiftDrive W s v) (gapL W s) r + shiftDrive W s r := by
  have h := gapR_shift (W := fun v => -W v) hW.neg hs hr
  have e1 : gapR (fun v => -W v) (s + r) = gapL W (s + r) := by simp [gapR, gapL]
  have e2 : gapR (fun v => -W v) s = gapL W s := by simp [gapR, gapL]
  have e3 : shiftDrive (fun v => -W v) s = fun v => -shiftDrive W s v := by
    funext v
    simp only [shiftDrive]
    ring
  rw [e1, e2, e3] at h
  rw [h]
  ring

/-- **Small real boundary values lie near the images of `0`.** -/
theorem real_near (hη : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0) {s t ε R P : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (hε : ∀ r ∈ Icc 0 s, |W r| ≤ ε)
    (hR : ∀ r ∈ Icc s t, R ≤ ‖η r‖) (hP : gapR W s ≤ P) (hP' : gapL W s ≤ P) {x : ℝ}
    (hx : ‖ext W t x‖ < R) :
    |x - gapR W t| ≤ R + (24 * ε + 8 * Real.sqrt s) + P ∨
      |x + gapL W t| ≤ R + (24 * ε + 8 * Real.sqrt s) + P := by
  obtain ⟨r, hr, rfl⟩ : ∃ r, 0 ≤ r ∧ t = s + r := ⟨t - s, sub_nonneg.2 hst, by ring⟩
  set V := shiftDrive W s with hV
  have hVc : Continuous V := QuantumZipper.RS.continuous_shiftDrive hW s
  have hV0 : V 0 = 0 := QuantumZipper.RS.shiftDrive_zero W s
  have hηs : IsLoewnerTrace V (loewnerTip V) := hη.isLoewnerTrace_shift hW hW0 hs
  have hcomp : ext W (s + r) x = ext W s (ext V r x) :=
    (CfNoReturn.extendFrom_add_eq hη hW hW0 hs hr (ofReal_mem_Hbar x)).1
  set z := ext V r x with hz
  have hzH : z ∈ Hbar := (CfNoReturn.extendFrom_add_eq hη hW hW0 hs hr (ofReal_mem_Hbar x)).2
  have hzt : z ∉ loewnerTip V '' Icc 0 r := by
    rintro ⟨v, hv, hvz⟩
    have h1 : ext W s z = η (s + v) := by
      rw [← hvz]
      exact (hη.extendFrom_shift_tip hW hW0 hs hv.1).2.1
    rw [hcomp, h1] at hx
    exact absurd (hR (s + v) ⟨by linarith [hv.1], by linarith [hv.2]⟩) (not_le.2 hx)
  have hreal : z.im = 0 := by
    have hT : IsLoewnerTraceLT V (r + 1) (loewnerTip V) :=
      ⟨hηs.1, hηs.2.1.mono fun v hv => hv.1, fun v hv _ => hηs.2.2 v hv⟩
    rcases N15_1.extendFrom_real_LT hT hVc hV0 hr (by linarith) x with h | h
    · exact absurd h hzt
    · exact h
  have hzy : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hreal])
  set y := z.re with hy
  obtain ⟨⟨u, hu⟩, hfw⟩ := alive_of_value (x := x) (y := y) hηs hVc hV0 hr (by rw [← hzy])
    (by rwa [← hzy])
  have hyb : |y| ≤ R + (24 * ε + 8 * Real.sqrt s) := by
    have h1 := norm_ext_sub_le hη hW hW0 hs hε hzH
    have h2 : ‖ext W s z‖ < R := by rwa [← hcomp]
    have h3 : |y| = ‖z‖ := by
      conv_rhs => rw [hzy, Complex.norm_real, Real.norm_eq_abs]
    rw [h3]
    have h4 := norm_sub_norm_le z (ext W s z)
    rw [norm_sub_rev] at h4
    linarith
  have hy0 : y ≠ 0 := by
    intro h
    apply hzt
    refine ⟨0, ⟨le_rfl, hr⟩, ?_⟩
    rw [hηs.1, hzy, h, Complex.ofReal_zero]
  rcases lt_or_gt_of_ne hy0 with hneg | hpos
  · right
    obtain ⟨u', hu'⟩ := (exists_isForwardSol_neg_iff (W := V) (x := y) (T := r)).2 ⟨u, hu⟩
    have h1 := image_gap (W := fun v => -V v) hVc.neg (by simp [hV0]) hr (neg_pos.2 hneg)
      (gapL_nonneg hW hs) hu'
    have e := fwdMap_neg_real hVc hu ⟨hr, le_rfl⟩
    rw [e, hfw] at h1
    rw [gapL_shift hW hs hr]
    simp only [Complex.neg_re, Complex.ofReal_re] at h1
    have h2 : |(-y) - gapL W s| ≤ |y| + P := by
      have := abs_sub (-y) (gapL W s)
      rw [abs_neg, abs_of_nonneg (gapL_nonneg hW hs)] at this
      linarith
    have h3 : |x + (rightImg (fun v => -V v) (gapL W s) r + V r)| =
        |(-x) - (rightImg (fun v => -V v) (gapL W s) r - -V r)| := by
      rw [← abs_neg]
      congr 1
      ring
    rw [h3]
    linarith
  · left
    have h1 := image_gap hVc hV0 hr hpos (gapR_nonneg hW hs) hu
    rw [hfw, Complex.ofReal_re] at h1
    rw [gapR_shift hW hs hr]
    have h2 : |y - gapR W s| ≤ |y| + P := by
      have := abs_sub y (gapR W s)
      rw [abs_of_nonneg (gapR_nonneg hW hs)] at this
      linarith
    linarith

/-- **Points of small image lie near the images of `0`.** -/
theorem near_image (hη : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0) {s t ε R P : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (hε : ∀ r ∈ Icc 0 s, |W r| ≤ ε) (hR0 : 0 < R)
    (hR : ∀ r ∈ Icc s t, R ≤ ‖η r‖) (hP : gapR W s ≤ P) (hP' : gapL W s ≤ P) {u : ℂ}
    (hu : u ∈ Hbar) (hx : ‖ext W t u‖ < R) :
    ‖u - gapR W t‖ ≤ 4 * R + (24 * ε + 8 * Real.sqrt s) + P ∨
      ‖u - (-gapL W t : ℝ)‖ ≤ 4 * R + (24 * ε + 8 * Real.sqrt s) + P := by
  have ht : 0 ≤ t := hs.trans hst
  have hcont : ContinuousOn (ext W t) Hbar := (hη.hasBdryLimits hW hW0 ht).continuousOn
  obtain ⟨x, hxu, hxR⟩ : ∃ x : ℝ, |x - u.re| ≤ 2 * R ∧ ‖ext W t x‖ < R := by
    by_contra hcon
    push Not at hcon
    have h := half_disc (ext_diff hW hW0 ht) hcont (fun z hz => im_le_ext hη hW hW0 ht hz)
      (M := 2 * R) (R := R) (by linarith) hR0 hu hcon
    rw [show 2 * R / 2 = R by ring, min_self] at h
    linarith
  have him : u.im ≤ R := (im_le_ext hη hW hW0 ht hu).trans
    ((le_abs_self _).trans ((Complex.abs_im_le_norm _).trans hx.le))
  have key : ∀ c D : ℝ, |x - c| ≤ D → ‖u - (c : ℂ)‖ ≤ 3 * R + D := by
    intro c D hc
    have h1 := Complex.norm_le_abs_re_add_abs_im (u - c)
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero] at h1
    have h2 : |u.re - c| ≤ |x - u.re| + |x - c| := by
      have := abs_sub_abs_le_abs_sub (u.re - c) (x - c)
      have h3 : (u.re - c) - (x - c) = -(x - u.re) := by ring
      rw [h3, abs_neg] at this
      linarith
    rw [abs_of_nonneg (show 0 ≤ u.im from hu)] at h1
    linarith
  rcases real_near hη hW hW0 hs hst hε hR hP hP' hxR with h | h
  · left
    have := key _ _ h
    linarith
  · right
    have h' : |x - -gapL W t| ≤ R + (24 * ε + 8 * Real.sqrt s) + P := by rwa [sub_neg_eq_add]
    have := key _ _ h'
    linarith

end IGBlueprint.Lib.N8_3Fin
