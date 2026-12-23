import IGBlueprint.DiskWindow
import IGBlueprint.Lib.N24_1FinMean
import IGBlueprint.Lib.N29_1OpeningGap
import IGBlueprint.Lib.N5_4FinTrace

/-!
# Node 24.1: the opening in the chordal chart, up to the exit of the half disk

`hull_sub`: along a window whose tips stay in the closed ball of radius `R` of the opening, the
chordal hull stays in this ball. `pole_bound`: hence the pole keeps a deterministic distance from
the driver, and the window is deterministically short.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set Topology Metric
open QuantumZipper (fwdMap fwdHull)
open scoped NNReal ENNReal ComplexConjugate Interval

namespace IGBlueprint.Lib.N24_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW

/-- The lifted angle of the pole. -/
def th0 (o : Opening) : ℝ := o.a.w + o.pivot

theorem pivot_spec (o : Opening) (hz : 0 < o.z.im) :
    o.pivot ∈ Ioo 0 (2 * Real.pi) ∧ cis (th0 o) = o.poleImage :=
  N29_1.opening_pivot_spec o.a.w 0 0 o.z o.R o.x hz

theorem z_ne {o : Opening} (hz : 0 < o.z.im) : o.z ≠ 0 := fun h => by simp [h] at hz

theorem z_eq (o : Opening) : o.z = o.z.re + o.z.im * Complex.I := (Complex.re_add_im o.z).symm

theorem star_z_eq (o : Opening) : star o.z = o.z.re - o.z.im * Complex.I := by
  apply Complex.ext <;> simp

theorem norm_pole {o : Opening} (hz : 0 < o.z.im) : ‖o.poleImage‖ = 1 := by
  rw [← (pivot_spec o hz).2, norm_cis]

theorem pole_ne_zero {o : Opening} (hz : 0 < o.z.im) : o.poleImage ≠ 0 := fun h => by
  have := norm_pole hz
  rw [h, norm_zero] at this
  exact zero_ne_one this

theorem f_eq (o : Opening) (hz : 0 < o.z.im) (w : ℂ) :
    o.f w = mobInv o.z.im o.z.re o.poleImage w := by
  have hA : (o.z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hz.ne'
  have e1 : (w - o.z.re) / o.z.im - Complex.I = (w - o.z) / o.z.im := by
    rw [show w - o.z = w - o.z.re - o.z.im * Complex.I by
      linear_combination -(z_eq o)]
    field_simp
  have e2 : (w - o.z.re) / o.z.im + Complex.I = (w - star o.z) / o.z.im := by
    rw [star_z_eq]; field_simp; ring
  unfold mobInv Opening.f
  rw [e1, e2, div_div_div_cancel_right₀ hA, mul_div_assoc]

theorem inv_eq (o : Opening) {v : ℂ} (hv : v ≠ o.poleImage) :
    o.inv v = mob o.z.im o.z.re o.poleImage v := by
  have h1 : v - o.poleImage ≠ 0 := sub_ne_zero.2 hv
  have h2 : o.poleImage - v ≠ 0 := sub_ne_zero.2 hv.symm
  unfold Opening.inv mob
  rw [star_z_eq, show o.poleImage * o.z = o.poleImage * (o.z.re + o.z.im * Complex.I) by
    rw [← z_eq o] ]
  field_simp
  ring

theorem q_ne {o : Opening} (hz : 0 < o.z.im) {w : ℂ} (hw : 0 ≤ w.im) :
    (w - o.z.re) / o.z.im + Complex.I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  rw [Complex.add_im, im_q, Complex.I_im, Complex.zero_im] at this
  have : 0 ≤ w.im / o.z.im := div_nonneg hw hz.le
  linarith

/-- The chart sends the closed half-plane off the pole. -/
theorem f_ne_pole {o : Opening} (hz : 0 < o.z.im) {w : ℂ} (hw : 0 ≤ w.im) :
    o.f w ≠ o.poleImage := by
  have hP := pole_ne_zero hz
  have hq := q_ne hz hw
  rw [f_eq o hz, mobInv]
  intro h
  have h1 : ((w - o.z.re) / o.z.im - Complex.I) / ((w - o.z.re) / o.z.im + Complex.I) = 1 := by
    have := mul_left_cancel₀ hP (h.trans (mul_one _).symm)
    exact this
  rw [div_eq_one_iff_eq hq] at h1
  have : (2 : ℂ) * Complex.I = 0 := by linear_combination -h1
  simp at this

theorem inv_f {o : Opening} (hz : 0 < o.z.im) {w : ℂ} (hw : 0 ≤ w.im) : o.inv (o.f w) = w := by
  rw [inv_eq o (f_ne_pole hz hw), f_eq o hz]
  exact mob_mobInv hz.ne' (pole_ne_zero hz) (q_ne hz hw)

theorem f_inv {o : Opening} (hz : 0 < o.z.im) {v : ℂ} (hv : v ≠ o.poleImage) :
    o.f (o.inv v) = v := by
  rw [inv_eq o hv, f_eq o hz]
  exact mobInv_mob hz.ne' (pole_ne_zero hz) (sub_ne_zero.2 hv.symm)

theorem f_mem_D {o : Opening} (hz : 0 < o.z.im) {w : ℂ} (hw : 0 < w.im) : o.f w ∈ D := by
  rw [f_eq o hz, D, mem_ball_zero_iff]
  exact norm_mobInv_lt hz (norm_pole hz) hw

theorem f_center {o : Opening} : o.f o.z = 0 := by simp [Opening.f]

theorem continuousOn_f {o : Opening} (hz : 0 < o.z.im) :
    ContinuousOn o.f {w : ℂ | 0 ≤ w.im} := by
  intro w hw
  have hd : w - star o.z ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.zero_im] at this
    have : 0 ≤ w.im := hw
    linarith
  unfold Opening.f
  exact ((continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).div
    (continuousAt_id.sub continuousAt_const) hd).continuousWithinAt

/-- The part of the half-plane outside a disk centered at the origin is connected. -/
theorem isPreconnected_outer {R : ℝ} (hR : 0 ≤ R) :
    IsPreconnected {w : ℂ | 0 < w.im ∧ R < ‖w‖} := by
  have h : {w : ℂ | 0 < w.im ∧ R < ‖w‖} =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' (Ioi R ×ˢ Ioo 0 Real.pi) := by
    ext w
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(‖w‖, w.arg), ⟨h2, ?_⟩, Complex.norm_mul_exp_arg_mul_I w⟩
      refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h1.le) fun he => ?_,
        lt_of_le_of_ne (Complex.arg_le_pi w) fun he => ?_⟩
      · have := (Complex.arg_eq_zero_iff.1 he.symm).2; linarith
      · have := (Complex.arg_eq_pi_iff.1 he).2; linarith
    · rintro ⟨⟨r, φ⟩, ⟨hr, hφ⟩, rfl⟩
      have hr0 : 0 < r := lt_of_le_of_lt hR hr
      refine ⟨?_, ?_⟩
      · show 0 < ((r : ℂ) * Complex.exp (φ * Complex.I)).im
        rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
        exact mul_pos hr0 (Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2)
      · show R < ‖(r : ℂ) * Complex.exp (φ * Complex.I)‖
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hr0]
        exact hr
  rw [h]
  refine ((convex_Ioi R).prod (convex_Ioo 0 Real.pi)).isPreconnected.image _ ?_
  fun_prop

section Window

variable {o : Opening} {W : Angle} {T : ℝ≥0} {θ A C u : ℝ → ℝ}

/-- **The hull stays in the ball.** -/
theorem hull_sub (hz : 8 * o.R < o.z.im) (hR : 0 < o.R) (hw : IsWindow W T θ A C u)
    (hA0 : A 0 = o.z.im) (hC0 : C 0 = o.z.re) (hθ0 : cis (θ 0) = o.poleImage)
    (hgen : diskGenerated W T)
    (htip : ∀ s ≤ T, radialTip W s ≠ o.poleImage ∧ ‖o.inv (radialTip W s)‖ ≤ o.R) :
    fwdHull (chordDriver A C θ W u T) (u T) ⊆ closedBall 0 o.R := by
  have hz0 : 0 < o.z.im := by linarith
  intro ζ hζ
  by_contra hout
  rw [mem_closedBall, dist_zero_right, not_le] at hout
  have hζH : 0 < ζ.im := hζ.1
  set S := {w : ℂ | 0 < w.im ∧ o.R < ‖w‖} with hS
  have hpre : IsPreconnected (o.f '' S) :=
    (isPreconnected_outer hR.le).image _ ((continuousOn_f hz0).mono fun w hw => hw.1.le)
  have hsub : o.f '' S ⊆ D \ radialTip W '' Icc 0 T := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨f_mem_D hz0 hw.1, ?_⟩
    rintro ⟨s, hs, hse⟩
    have := (htip s hs.2).2
    rw [hse, inv_f hz0 hw.1.le] at this
    exact absurd this (not_le.2 hw.2)
  have h0 : (0 : ℂ) ∈ o.f '' S := by
    refine ⟨o.z, ⟨hz0, ?_⟩, f_center⟩
    have := Complex.abs_im_le_norm o.z
    rw [abs_of_pos hz0] at this
    linarith
  have hmem : o.f ζ ∈ radialDomain W T := by
    rw [hgen.2.2.2.2.2]
    exact hpre.subset_connectedComponentIn h0 hsub ⟨ζ, ⟨hζH, hout⟩, rfl⟩
  have := (chart_mem hw le_rfl hmem).2
  rw [hA0, hC0, hθ0, ← inv_eq o (f_ne_pole hz0 hζH.le), inv_f hz0 hζH.le] at this
  exact this hζ

/-- The initial scale and position of the chart put the driver at the origin. -/
theorem re_eq (o : Opening) (hz : 0 < o.z.im) :
    o.z.re = -(o.z.im * Real.cot (o.pivot / 2)) := by
  obtain ⟨hp, hP⟩ := pivot_spec o hz
  have hs : Real.sin ((th0 o - o.a.w) / 2) ≠ 0 := by
    rw [th0, add_sub_cancel_left]
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [hp.1]) (by linarith [hp.2])).ne'
  have hne : cis o.a.w ≠ o.poleImage := by
    rw [← hP]; exact fun h => cis_sub_ne hs (by rw [h, sub_self])
  have h0 : o.inv (cis o.a.w) = 0 := by
    have : cis o.a.w * star o.z - o.poleImage * o.z = 0 := by
      unfold Opening.poleImage
      rw [div_mul_cancel₀ _ (z_ne hz), sub_self]
    rw [Opening.inv, this, zero_div]
  rw [inv_eq o hne, mob_eq, ← hP, cay_cis hs, th0, add_sub_cancel_left] at h0
  have := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, Complex.zero_re] at this
  linarith

/-- The deterministic bound for the cotangent of the half angle of the pole. -/
def cotBd (o : Opening) : ℝ := (|o.z.re| + 6 * o.R) / (7 * o.R)

/-- The deterministic bound for the radial exit time. -/
def exitBd (o : Opening) : ℝ := 2 * Real.log (o.z.im / (7 * o.R))

/-- **The pole keeps away from the driver, and the scale is bounded below.** -/
theorem pole_bound (hz : 8 * o.R < o.z.im) (hR : 0 < o.R) (hw : IsWindow W T θ A C u)
    (hA0 : A 0 = o.z.im) (hC0 : C 0 = o.z.re) (hθ0 : cis (θ 0) = o.poleImage)
    (hc0 : chordDriver A C θ W u T 0 = 0)
    (hK : fwdHull (chordDriver A C θ W u T) (u T) ⊆ closedBall 0 o.R) :
    |zc θ W T| ≤ cotBd o ∧ 7 * o.R ≤ A T := by
  have hz0 : 0 < o.z.im := by linarith
  set U := chordDriver A C θ W u T with hU
  have hUc : Continuous U := hw.continuous_chordDriver
  have hut : 0 ≤ u T := (hw.u_mem (right_mem_Icc.2 hw.nonneg)).1
  have hW5 : |U (u T)| ≤ 5 * o.R := by
    have hrd : ((⟨⟨fun t : ℝ≥0 => U t, fun _ _ _ => 0, ⊤⟩, fun _ => 0⟩ : Stage).realDriver) =
        fun s : ℝ => U s.toNNReal := rfl
    have hhull : fwdHull (fun s : ℝ => U s.toNNReal) (u T) = fwdHull U (u T) :=
      InteractingSLE.Theorem14.SB.Cf.fwdHull_congr hut (lt_add_one _) fun r hr => by
        rw [Real.coe_toNNReal r hr.1]
    have := N5_4Fin.abs_W_le_of_hull (a := ⟨⟨fun t : ℝ≥0 => U t, fun _ _ _ => 0, ⊤⟩, fun _ => 0⟩)
      (s := (u T).toNNReal) (R := o.R) (hUc.comp NNReal.continuous_coe) (by simpa using hc0) hR
      (by rw [hrd, Real.coe_toNNReal _ hut, hhull]; exact hK)
    simpa [Real.coe_toNNReal _ hut] using this
  have hz0' : mob (A 0) (C 0) (cis (θ 0)) 0 = o.z := by
    rw [RadialChordal.mob_zero _ _ (cis_ne_zero _), hA0, hC0]
    exact (z_eq o).symm
  have hpole := fwdMap_pole hw (t := T) le_rfl (s := (T : ℝ)) ⟨T.coe_nonneg, le_rfl⟩
  rw [hz0', ← hU] at hpole
  have hest := (InteractingSLE.isMapOut_fwdMap hUc hc0 hut).norm_sub_le_of_four_mul_le
    (InteractingSLE.isHPHull_fwdHull hUc hut) (x := 0) hR (by simpa using hK) (w := o.z) hz0 (by
      rw [Complex.ofReal_zero, sub_zero]
      have := Complex.abs_im_le_norm o.z
      rw [abs_of_pos hz0] at this
      linarith)
  rw [hpole] at hest
  have him := (Complex.abs_im_le_norm _).trans hest
  have hre := (Complex.abs_re_le_norm _).trans hest
  have e1 : ((A T : ℂ) * (Complex.I - (zc θ W T : ℂ)) + (U (u T) : ℂ) - o.z).im = A T - o.z.im := by
    simp
  have e2 : ((A T : ℂ) * (Complex.I - (zc θ W T : ℂ)) + (U (u T) : ℂ) - o.z).re =
      -(A T * zc θ W T) + U (u T) - o.z.re := by simp
  rw [e1] at him
  rw [e2] at hre
  have hA7 : 7 * o.R ≤ A T := by have := (abs_le.1 him).1; linarith
  refine ⟨?_, hA7⟩
  have h7 : 0 < 7 * o.R := by linarith
  have hprod : A T * |zc θ W T| ≤ |o.z.re| + 6 * o.R := by
    have h1 : |A T * zc θ W T| = A T * |zc θ W T| := by
      rw [abs_mul, abs_of_pos (h7.trans_le hA7)]
    rw [← h1]
    have h2 := abs_le.1 hre
    have h3 := abs_le.1 hW5
    have h4 := le_abs_self o.z.re
    have h5 := neg_abs_le o.z.re
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [cotBd, le_div_iff₀ h7]
  calc |zc θ W T| * (7 * o.R) ≤ |zc θ W T| * A T := mul_le_mul_of_nonneg_left hA7 (abs_nonneg _)
    _ ≤ _ := by rw [mul_comm]; exact hprod

/-- **The window is deterministically short.** -/
theorem time_bound (hR : 0 < o.R) (hw : IsWindow W T θ A C u) (hA0 : A 0 = o.z.im)
    (hz : 0 < o.z.im) (hA : 7 * o.R ≤ A T) : (T : ℝ) ≤ exitBd o := by
  have hT := hw.nonneg
  have h7 : 0 < 7 * o.R := by linarith
  -- the logarithm of the scale decreases at least at speed `1/2`
  have hanti : AntitoneOn (fun s => Real.log (A s) + s / 2) (Icc 0 (T : ℝ)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 (T : ℝ))
      (f' := fun s => -(A s) * (zc θ W s ^ 2 + 1) / 2 / A s + 1 / 2) ?_ ?_ ?_
    · intro s hs
      exact (((hw.A_deriv s hs).continuousWithinAt).log (hw.A_pos s hs).ne').add
        (continuousWithinAt_id.div_const 2)
    · intro s hs
      rw [interior_Icc] at hs ⊢
      have hs' : s ∈ Icc 0 (T : ℝ) := Ioo_subset_Icc_self hs
      exact (((hw.A_deriv s hs').mono Ioo_subset_Icc_self).log (hw.A_pos s hs').ne').add
        ((hasDerivWithinAt_id s _).div_const 2)
    · intro s hs
      rw [interior_Icc] at hs
      have hp := hw.A_pos s (Ioo_subset_Icc_self hs)
      have : -(A s) * (zc θ W s ^ 2 + 1) / 2 / A s = -((zc θ W s ^ 2 + 1) / 2) := by
        field_simp
      show -(A s) * (zc θ W s ^ 2 + 1) / 2 / A s + 1 / 2 ≤ 0
      rw [this]
      nlinarith [sq_nonneg (zc θ W s)]
  have h := hanti (left_mem_Icc.2 hT) (right_mem_Icc.2 hT) hT
  simp only [zero_div, add_zero, hA0] at h
  have h1 := Real.log_le_log h7 hA
  rw [exitBd, Real.log_div hz.ne' h7.ne']
  linarith

end Window

end IGBlueprint.Lib.N24_1Fin
