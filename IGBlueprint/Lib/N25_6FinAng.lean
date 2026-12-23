import IGBlueprint.Lib.N24_1FinCalB
import IGBlueprint.Lib.N24_1FinPlane

/-!
# Node 25.6: the calibrated mean of the opening on the whole half-plane

`mean_full`: the calibration identity of node 24.1 is stated there on a small half disk. With the
principal logarithm of `1 - w / conj z` it holds at every point of the half-plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set Topology Metric InteractingSLE
open scoped NNReal ENNReal ComplexConjugate Interval

namespace IGBlueprint.Lib.N25_6Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW IGBlueprint.Lib.N24_1Fin

variable (o : Opening)

/-- The argument of `1 - w / conj z` for `w` in the closed upper half-plane. -/
theorem arg_one_sub {z w : ℂ} (hz : 0 < z.im) (hw : 0 ≤ w.im) :
    (1 - w / conj z).arg = (conj z - w).arg + z.arg ∧ (conj z - w).arg ∈ Ioo (-Real.pi) 0 ∧
      z.arg ∈ Ioo 0 Real.pi := by
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; exact lt_irrefl _ hz
  have hzc : conj z ≠ 0 := by simpa using hz0
  have hi : (conj z - w).im < 0 := by
    rw [Complex.sub_im, Complex.conj_im]; linarith
  have h1 : (conj z - w).arg ∈ Ioo (-Real.pi) 0 :=
    ⟨Complex.neg_pi_lt_arg _, Complex.arg_neg_iff.2 hi⟩
  have h2 : z.arg ∈ Ioo 0 Real.pi := by
    have h3 : 0 ≤ z.arg := Complex.arg_nonneg_iff.2 hz.le
    refine ⟨lt_of_le_of_ne h3 fun h => ?_, Complex.arg_lt_pi_iff.2 (Or.inr hz.ne')⟩
    have h4 := (Complex.arg_eq_zero_iff.1 h.symm).2
    linarith
  refine ⟨?_, h1, h2⟩
  have hne : conj z - w ≠ 0 := fun h => by rw [h] at hi; exact lt_irrefl _ hi
  have e : 1 - w / conj z = ((Complex.normSq z)⁻¹ : ℝ) * ((conj z - w) * z) := by
    have h5 : (Complex.normSq z : ℂ) = z * conj z := by rw [Complex.mul_conj]
    rw [Complex.ofReal_inv, h5]
    field_simp
  rw [e, Complex.arg_real_mul _ (inv_pos.2 (Complex.normSq_pos.2 hz0)),
    Complex.arg_mul hne hz0 ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩]

theorem slit_one_sub_conj {z w : ℂ} (hz : 0 < z.im) (hw : 0 ≤ w.im) :
    1 - w / conj z ∈ Complex.slitPlane := by
  obtain ⟨h1, h2, h3⟩ := arg_one_sub hz hw
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; exact lt_irrefl _ hz
  have hzc : conj z ≠ 0 := by simpa using hz0
  rw [Complex.mem_slitPlane_iff_arg]
  refine ⟨by rw [h1]; linarith [h2.2, h3.2], fun h => ?_⟩
  have h4 : w = conj z := by
    have := sub_eq_zero.1 h
    field_simp at this
    exact this.symm
  rw [h4, Complex.conj_im] at hw
  linarith

/-- The angle of the pole seen from the chart, at every point of the half-plane. -/
theorem ang_f_full (hz1 : 0 < o.z.im) {w : ℂ} (hwi : 0 < w.im) :
    ang (th0 o) (o.f w) = (1 - o.z / conj o.z).arg - (poleLog (conj o.z) w).im := by
  have hz0 := z_ne hz1
  have hzc : conj o.z ≠ 0 := by simpa using hz0
  have hP := pole_ne_zero hz1
  have h2 : w - conj o.z ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at this
    linarith
  set X : ℂ := 1 - o.f w * cis (-(th0 o)) with hX
  set Y : ℂ := 1 - w / conj o.z with hY
  have hYs := slit_one_sub_conj hz1 hwi.le
  have hci : cis (-(th0 o)) = o.poleImage⁻¹ := by
    rw [← (pivot_spec o hz1).2]
    unfold cis
    rw [← Complex.exp_neg]
    congr 1
    push_cast
    ring
  have hfP : o.f w * o.poleImage⁻¹ = (w - o.z) / (w - conj o.z) := by
    unfold Opening.f
    rw [Complex.star_def]
    field_simp
  have hprod : X * Y = 1 - o.z / conj o.z := by
    rw [hX, hci, hfP, hY]
    field_simp
    ring
  have hx1 : |X.arg| < Real.pi / 2 := by
    have := abs_ang_lt (φ := th0 o) (mem_ball_zero_iff.1 (f_mem_D hz1 hwi))
    exact this
  have hY0 : Y ≠ 0 := Complex.slitPlane_ne_zero hYs
  have hX0 : X ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hprod
    have h5 : o.z = conj o.z := by
      have := sub_eq_zero.1 hprod.symm
      field_simp at this
      exact this.symm
    have := congrArg Complex.im h5
    simp only [Complex.conj_im] at this
    linarith
  -- the two arguments add up without a turn
  obtain ⟨a1, a2, a3⟩ := arg_one_sub hz1 hwi.le
  obtain ⟨b1, -, -⟩ := arg_one_sub hz1 hz1.le
  have b2 : (conj o.z - o.z).arg = -(Real.pi / 2) := by
    have e : conj o.z - o.z = ((2 * o.z.im : ℝ) : ℂ) * (-Complex.I) := by
      apply Complex.ext <;> simp <;> ring
    rw [e, Complex.arg_real_mul _ (by linarith), Complex.arg_neg_I]
  have hang : ((X * Y).arg : Real.Angle) = (X.arg : Real.Angle) + (Y.arg : Real.Angle) :=
    Complex.arg_mul_coe_angle hX0 hY0
  rw [← Real.Angle.coe_add, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at hang
  obtain ⟨n, hn⟩ := hang
  rw [hprod, b1, b2, a1] at hn
  obtain ⟨c1, c2⟩ := abs_lt.1 hx1
  have hn0 : n = 0 := by
    have hp := Real.pi_pos
    have h1 : (n : ℝ) < 1 := by
      by_contra hc
      rw [not_lt] at hc
      nlinarith [a2.1, a2.2, a3.1]
    have h2 : (-1 : ℝ) < n := by
      by_contra hc
      rw [not_lt] at hc
      nlinarith [a2.1, a2.2, a3.1]
    have h3 : n < 1 := by exact_mod_cast h1
    have h4 : -1 < n := by exact_mod_cast h2
    omega
  rw [hn0, Int.cast_zero, mul_zero] at hn
  rw [poleLog, Complex.log_im]
  show X.arg = _
  rw [← hY, a1, b1, b2]
  linarith

/-- **The mean of the opening before calibration, on the whole half-plane.** -/
theorem mean_full_pre (hz1 : 0 < o.z.im) (hord : o.a.ordered)
    (hm : ∀ i, cis (o.a.v i) ≠ o.poleImage) (q b C : ℝ) {w : ℂ} (hwi : 0 < w.im) :
    o.a.harmonic q C (o.f w) + (o.a.strength q * (o.a.w - 2 * (poleLog (conj o.z) w).im) -
      chi q * (o.a.w + Real.pi / 2 - 2 * (poleLog (conj o.z) w).im)) =
      lHarm q o.a.ρ (Rt o) o.location w + calC o q C b := by
  have hp := (pivot_spec o hz1).1
  have hd : th0 o - o.a.w = o.pivot := by rw [th0]; ring
  have hg : ∀ i, th0 o - (o.a.v i + o.a.offset i) = o.pivot - o.a.gap i := fun i => by
    rw [th0, CircleWord.gap]; ring
  have h1 := harmonic_chart (R := Rt o) (ρ := o.a.ρ) (v := o.a.v) (o := o.a.offset) q C
    (A := o.z.im) (C := o.z.re) (θ := th0 o) (w := o.a.w) hz1 (by rw [hd]; exact hp)
    (fun i y => by
      have := ang_add_turn (o.a.v i) (o.a.turns i) y
      exact this)
    (fun i hi => by
      rw [hg]
      have h2 : o.a.gap i < o.pivot := hi
      exact ⟨by linarith, by linarith [hp.2, (hord.2 i).1]⟩)
    (fun i hi => by
      rw [hg]
      have h2 : o.pivot < o.a.gap i :=
        lt_of_le_of_ne (not_lt.1 hi) (gap_ne_pivot hz1 hm i).symm
      exact ⟨by linarith [hp.1, (hord.2 i).2], by linarith⟩)
    (y := o.f w) (mem_ball_zero_iff.1 (f_mem_D hz1 hwi))
  have h0 : o.z.im * Real.cot ((th0 o - o.a.w) / 2) + o.z.re = 0 := by
    rw [hd, re_eq o hz1]; ring
  have hinv : mob o.z.im o.z.re (cis (th0 o)) (o.f w) = w := by
    rw [(pivot_spec o hz1).2, ← inv_eq o (f_ne_pole hz1 hwi.le), inv_f hz1 hwi.le]
  rw [h0, hinv, Complex.ofReal_zero, sub_zero] at h1
  simp only [relpos_zero o hz1 _ hm] at h1
  rw [harmonic_eq, h1, ang_f_full o hz1 hwi, calC]
  have hσ : o.a.strength q = chi q + (2 + ∑ i, o.a.ρ i) / (2 * Real.sqrt q) := rfl
  rw [hσ]
  ring

/-- **The calibrated mean of the opening on the whole half-plane.** -/
theorem mean_full (hv : o.valid) (q b C : ℝ) {w : ℂ} (hwi : 0 < w.im) :
    o.a.harmonic q C (o.f w) + (o.a.strength q * (o.a.w - 2 * (poleLog (conj o.z) w).im) -
      chi q * (o.a.w + Real.pi / 2 - 2 * (poleLog (conj o.z) w).im)) - o.calibration q b C =
      o.word.mean q w := by
  have g := geo_of_valid hv
  rw [calibration_eq hv, word_mean_eq g q hwi, mean_full_pre o g.z_pos g.ordered g.marks q b C hwi]
  ring

end IGBlueprint.Lib.N25_6Fin
