import IGBlueprint.Lib.N33_1FinIClk
import IGBlueprint.Lib.RadialChordal

/-!
# Node 33.1: the Schramm–Wilson window of an interior target

The chord read in the radial clock `tm`: `rW` is the radial driver, `rTh` the angle of the chordal target, `rA`, `rC`
the scale and the centre of the moving chart. They form a window (`window`) whose chordal driver is the driver of the
chord (`chord_eq`), and whose chart at time zero is `dh u`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open QuantumZipper (fwdMap fwdHull logDerivFwd)
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N33_1Fin

open IGBlueprint IGBlueprint.Lib

/-- The continuous argument of the derivative at `u`. -/
def dl (W : ℝ → ℝ) (u : ℂ) (t : ℝ) : ℝ := (logDerivFwd W t u).im
/-- The radial driver. -/
def rW (W : ℝ → ℝ) (u : ℂ) : Angle := fun s => 2 * (fwdMap W (tm W u s) u).arg - dl W u (tm W u s)
/-- The angle of the chordal target. -/
def rTh (W : ℝ → ℝ) (u : ℂ) (s : ℝ) : ℝ := fullTurn - dl W u (tm W u s)
/-- The scale of the chart. -/
def rA (W : ℝ → ℝ) (u : ℂ) (s : ℝ) : ℝ := (fwdMap W (tm W u s) u).im
/-- The centre of the chart. -/
def rC (W : ℝ → ℝ) (u : ℂ) (s : ℝ) : ℝ := (fwdMap W (tm W u s) u).re + W (tm W u s)

variable {W : ℝ → ℝ} {u : ℂ} {τ : ℝ}

theorem cot_pi_sub_arg {z : ℂ} (hz : 0 < z.im) : Real.cot (π - z.arg) = -(z.re / z.im) := by
  have h0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  have hn := norm_pos_iff.2 h0
  rw [Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub, Complex.cos_arg h0, Complex.sin_arg]
  field_simp

theorem sin_pi_sub_arg {z : ℂ} (hz : 0 < z.im) : 0 < Real.sin (π - z.arg) := by
  have h0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  rw [Real.sin_pi_sub, Complex.sin_arg]
  exact div_pos hz (norm_pos_iff.2 h0)

theorem norm_four (z : ℂ) : ‖z‖ ^ 4 = (z.re ^ 2 + z.im ^ 2) ^ 2 := by
  rw [show ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 by ring, Complex.sq_norm, Complex.normSq_apply]; ring

theorem im_two_div_sq (z : ℂ) (hz : 0 < z.im) :
    z.re ^ 2 + z.im ^ 2 ≠ 0 ∧ (2 / z ^ 2).im = -4 * z.re * z.im / (z.re ^ 2 + z.im ^ 2) ^ 2 := by
  have h1 : z.re ^ 2 + z.im ^ 2 ≠ 0 := by positivity
  refine ⟨h1, ?_⟩
  have h2 : z.re * z.re + z.im * z.im ≠ 0 := by nlinarith [sq_nonneg z.re, pow_pos hz 2]
  rw [Complex.div_im, map_pow, Complex.normSq_apply]
  simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
  field_simp
  ring

theorem half_gap (s : ℝ) (hs : 0 ≤ s) : (rTh W u s - rW W u s.toNNReal) / 2 = π - (fwdMap W (tm W u s) u).arg := by
  rw [rW, Real.coe_toNNReal s hs, rTh]
  show (2 * π - _ - _) / 2 = _
  ring

namespace Blow

variable (h : Blow W u τ)
include h

theorem im_pos {s : ℝ} (hs : 0 ≤ s) : 0 < (fwdMap W (tm W u s) u).im :=
  InteractingSLE.Ito.im_fwdMap_pos h.cont (h.tm_nonneg hs) (h.alive hs) ⟨h.tm_nonneg hs, le_rfl⟩

theorem zc_eq {s : ℝ} (hs : 0 ≤ s) :
    SW.zc (rTh W u) (rW W u) s = -((fwdMap W (tm W u s) u).re / (fwdMap W (tm W u s) u).im) := by
  rw [SW.zc, half_gap s hs, cot_pi_sub_arg (h.im_pos hs)]

/-- A function of the chordal time read at the radial clock. -/
theorem comp_tm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {f' : E} {S s : ℝ}
    (hs : s ∈ Icc 0 S) (hf : HasDerivWithinAt f f' (Icc 0 (tm W u S)) (tm W u s)) :
    HasDerivWithinAt (fun r => f (tm W u r)) ((sp W u (tm W u s))⁻¹ • f') (Icc 0 S) s :=
  hf.scomp s (h.tm_deriv hs) fun _ hr => h.tm_mem hr

theorem g_deriv {S s : ℝ} (hs : s ∈ Icc 0 S) :
    HasDerivWithinAt (fun r => fwdMap W (tm W u r) u + W (tm W u r))
      ((sp W u (tm W u s))⁻¹ • (2 / fwdMap W (tm W u s) u)) (Icc 0 S) s :=
  h.comp_tm hs (f := fun t => fwdMap W t u + W t) (InteractingSLE.Ito.hasDerivWithinAt_fwdMap_add h.cont
    (h.tm_nonneg (hs.1.trans hs.2)) (h.alive (hs.1.trans hs.2)) (h.tm_mem hs))

theorem dl_deriv' {T t : ℝ} (hT : 0 ≤ T) (hTτ : T < τ) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (dl W u) (-(2 / fwdMap W t u ^ 2).im) (Icc 0 T) t := by
  have hc : ContinuousOn (fun s => 2 / fwdMap W s u ^ 2) (Icc 0 T) :=
    continuousOn_const.div ((InteractingSLE.Ito.continuousOn_fwdMap_time' h.cont hT (h.live T hT hTτ)).pow 2)
      fun v hv => pow_ne_zero _ (InteractingSLE.Ito.fwdMap_ne_zero h.cont hT (h.live T hT hTτ) hv)
  have h1 := (QuantumZipper.FwdClock.hasDerivWithinAt_integral_Icc hc ht).neg
  have h2 := Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t h1
  refine (h2.congr_deriv ?_)
  simp

theorem dl_deriv {S s : ℝ} (hs : s ∈ Icc 0 S) :
    HasDerivWithinAt (fun r => dl W u (tm W u r))
      ((sp W u (tm W u s))⁻¹ • -(2 / fwdMap W (tm W u s) u ^ 2).im) (Icc 0 S) s :=
  h.comp_tm hs (h.dl_deriv' (h.tm_nonneg (hs.1.trans hs.2)) (h.tm_lt (hs.1.trans hs.2)) (h.tm_mem hs))

theorem z_cont (S : ℝ) (hS : 0 ≤ S) : ContinuousOn (fun s => fwdMap W (tm W u s) u) (Icc 0 S) :=
  (InteractingSLE.Ito.continuousOn_fwdMap_time' h.cont (h.tm_nonneg hS) (h.alive hS)).comp
    (h.tm_cont.mono fun _ hr => hr.1) fun _ hr => h.tm_mem hr

theorem rW_cont : Continuous (rW W u) := by
  have key : ContinuousOn (fun s : ℝ => 2 * (fwdMap W (tm W u s) u).arg - dl W u (tm W u s)) (Ici 0) := by
    intro s (hs : 0 ≤ s)
    have hS : 0 ≤ s + 1 := by linarith
    have hsS : s ∈ Icc 0 (s + 1) := ⟨hs, by linarith⟩
    have h1 : ContinuousWithinAt (fun s : ℝ => (fwdMap W (tm W u s) u).arg) (Icc 0 (s + 1)) s :=
      ContinuousAt.comp_continuousWithinAt (f := fun s => fwdMap W (tm W u s) u)
        (Complex.continuousAt_arg (Or.inr (h.im_pos hs).ne')) (h.z_cont _ hS s hsS)
    have h2 := (h1.const_mul 2).sub (h.dl_deriv hsS).continuousWithinAt
    refine h2.mono_of_mem_nhdsWithin ?_
    have : Iio (s + 1) ∈ 𝓝 s := Iio_mem_nhds (by linarith)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds this] with r h3 h4 using ⟨h3, h4.le⟩
  exact key.comp_continuous NNReal.continuous_coe fun s => s.2

/-- **The window of the interior target.** -/
theorem window {S : ℝ} (hS : 0 ≤ S) : SW.IsWindow (rW W u) S (rTh W u) (rA W u) (rC W u) (tm W u) where
  nonneg := hS
  cont := (h.rW_cont.comp continuous_real_toNNReal).continuousOn
  pole s hs := by
    rw [half_gap s hs.1, cot_pi_sub_arg (h.im_pos hs.1)]
    refine ((h.dl_deriv hs).const_sub fullTurn).congr_deriv ?_
    have hy := h.im_pos hs.1
    rw [smul_eq_mul, sp, norm_four, (im_two_div_sq _ hy).2]
    have := (im_two_div_sq _ hy).1
    set z := fwdMap W (tm W u s) u
    field_simp
  sep s hs := by rw [half_gap s hs.1]; exact (sin_pi_sub_arg (h.im_pos hs.1)).ne'
  A_pos s hs := h.im_pos hs.1
  A_deriv s hs := by
    rw [h.zc_eq hs.1]
    have h1 := Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt s (h.g_deriv hs)
    have h2 : HasDerivWithinAt (rA W u) ((sp W u (tm W u s))⁻¹ • (2 / fwdMap W (tm W u s) u)).im (Icc 0 S) s :=
      (h1.congr (fun r _ => by simp [rA]) (by simp [rA])).congr_deriv rfl
    refine h2.congr_deriv ?_
    have hy := h.im_pos hs.1
    rw [Complex.smul_im, smul_eq_mul, QuantumZipper.FwdClock.im_two_div, sp, norm_four, Complex.sq_norm,
      Complex.normSq_apply]
    show _ = -(fwdMap W (tm W u s) u).im * _ / 2
    set z := fwdMap W (tm W u s) u
    have : z.re ^ 2 + z.im ^ 2 ≠ 0 := by positivity
    have : z.re * z.re + z.im * z.im ≠ 0 := by nlinarith
    field_simp
    ring
  C_deriv s hs := by
    rw [h.zc_eq hs.1]
    have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt s (h.g_deriv hs)
    have h2 : HasDerivWithinAt (rC W u) ((sp W u (tm W u s))⁻¹ • (2 / fwdMap W (tm W u s) u)).re (Icc 0 S) s :=
      (h1.congr (fun r _ => by simp [rC]) (by simp [rC])).congr_deriv rfl
    refine h2.congr_deriv ?_
    have hy := h.im_pos hs.1
    rw [Complex.smul_re, smul_eq_mul, sp, norm_four, Complex.div_re, Complex.normSq_apply]
    show _ = -(fwdMap W (tm W u s) u).im * _ * _ / 2
    set z := fwdMap W (tm W u s) u
    have : z.re ^ 2 + z.im ^ 2 ≠ 0 := by positivity
    have : z.re * z.re + z.im * z.im ≠ 0 := by nlinarith
    simp only [Complex.re_ofNat, Complex.im_ofNat]
    field_simp
    ring
  u_deriv s hs := by
    refine (h.tm_deriv hs).congr_deriv ?_
    have hy := h.im_pos hs.1
    rw [SW.udot, h.zc_eq hs.1, sp, norm_four, rA]
    set z := fwdMap W (tm W u s) u
    have : z.re ^ 2 + z.im ^ 2 ≠ 0 := by positivity
    field_simp
  u_zero := h.tm_zero

/-- The chordal driver of the window is the driver of the chord. -/
theorem chord_eq {S : ℝ} (hS : 0 ≤ S) {v : ℝ} (hv : v ∈ Icc 0 (tm W u S)) :
    SW.chordDriver (rA W u) (rC W u) (rTh W u) (rW W u) (tm W u) S v = W v := by
  have hvτ : v < τ := hv.2.trans_lt (h.tm_lt hS)
  have h0 : ck W u v ∈ Icc 0 S := by
    have := (h.ck_strict (h.tm_nonneg hS) (h.tm_lt hS)).monotoneOn
    refine ⟨?_, ?_⟩
    · rw [← h.ck_zero]; exact this ⟨le_rfl, h.tm_nonneg hS⟩ hv hv.1
    · rw [← h.ck_tm hS]; exact this hv ⟨h.tm_nonneg hS, le_rfl⟩ hv.2
  have h1 := (h.window hS).chordDriver_clock h0
  rw [h.tm_ck hv.1 hvτ] at h1
  rw [h1, SW.wch, h.zc_eq h0.1, rA, rC, h.tm_ck hv.1 hvτ]
  have := InteractingSLE.Ito.im_fwdMap_pos h.cont hv.1 (h.live v hv.1 hvτ) ⟨hv.1, le_rfl⟩
  field_simp
  ring

theorem at_zero : rA W u 0 = u.im ∧ rC W u 0 = u.re ∧ rTh W u 0 = fullTurn := by
  have h0 := h.live 0 le_rfl h.pos
  have h1 := InteractingSLE.Ito.fwdMap_eq_sub_add_integral h.cont le_rfl h0 (s := 0) ⟨le_rfl, le_rfl⟩
  have h2 : fwdMap W 0 u = u := by rw [h1, h.zero]; simp
  refine ⟨by rw [rA, h.tm_zero, h2], by rw [rC, h.tm_zero, h2, h.zero, add_zero], ?_⟩
  rw [rTh, h.tm_zero, dl, logDerivFwd]
  simp

/-- The chart at time zero. -/
theorem chart_zero {z : ℂ} (hz : 1 - z ≠ 0) : SW.mob (rA W u 0) (rC W u 0) (cis (rTh W u 0)) z = dh u z := by
  obtain ⟨h1, h2, h3⟩ := h.at_zero
  have hc : cis fullTurn = 1 := by
    unfold cis fullTurn; push_cast; exact Complex.exp_two_pi_mul_I
  rw [h1, h2, h3, hc, SW.mob, dh, mul_div_assoc', div_add' _ _ _ hz]
  congr 1
  apply Complex.ext <;> simp <;> ring

end Blow

end IGBlueprint.Lib.N33_1Fin
