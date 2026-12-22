import IGBlueprint.Lib.HarmBoundary
import Mathlib.Analysis.Complex.Harmonic.Poisson

/-!
# Node 35.3: positive harmonic functions on a half disc which vanish on the diameter

Two values of such a function near the centre compare like the distances to the diameter, with an
absolute constant. The proof is the Poisson formula for the odd reflection.
-/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology Complex InnerProductSpace
open scoped ComplexConjugate Real

namespace IGBlueprint.Lib.N35_3

open QuantumZipper (H)
open InteractingSLE.Analysis.SchwarzHarmonic

/-- The difference of the Poisson kernels at `w` and at its conjugate. -/
theorem poisson_sub_conj35 {R : ℝ} {w z : ℂ} (hz : ‖z‖ = R) (hw : ‖w‖ < R) :
    poissonKernel 0 w z - poissonKernel 0 (conj w) z =
      (R^2 - ‖w‖^2) * (4 * z.im * w.im) / (‖z - w‖^2 * ‖z - conj w‖^2) := by
  have h1 : 0 < ‖z - w‖ := by
    have := norm_sub_norm_le z w
    linarith
  have h2 : 0 < ‖z - conj w‖ := by
    have := norm_sub_norm_le z (conj w)
    rw [Complex.norm_conj] at this
    linarith
  have h3 : ‖z - conj w‖^2 - ‖z - w‖^2 = 4 * z.im * w.im := by
    rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    simp only [sub_re, sub_im, conj_re, conj_im]
    ring
  rw [poissonKernel_def, poissonKernel_def]
  simp only [sub_zero, Complex.norm_conj, hz]
  rw [div_sub_div _ _ (pow_ne_zero 2 h1.ne') (pow_ne_zero 2 h2.ne'), ← h3]
  congr 1
  ring

/-- **The odd Poisson formula, bounded on both sides.** -/
theorem odd_poisson_bounds35 {v : ℂ → ℝ} {R : ℝ} (hR : 0 < R)
    (hv : HarmonicOnNhd v (closedBall 0 R)) (hodd : ∀ z, v (conj z) = - v z)
    (hpos : ∀ z, ‖z‖ = R → 0 < z.im → 0 ≤ v z) {w : ℂ} (hw : ‖w‖ ≤ R/2) (hwi : 0 ≤ w.im) :
    let m := Real.circleAverage (fun z => z.im * v z) 0 R
    16/(27*R^2) * w.im * m ≤ 2 * v w ∧ 2 * v w ≤ 64/R^2 * w.im * m := by
  intro m
  have hwR : ‖w‖ < R := by linarith
  have hsph : ∀ z ∈ sphere (0:ℂ) |R|, ‖z‖ = R := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    rw [hz, abs_of_pos hR]
  have hvc : ContinuousOn v (sphere 0 |R|) := hv.continuousOn.mono fun z hz =>
    mem_closedBall_zero_iff.2 (hsph z hz).le
  have hPc : ∀ a : ℂ, ‖a‖ < R → ContinuousOn (poissonKernel 0 a • v) (sphere 0 |R|) := by
    intro a ha
    have e : poissonKernel 0 a = fun z => (‖z‖^2 - ‖a‖^2)/‖z - a‖^2 := by
      funext z
      simp only [poissonKernel_def, sub_zero]
    rw [e]
    refine ContinuousOn.mul (ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => ?_) hvc
    have := norm_sub_norm_le z a
    rw [hsph z hz] at this
    exact pow_ne_zero 2 (by linarith : 0 < ‖z - a‖).ne'
  have hw' : ‖conj w‖ < R := by rwa [Complex.norm_conj]
  have h1 := HarmonicOnNhd.circleAverage_poissonKernel_smul hv
    (mem_ball_zero_iff.2 hwR)
  have h2 := HarmonicOnNhd.circleAverage_poissonKernel_smul hv
    (mem_ball_zero_iff.2 hw')
  rw [hodd] at h2
  have hI1 := (hPc w hwR).circleIntegrable'
  have hI2 := (hPc (conj w) hw').circleIntegrable'
  have h3 : 2 * v w = Real.circleAverage
      (poissonKernel 0 w • v - poissonKernel 0 (conj w) • v) 0 R := by
    rw [Real.circleAverage_sub hI1 hI2, h1, h2]
    ring
  have hIm : CircleIntegrable (fun z => z.im * v z) 0 R :=
    (Complex.continuous_im.continuousOn.mul hvc).circleIntegrable'
  have hzv : ∀ z ∈ sphere (0:ℂ) |R|, 0 ≤ z.im * v z := by
    intro z hz
    have hz' := hsph z hz
    rcases lt_trichotomy z.im 0 with h | h | h
    · have h4 := hpos (conj z) (by rw [Complex.norm_conj, hz']) (by rw [conj_im]; linarith)
      rw [hodd] at h4
      nlinarith
    · rw [h, zero_mul]
    · exact mul_nonneg h.le (hpos z hz' h)
  have hkey : ∀ z ∈ sphere (0:ℂ) |R|,
      16/(27*R^2) * w.im * (z.im * v z) ≤
        (poissonKernel 0 w • v - poissonKernel 0 (conj w) • v) z ∧
      (poissonKernel 0 w • v - poissonKernel 0 (conj w) • v) z ≤
        64/R^2 * w.im * (z.im * v z) := by
    intro z hz
    have hz' := hsph z hz
    have e : (poissonKernel 0 w • v - poissonKernel 0 (conj w) • v) z =
        (R^2 - ‖w‖^2) * 4 / (‖z - w‖^2 * ‖z - conj w‖^2) * (w.im * (z.im * v z)) := by
      show poissonKernel 0 w z * v z - poissonKernel 0 (conj w) z * v z = _
      rw [← sub_mul, poisson_sub_conj35 hz' hwR]
      ring
    have hq := mul_nonneg hwi (hzv z hz)
    have a1 : R/2 ≤ ‖z - w‖ := by
      have := norm_sub_norm_le z w
      linarith
    have a2 : ‖z - w‖ ≤ 3*R/2 := by
      have := norm_sub_le z w
      linarith
    have b1 : R/2 ≤ ‖z - conj w‖ := by
      have := norm_sub_norm_le z (conj w)
      rw [Complex.norm_conj] at this
      linarith
    have b2 : ‖z - conj w‖ ≤ 3*R/2 := by
      have := norm_sub_le z (conj w)
      rw [Complex.norm_conj] at this
      linarith
    have hR2 : 0 < R/2 := by linarith
    have hw0 := norm_nonneg w
    have c1 : (R/2)^2 * (R/2)^2 ≤ ‖z - w‖^2 * ‖z - conj w‖^2 := by gcongr
    have c2 : ‖z - w‖^2 * ‖z - conj w‖^2 ≤ (3*R/2)^2 * (3*R/2)^2 := by gcongr
    have hd : 0 < ‖z - w‖^2 * ‖z - conj w‖^2 := lt_of_lt_of_le (by positivity) c1
    have d1 : 3*R^2 ≤ (R^2 - ‖w‖^2) * 4 := by nlinarith
    have d2 : (R^2 - ‖w‖^2) * 4 ≤ 4*R^2 := by nlinarith
    rw [e, mul_assoc, mul_assoc (64/R^2)]
    constructor
    · refine mul_le_mul_of_nonneg_right ?_ hq
      calc 16/(27*R^2) = 3*R^2/((3*R/2)^2 * (3*R/2)^2) := by field_simp; norm_num
        _ ≤ _ := div_le_div₀ (by nlinarith) d1 hd c2
    · refine mul_le_mul_of_nonneg_right ?_ hq
      calc _ ≤ 4*R^2/((R/2)^2 * (R/2)^2) := div_le_div₀ (by positivity) d2 (by positivity) c1
        _ = 64/R^2 := by field_simp; norm_num
  have hId := hI1.sub hI2
  constructor
  · rw [h3, ← smul_eq_mul (a := 16/(27*R^2) * w.im), ← Real.circleAverage_fun_smul]
    exact Real.circleAverage_mono (hIm.const_fun_smul) hId fun z hz => (hkey z hz).1
  · rw [h3, ← smul_eq_mul (a := 64/R^2 * w.im), ← Real.circleAverage_fun_smul]
    exact Real.circleAverage_mono hId (hIm.const_fun_smul) fun z hz => (hkey z hz).2

/-- **Comparison on a half disc.** A nonnegative harmonic function on an upper half disc of radius
`r` which tends to `0` at the diameter. -/
theorem halfDisc_compare35 {u : ℂ → ℝ} {r : ℝ} (hr : 0 < r)
    (hu : HarmonicOnNhd u (ball 0 r ∩ H)) (hpos : ∀ z ∈ ball (0:ℂ) r ∩ H, 0 ≤ u z)
    (hlim : ∀ x : ℝ, (x:ℂ) ∈ ball (0:ℂ) r → Tendsto u (𝓝[ball 0 r ∩ H] (x:ℂ)) (𝓝 0))
    {w w₀ : ℂ} (hw : ‖w‖ ≤ r/4) (hwi : 0 < w.im) (hw₀ : ‖w₀‖ ≤ r/4) (hw₀i : 0 < w₀.im) :
    u w * w₀.im ≤ 108 * (w.im * u w₀) := by
  have hV : HarmonicOnNhd (oddExtension u) (ball 0 r) :=
    harmonicOnNhd_oddExtension isOpen_ball (fun z hz => by
      rw [mem_ball_zero_iff] at hz ⊢
      rwa [Complex.norm_conj]) hu hlim
  have hR : 0 < r/2 := by linarith
  have hB := fun {a : ℂ} (ha : ‖a‖ ≤ r/4) (hai : 0 < a.im) =>
    odd_poisson_bounds35 (v := oddExtension u) hR
      (hV.mono (closedBall_subset_ball (by linarith))) (oddExtension_conj u)
      (fun z hz hzi => by
        rw [oddExtension_of_pos hzi]
        exact hpos z ⟨mem_ball_zero_iff.2 (by linarith), hzi⟩)
      (w := a) (by linarith) hai.le
  have h1 := (hB hw hwi).2
  have h2 := (hB hw₀ hw₀i).1
  rw [oddExtension_of_pos hwi] at h1
  rw [oddExtension_of_pos hw₀i] at h2
  set m := Real.circleAverage (fun z => z.im * oddExtension u z) 0 (r/2)
  have h3 := mul_le_mul_of_nonneg_right h1 hw₀i.le
  have h4 := mul_le_mul_of_nonneg_left h2 (mul_pos (by norm_num : (0:ℝ) < 108) hwi).le
  have e : 108 * w.im * (16/(27*(r/2)^2) * w₀.im * m) = 64/(r/2)^2 * w.im * m * w₀.im := by
    field_simp
    ring
  rw [e] at h4
  linarith

end IGBlueprint.Lib.N35_3
