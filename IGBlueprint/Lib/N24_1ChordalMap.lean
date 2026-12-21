import IGBlueprint.Lib.N24_1TargetDiff
import IGBlueprint.Lib.RadWin
import IGBlueprint.Lib.RadWinB
import IGBlueprint.Lib.WinDet
import InteractingSLE.Spec.Supplement.SB2VrRad

/-! # Node 24.1: Deterministic Schramm–Wilson chart and clearance bound on `[0, o.time r]`

For any opening `o` with `0 < o.R` and `8 * o.R < o.z.im`, define an explicit deterministic
clearance constant `openingEps o > 0`. For every valid infinite-lifetime radial path `r`
with continuous `r.W` and `r.W 0 = o.a.w`:
1. On `[0, o.time r]`, the canonical relative pole `Yp (openingEps o) o.pivot (rp r.W)`
   stays inside `[4 * openingEps o, 2π - 4 * openingEps o]` (`opening_inside_time`).
2. Hence `(θp, Ap, Cp, up)` forms a Schramm–Wilson window on `[0, o.time r]` (`opening_isWindow`),
   with `chordDriver ... 0 = 0`, `fwdHull ... (u t) ⊆ closedBall 0 o.R`, `2 * u t ≤ o.R ^ 2`,
   `6 * o.R < A t`, `|C t - o.z.re| ≤ o.R / 12`, and `|wch t| ≤ 6 * o.R`.
3. Every `z ∈ H \ fwdHull ... (u t)` satisfies `o.f z ∈ r.dom t` and
   `k_t z = fwdMap W (u t) z + W (u t) = SW.mob (A t) (C t) (cis (θ t)) (r.g t (o.f z))`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N24_1

open IGBlueprint IGBlueprint.Lib.SW IGBlueprint.Lib.WinDet

/-! ### Deterministic clearance constant -/

/-- Explicit upper bound for `|cot(Y/2)|` on `[0, o.time r]` plus a unit margin. -/
def openingBound (o : Opening) : ℝ :=
  (6 * o.R + o.R / 12 + |o.z.re|) / (6 * o.R) + 1

/-- Explicit deterministic pole-clearance parameter depending only on `(o.R, o.z, o.pivot)`. -/
def openingEps (o : Opening) : ℝ :=
  min (min (o.pivot / 8) ((2 * π - o.pivot) / 8))
    (1 / (4 * Real.sqrt (openingBound o ^ 2 + 1)))

theorem openingEps_pos {o : Opening} (hz : 0 < o.z.im) : 0 < openingEps o := by
  have hp := (opening_pivot_spec o hz).1
  unfold openingEps
  have h1 : 0 < o.pivot / 8 := by linarith [hp.1]
  have h2 : 0 < (2 * π - o.pivot) / 8 := by unfold fullTurn at hp; linarith [hp.2]
  have h3 : 0 < 1 / (4 * Real.sqrt (openingBound o ^ 2 + 1)) := by positivity
  exact lt_min (lt_min h1 h2) h3

theorem four_mul_openingEps_le_pi {o : Opening} (hz : 0 < o.z.im) :
    4 * openingEps o ≤ π := by
  have h1 : openingEps o ≤ o.pivot / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : openingEps o ≤ (2 * π - o.pivot) / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have hsum : 2 * openingEps o ≤ π / 4 := by linarith
  linarith [Real.pi_pos]

theorem openingEps_lt_pi {o : Opening} (hz : 0 < o.z.im) : openingEps o < π := by
  linarith [four_mul_openingEps_le_pi hz, openingEps_pos hz]

theorem pivot_mem_Icc_four_openingEps {o : Opening} (hz : 0 < o.z.im) :
    o.pivot ∈ Icc (4 * openingEps o) (2 * π - 4 * openingEps o) := by
  have hpos : 0 < openingEps o := openingEps_pos hz
  have h1 : openingEps o ≤ o.pivot / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : openingEps o ≤ (2 * π - o.pivot) / 8 := (min_le_left _ _).trans (min_le_right _ _)
  exact ⟨by linarith, by linarith⟩

theorem mem_Ioo_four_openingEps_of_abs_cot_le {o : Opening} (hR : 0 < o.R) (hz : 0 < o.z.im)
    {y : ℝ} (hy : y ∈ Ioo 0 (2 * π)) (hcot : |Real.cot (y / 2)| ≤ openingBound o - 1) :
    y ∈ Ioo (4 * openingEps o) (2 * π - 4 * openingEps o) := by
  have hB : 0 ≤ openingBound o - 1 := by
    unfold openingBound; rw [add_sub_cancel_right]; positivity
  have hsin_pos : 0 < Real.sin (y / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hy.1]) (by linarith [hy.2])
  have hcot_sq : Real.cot (y / 2) ^ 2 + 1 = (Real.sin (y / 2) ^ 2)⁻¹ := by
    rw [Real.cot_eq_cos_div_sin, div_pow]
    have hs : Real.sin (y / 2) ^ 2 ≠ 0 := pow_ne_zero 2 hsin_pos.ne'
    field_simp [hs]
    linarith [Real.sin_sq_add_cos_sq (y / 2)]
  have hsq_le : Real.cot (y / 2) ^ 2 + 1 < openingBound o ^ 2 + 1 := by
    have h1 : Real.cot (y / 2) ^ 2 ≤ (openingBound o - 1) ^ 2 := by
      rw [← sq_abs (Real.cot (y / 2))]
      exact pow_le_pow_left₀ (abs_nonneg _) hcot 2
    nlinarith
  have hsin_sq : (openingBound o ^ 2 + 1)⁻¹ < Real.sin (y / 2) ^ 2 := by
    have hinv := inv_strictAnti₀ (by positivity : (0 : ℝ) < Real.cot (y / 2) ^ 2 + 1) hsq_le
    rw [hcot_sq, inv_inv] at hinv
    exact hinv
  have hsin_gt : 1 / Real.sqrt (openingBound o ^ 2 + 1) < Real.sin (y / 2) := by
    rw [one_div, ← Real.sqrt_inv]
    exact (Real.sqrt_lt' hsin_pos).2 hsin_sq
  have heps : 4 * openingEps o ≤ 1 / Real.sqrt (openingBound o ^ 2 + 1) := by
    have h0 : openingEps o ≤ 1 / (4 * Real.sqrt (openingBound o ^ 2 + 1)) := min_le_right _ _
    have hs : 0 < Real.sqrt (openingBound o ^ 2 + 1) := by positivity
    rw [le_div_iff₀ (by positivity)] at h0
    rw [le_div_iff₀ hs]
    nlinarith [h0]
  have hle1 : Real.sin (y / 2) ≤ y / 2 := Real.sin_le (by linarith [hy.1])
  have hle2 : Real.sin (y / 2) ≤ π - y / 2 := by
    rw [← Real.sin_pi_sub]
    exact Real.sin_le (by linarith [hy.2])
  exact ⟨by linarith, by linarith⟩

/-! ### Auxiliary geometric and ODE bounds on a window -/

private theorem isPreconnected_H_sdiff_closedBall {R : ℝ} (hR : 0 < R) :
    IsPreconnected (QuantumZipper.H \ Metric.closedBall (0 : ℂ) R) := by
  let g : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) * cis p.2
  have hg : Continuous g := (Complex.continuous_ofReal.comp continuous_fst).mul
    ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)))
  have hset : g '' (Ioi R ×ˢ Ioo (0 : ℝ) π) = QuantumZipper.H \ Metric.closedBall (0 : ℂ) R := by
    ext w
    constructor
    · rintro ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩
      have hr0 : 0 < r := hR.trans hr
      have him : 0 < (g (r, θ)).im := by
        dsimp only [g, cis]
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.exp_ofReal_mul_I_im]
        exact mul_pos hr0 (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
      have hnorm : R < ‖g (r, θ)‖ := by
        dsimp only [g, cis]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hr
      exact ⟨him, by simpa [Metric.mem_closedBall, dist_zero_right] using not_le.2 hnorm⟩
    · rintro ⟨hwH, hwB⟩
      have hnorm : R < ‖w‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hwB
      have harg : w.arg ∈ Ioo (0 : ℝ) π :=
        ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 (show 0 ≤ w.im from (show 0 < w.im from hwH).le))
           (fun h => by linarith [(Complex.arg_eq_zero_iff.1 h.symm).2, show 0 < w.im from hwH]),
         lt_of_le_of_ne (Complex.arg_le_pi w) fun h => by
           have := (Complex.arg_eq_pi_iff.1 h).2; linarith [show 0 < w.im from hwH]⟩
      refine ⟨(‖w‖, w.arg), ⟨hnorm, harg⟩, ?_⟩
      simpa only [g, cis] using Complex.norm_mul_exp_arg_mul_I w
  rw [← hset]
  exact ((convex_Ioi R).prod (convex_Ioo (0 : ℝ) π)).isPreconnected.image g hg.continuousOn

/-- On any window `[0, T]`, `A(s)^2 + 4 * u(s)` is monotone nondecreasing in `s`,
giving `A(s)^2 ≥ A(0)^2 - 4 * u(s)`. -/
theorem Ap_sq_add_four_up_mono {A0 ε y0 : ℝ} {w : ℝ → ℝ} (hw : Continuous w)
    (hε : 0 < ε) (hεπ : ε < π) {T : ℝ} (hT : 0 ≤ T) {s : ℝ} (hs : s ∈ Icc 0 T) :
    A0 ^ 2 ≤ Ap A0 ε y0 w s ^ 2 + 4 * up A0 ε y0 w s := by
  let f : ℝ → ℝ := fun r => Ap A0 ε y0 w r ^ 2 + 4 * up A0 ε y0 w r
  have hf_cont : ContinuousOn f (Icc 0 T) :=
    ((continuousOn_Ap hw hε hεπ hT).pow 2).add (continuousOn_const.mul
      (fun r hr => (hasDerivWithinAt_up hw hε hεπ hT hr).continuousWithinAt))
  have hf_deriv : ∀ r ∈ Icc 0 T,
      HasDerivWithinAt f (Ap A0 ε y0 w r ^ 2 * Zp ε y0 w r ^ 2 * (Zp ε y0 w r ^ 2 + 1)) (Icc 0 T) r := by
    intro r hr
    have hA := (hasDerivWithinAt_Ap (A0 := A0) (y0 := y0) hw hε hεπ hT hr).pow 2
    have hu := (hasDerivWithinAt_up (A0 := A0) (y0 := y0) hw hε hεπ hT hr).const_mul 4
    refine (hA.add hu).congr_deriv ?_
    ring
  have hmono : MonotoneOn f (Icc 0 T) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hf_cont
      (fun r hr => by
        have hr' : r ∈ Ioo 0 T := by rwa [interior_Icc] at hr
        exact (hf_deriv r (Ioo_subset_Icc_self hr')).differentiableWithinAt.mono
          (by rw [interior_Icc]; exact Ioo_subset_Icc_self))
      (fun r hr => by
        have hr' : r ∈ Ioo 0 T := by rwa [interior_Icc] at hr
        have hd := (hf_deriv r (Ioo_subset_Icc_self hr')).mono Ioo_subset_Icc_self
        have hnhds : Ioo 0 T ∈ 𝓝 r := isOpen_Ioo.mem_nhds hr'
        rw [(hd.hasDerivAt hnhds).deriv]
        positivity)
  have h0 : f 0 ≤ f s := hmono (left_mem_Icc.2 hT) hs hs.1
  simpa [f, Ap_zero, up] using h0

/-- On any window `[0, T]` with `m ≤ Ap s` everywhere on `[0, T]`, `|Cp s - Cp 0| ≤ up s / m`. -/
theorem abs_Cp_sub_Cp_zero_le {A0 ε y0 m : ℝ} {w : ℝ → ℝ} (hw : Continuous w)
    (hε : 0 < ε) (hεπ : ε < π) (hm : 0 < m) {T : ℝ} (hT : 0 ≤ T)
    (hA : ∀ r ∈ Icc 0 T, m ≤ Ap A0 ε y0 w r) {s : ℝ} (hs : s ∈ Icc 0 T) :
    |Cp A0 ε y0 w s - Cp A0 ε y0 w 0| ≤ up A0 ε y0 w s / m := by
  have hC_int : Cp A0 ε y0 w s - Cp A0 ε y0 w 0 =
      -(1 / 2) * ∫ v in (0 : ℝ)..s, Ap A0 ε y0 w v * (Zp ε y0 w v ^ 2 + 1) * Zp ε y0 w v := by
    unfold Cp; simp; ring
  rw [hC_int, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hZ := continuousOn_Zp (y0 := y0) hw hε hεπ hT
  have hAc := continuousOn_Ap (A0 := A0) (y0 := y0) hw hε hεπ hT
  have hsub : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc_right hs.2
  have hf1 : IntervalIntegrable (fun v => Ap A0 ε y0 w v * (Zp ε y0 w v ^ 2 + 1) * Zp ε y0 w v) MeasureTheory.volume 0 s :=
    (((hAc.mul ((hZ.pow 2).add continuousOn_const)).mul hZ).mono hsub).intervalIntegrable_of_Icc hs.1
  have hf2 : IntervalIntegrable (fun v => Ap A0 ε y0 w v ^ 2 * (Zp ε y0 w v ^ 2 + 1) ^ 2 / (2 * m)) MeasureTheory.volume 0 s :=
    ((((hAc.pow 2).mul (((hZ.pow 2).add continuousOn_const).pow 2)).div_const (2 * m)).mono hsub).intervalIntegrable_of_Icc hs.1
  have hnorm : |∫ v in (0 : ℝ)..s, Ap A0 ε y0 w v * (Zp ε y0 w v ^ 2 + 1) * Zp ε y0 w v| ≤
      ∫ v in (0 : ℝ)..s, Ap A0 ε y0 w v ^ 2 * (Zp ε y0 w v ^ 2 + 1) ^ 2 / (2 * m) := by
    calc |∫ v in (0 : ℝ)..s, Ap A0 ε y0 w v * (Zp ε y0 w v ^ 2 + 1) * Zp ε y0 w v|
        ≤ ∫ v in (0 : ℝ)..s, |Ap A0 ε y0 w v * (Zp ε y0 w v ^ 2 + 1) * Zp ε y0 w v| :=
          intervalIntegral.abs_integral_le_integral_abs hs.1
      _ ≤ ∫ v in (0 : ℝ)..s, Ap A0 ε y0 w v ^ 2 * (Zp ε y0 w v ^ 2 + 1) ^ 2 / (2 * m) := by
          refine intervalIntegral.integral_mono_on hs.1 hf1.abs hf2 fun v hv => ?_
          have hvT : v ∈ Icc 0 T := hsub hv
          have hAv : m ≤ Ap A0 ε y0 w v := hA v hvT
          have hAv0 : 0 < Ap A0 ε y0 w v := hm.trans_le hAv
          rw [abs_mul, abs_mul, abs_of_pos hAv0, abs_of_pos (by positivity : 0 < Zp ε y0 w v ^ 2 + 1)]
          have h2z : 2 * |Zp ε y0 w v| ≤ Zp ε y0 w v ^ 2 + 1 := by
            have := sq_nonneg (|Zp ε y0 w v| - 1)
            rw [sub_sq, sq_abs] at this; linarith
          rw [le_div_iff₀ (by positivity)]
          have h1 : 2 * m * (Ap A0 ε y0 w v * (Zp ε y0 w v ^ 2 + 1) * |Zp ε y0 w v|) ≤
              Ap A0 ε y0 w v ^ 2 * (Zp ε y0 w v ^ 2 + 1) * (2 * |Zp ε y0 w v|) :=
            calc 2 * m * (Ap A0 ε y0 w v * (Zp ε y0 w v ^ 2 + 1) * |Zp ε y0 w v|)
                ≤ 2 * Ap A0 ε y0 w v * (Ap A0 ε y0 w v * (Zp ε y0 w v ^ 2 + 1) * |Zp ε y0 w v|) :=
                  mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              _ = Ap A0 ε y0 w v ^ 2 * (Zp ε y0 w v ^ 2 + 1) * (2 * |Zp ε y0 w v|) := by ring
          have h2 : Ap A0 ε y0 w v ^ 2 * (Zp ε y0 w v ^ 2 + 1) * (2 * |Zp ε y0 w v|) ≤
              Ap A0 ε y0 w v ^ 2 * (Zp ε y0 w v ^ 2 + 1) ^ 2 :=
            calc Ap A0 ε y0 w v ^ 2 * (Zp ε y0 w v ^ 2 + 1) * (2 * |Zp ε y0 w v|)
                ≤ Ap A0 ε y0 w v ^ 2 * (Zp ε y0 w v ^ 2 + 1) * (Zp ε y0 w v ^ 2 + 1) :=
                  mul_le_mul_of_nonneg_left h2z (by positivity)
              _ = Ap A0 ε y0 w v ^ 2 * (Zp ε y0 w v ^ 2 + 1) ^ 2 := by ring
          linarith
  have hup_eq : (1 / 2) * ∫ v in (0 : ℝ)..s, Ap A0 ε y0 w v ^ 2 * (Zp ε y0 w v ^ 2 + 1) ^ 2 / (2 * m) =
      up A0 ε y0 w s / m := by
    unfold up
    rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_const_mul]
    congr 1; funext v; ring
  linarith [mul_le_mul_of_nonneg_left hnorm (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-! ### Main deterministic clearance and chart theorem on `[0, o.time r]` -/

/-- **Bootstrap clearance and full Schramm–Wilson window on `[0, o.time r]`.** -/
theorem opening_chordal_window {o : Opening} (hR : 0 < o.R) (hz : 8 * o.R < o.z.im)
    {r : Radial} (hval : r.valid) (hlife : r.life = ⊤) (hWc : Continuous r.W)
    (hW0 : r.W 0 = o.a.w) :
    let ε := openingEps o
    let w : ℝ → ℝ := fun s => r.W s.toNNReal
    let θ := θp (o.a.w + o.pivot) ε o.pivot w
    let A := Ap o.z.im ε o.pivot w
    let C := Cp o.z.im ε o.pivot w
    let u := up o.z.im ε o.pivot w
    let T := (o.time r : ℝ)
    (∀ s ∈ Icc 0 T, Yp ε o.pivot w s ∈ Icc (4 * ε) (2 * π - 4 * ε)) ∧
    IsWindow r.W T θ A C u ∧
    chordDriver A C θ r.W u T 0 = 0 ∧
    (∀ t : ℝ≥0, t ≤ o.time r →
      QuantumZipper.fwdHull (chordDriver A C θ r.W u T) (u t) ⊆ Metric.closedBall (0 : ℂ) o.R ∧
      2 * u t ≤ o.R ^ 2 ∧
      6 * o.R < A t ∧
      |C t - o.z.re| ≤ o.R / 12 ∧
      |wch A C θ r.W t| ≤ 6 * o.R) := by
  intro ε w θ A C u T
  have hz_pos : 0 < o.z.im := by linarith
  have hε : 0 < ε := openingEps_pos hz_pos
  have hεπ : ε < π := openingEps_lt_pi hz_pos
  have hwc : Continuous w := hWc.comp continuous_real_toNNReal
  have hT0 : 0 ≤ T := (o.time r).coe_nonneg
  have hYp_cont : ContinuousOn (Yp ε o.pivot w) (Icc 0 T) := continuousOn_Yp hwc hε hεπ hT0
  have hhk : (o.a.w + o.pivot) - w 0 - o.pivot = 2 * π * ((0 : ℤ) : ℝ) := by
    simp [w, hW0]
  have hpiv4 := pivot_mem_Icc_four_openingEps hz_pos
  have hC0 : C 0 = o.z.re := by
    have hZ0 : Zp ε o.pivot w 0 = Real.cot (o.pivot / 2) := by
      rw [Zp, Yp_zero hwc hε hεπ, GapPath.gDrift_of_mem ⟨by linarith [hpiv4.1], by linarith [hpiv4.2]⟩]
      ring
    have hloc0 := location_zero_val o hz_pos
    dsimp only [C]
    rw [Cp_zero, hZ0]
    linarith
  have hA0 : A 0 = o.z.im := Ap_zero
  have hθ0 : cis (θ 0) = o.poleImage := by
    dsimp only [θ]
    rw [θp_zero hwc hε hεπ]
    exact (opening_pivot_spec o hz_pos).2
  have hmob0 : ∀ z ∈ D, mob (A 0) (C 0) (cis (θ 0)) z = o.inv z := by
    intro z hzD
    rw [hA0, hC0, hθ0]
    refine mob_eq_opening_inv o fun h => ?_
    have hn : ‖z‖ < 1 := by simpa [D, Metric.mem_ball] using hzD
    have hp : ‖o.poleImage‖ = 1 := by
      rw [← hθ0]; unfold cis; exact Complex.norm_exp_ofReal_mul_I _
    rw [h, hp] at hn
    exact lt_irrefl 1 hn
  have hExit := opening_exit_norm hR hz hval hlife hWc hW0
  have htip_le : ∀ v : ℝ≥0, v ≤ o.time r → ‖o.inv (r.tip v)‖ ≤ o.R := by
    intro v hv
    rcases eq_or_lt_of_le hv with rfl | hlt
    · exact hExit.1.le
    · exact (hExit.2 v hlt).le
  -- Key step: on any `[0, t₁]` (`t₁ ≤ T`) where `Yp ∈ [ε, 2π - ε]`, we get ALL the tight bounds,
  -- including `Yp s ∈ (4ε, 2π - 4ε)`!
  have hStep : ∀ t₁ ∈ Icc 0 T,
      (∀ s ∈ Icc 0 t₁, Yp ε o.pivot w s ∈ Icc ε (2 * π - ε)) →
      IsWindow r.W t₁ θ A C u ∧
      chordDriver A C θ r.W u t₁ 0 = 0 ∧
      (∀ s ∈ Icc 0 t₁,
        QuantumZipper.fwdHull (chordDriver A C θ r.W u t₁) (u s) ⊆ Metric.closedBall (0 : ℂ) o.R ∧
        2 * u s ≤ o.R ^ 2 ∧
        6 * o.R < A s ∧
        |C s - o.z.re| ≤ o.R / 12 ∧
        |wch A C θ r.W s| ≤ 6 * o.R ∧
        Yp ε o.pivot w s ∈ Ioo (4 * ε) (2 * π - 4 * ε)) := by
    intro t₁ ht₁ hin
    have hWin : IsWindow r.W t₁ θ A C u :=
      isWindow_of_inside hWc hwc (fun _ _ => rfl) hhk hε hεπ hz_pos ht₁.1 hin
    have hWch0 : wch A C θ r.W 0 = 0 := by
      rw [wch, zc_eq_of_inside (fun _ _ => rfl) hhk le_rfl (hin 0 ⟨le_rfl, ht₁.1⟩)]
      have hZ0 : Zp ε o.pivot w 0 = Real.cot (o.pivot / 2) := by
        rw [Zp, Yp_zero hwc hε hεπ, GapPath.gDrift_of_mem ⟨by linarith [hpiv4.1], by linarith [hpiv4.2]⟩]
        ring
      rw [hA0, hC0, hZ0]
      linarith [location_zero_val o hz_pos]
    have hcd0 : chordDriver A C θ r.W u t₁ 0 = 0 := by
      rw [hWin.chordDriver_zero, hWch0]
    have hcd_cont : Continuous (chordDriver A C θ r.W u t₁) := hWin.continuous_chordDriver
    -- First show `fwdHull ⊆ closedBall 0 o.R` and `2 * u s ≤ o.R^2` and `6 * o.R < A s` for all `s ∈ [0, t₁]`
    have hHull_u_A : ∀ s ∈ Icc 0 t₁,
        QuantumZipper.fwdHull (chordDriver A C θ r.W u t₁) (u s) ⊆ Metric.closedBall (0 : ℂ) o.R ∧
        2 * u s ≤ o.R ^ 2 ∧ 6 * o.R < A s := by
      intro s hs
      set sn : ℝ≥0 := s.toNNReal with hsn_def
      have hsn_coe : (sn : ℝ) = s := Real.coe_toNNReal s hs.1
      have hsn_le_t₁ : (sn : ℝ) ≤ t₁ := hsn_coe ▸ hs.2
      have hsn_le_T : sn ≤ o.time r := NNReal.coe_le_coe.1 (hsn_coe.symm ▸ hs.2.trans ht₁.2)
      -- Show `H \ closedBall 0 o.R ⊆ H \ fwdHull (u s)` using `diskGenerated`
      have hHull_sub : QuantumZipper.fwdHull (chordDriver A C θ r.W u t₁) (u s) ⊆
          Metric.closedBall (0 : ℂ) o.R := by
        intro z hzK
        by_contra hzNot
        have hzH : z ∈ QuantumZipper.H :=
          (InteractingSLE.isHPHull_fwdHull hcd_cont (hWin.u_mem hs).1).1 hzK
        have hzOut : z ∈ QuantumZipper.H \ Metric.closedBall (0 : ℂ) o.R := ⟨hzH, hzNot⟩
        -- Map `H \ closedBall 0 o.R` into `D \ r.tip '' Icc 0 sn` via `o.f`
        have hbij := opening_full_disk o hz_pos
        have hf_cont : ContinuousOn o.f (QuantumZipper.H \ Metric.closedBall (0 : ℂ) o.R) :=
          hbij.1.continuousOn.mono diff_subset
        have hpre : IsPreconnected (o.f '' (QuantumZipper.H \ Metric.closedBall (0 : ℂ) o.R)) :=
          (isPreconnected_H_sdiff_closedBall hR).image o.f hf_cont
        have hz0_mem : o.z ∈ QuantumZipper.H \ Metric.closedBall (0 : ℂ) o.R := by
          refine ⟨hz_pos, ?_⟩
          have hn : o.R < ‖o.z‖ := lt_of_lt_of_le (by linarith) (Complex.im_le_norm o.z)
          simpa [Metric.mem_closedBall, dist_zero_right] using not_le.2 hn
        have h0_mem : (0 : ℂ) ∈ o.f '' (QuantumZipper.H \ Metric.closedBall (0 : ℂ) o.R) := by
          refine ⟨o.z, hz0_mem, ?_⟩
          unfold Opening.f; simp
        have hsub_D : o.f '' (QuantumZipper.H \ Metric.closedBall (0 : ℂ) o.R) ⊆
            D \ r.tip '' Icc 0 sn := by
          rintro _ ⟨w', ⟨hw'H, hw'B⟩, rfl⟩
          refine ⟨by simpa [points, dWin, win, D, isOpen_ball.interior_eq] using hbij.2.mapsTo hw'H, ?_⟩
          rintro ⟨v, hv, hv_eq⟩
          have hinv_eq : o.inv (r.tip v) = w' := by
            rw [hv_eq]
            exact (N28_3.opening_inv_f_inside o hz_pos hw'H).2
          have hv_le : ‖w'‖ ≤ o.R := by
            rw [← hinv_eq]
            exact htip_le v (hv.2.trans hsn_le_T)
          exact hw'B (by simpa [Metric.mem_closedBall, dist_zero_right] using hv_le)
        have hgen := hval.2 sn (by simp [hlife])
        have hcc : o.f '' (QuantumZipper.H \ Metric.closedBall (0 : ℂ) o.R) ⊆ r.dom sn := by
          change _ ⊆ radialDomain r.W sn
          rw [hgen.2.2.2.2.2]
          exact hpre.subset_connectedComponentIn h0_mem hsub_D
        have hfz_dom : o.f z ∈ r.dom sn := hcc ⟨z, hzOut, rfl⟩
        have hfz_D : o.f z ∈ D := by
          simpa [points, dWin, win, D, isOpen_ball.interior_eq] using hbij.2.mapsTo hzH
        have hnotK := (hWin.mem_radialDomain_iff hsn_le_t₁ hfz_D).1 hfz_dom
        rw [hmob0 (o.f z) hfz_D, (N28_3.opening_inv_f_inside o hz_pos hzH).2, hsn_coe] at hnotK
        exact hnotK hzK
      have hu_nonneg : 0 ≤ u s := (hWin.u_mem hs).1
      have hcap : 2 * u s ≤ o.R ^ 2 := by
        have hle := InteractingSLE.HPHull.hcap_le_rad_sq
          ⟨QuantumZipper.fwdHull (chordDriver A C θ r.W u t₁) (u s),
            InteractingSLE.isHPHull_fwdHull hcd_cont hu_nonneg⟩
          (by rwa [Complex.ofReal_zero])
        rwa [InteractingSLE.hcap_fwdHull hcd_cont hcd0 hu_nonneg] at hle
      have hA_gt : 6 * o.R < A s := by
        have hsq := Ap_sq_add_four_up_mono (A0 := o.z.im) (y0 := o.pivot) hwc hε hεπ ht₁.1 hs
        have hA_pos : 0 < A s := Ap_pos hz_pos s
        nlinarith [hsq, hcap, hz, hR, hA_pos]
      exact ⟨hHull_sub, hcap, hA_gt⟩
    refine ⟨hWin, hcd0, fun s hs => ?_⟩
    obtain ⟨hHull_sub, hcap, hA_gt⟩ := hHull_u_A s hs
    have hC_le : |C s - o.z.re| ≤ o.R / 12 := by
      rw [← hC0]
      have h1 := abs_Cp_sub_Cp_zero_le (A0 := o.z.im) hwc hε hεπ (by positivity : 0 < 6 * o.R) ht₁.1
        (fun r hr => (hHull_u_A r hr).2.2.le) hs
      have h2 : u s / (6 * o.R) ≤ o.R / 12 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [hcap, hR]
      exact h1.trans h2
    have hwch_le : |wch A C θ r.W s| ≤ 6 * o.R := by
      have h1 := InteractingSLE.Theorem14.SB.Vr.abs_le_of_fwdHull_subset hcd_cont hcd0 hR
        (hWin.u_mem hs).1 hHull_sub
      rwa [hWin.chordDriver_clock hs] at h1
    have hYp_in : Yp ε o.pivot w s ∈ Ioo (4 * ε) (2 * π - 4 * ε) := by
      have hYs := hin s hs
      have hcot_eq : Real.cot (Yp ε o.pivot w s / 2) = (wch A C θ r.W s - C s) / A s := by
        have hzc := zc_eq_of_inside (fun _ _ => rfl) hhk hs.1 hYs
        have hZ : Zp ε o.pivot w s = Real.cot (Yp ε o.pivot w s / 2) := by
          rw [Zp, GapPath.gDrift_of_mem hYs]; ring
        have hwch_def : wch A C θ r.W s = A s * zc θ r.W s + C s := rfl
        rw [hwch_def, hzc, hZ]
        have hA_ne : A s ≠ 0 := (by linarith : 0 < A s).ne'
        field_simp [hA_ne]; ring
      have hcot_le : |Real.cot (Yp ε o.pivot w s / 2)| ≤ openingBound o - 1 := by
        rw [hcot_eq, abs_div, abs_of_pos (by linarith : 0 < A s)]
        have hnum : |wch A C θ r.W s - C s| ≤ 6 * o.R + o.R / 12 + |o.z.re| := by
          have h1 : wch A C θ r.W s - C s = wch A C θ r.W s - (C s - o.z.re) - o.z.re := by ring
          rw [h1]
          calc |wch A C θ r.W s - (C s - o.z.re) - o.z.re|
              ≤ |wch A C θ r.W s - (C s - o.z.re)| + |o.z.re| := abs_sub _ _
            _ ≤ |wch A C θ r.W s| + |C s - o.z.re| + |o.z.re| := by
                  linarith [abs_sub (wch A C θ r.W s) (C s - o.z.re)]
            _ ≤ 6 * o.R + o.R / 12 + |o.z.re| := by linarith
        unfold openingBound
        rw [add_sub_cancel_right]
        calc |wch A C θ r.W s - C s| / A s
            ≤ (6 * o.R + o.R / 12 + |o.z.re|) / A s :=
              div_le_div_of_nonneg_right hnum (by linarith)
          _ ≤ (6 * o.R + o.R / 12 + |o.z.re|) / (6 * o.R) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hA_gt.le
      exact mem_Ioo_four_openingEps_of_abs_cot_le hR hz_pos
        ⟨by linarith [hYs.1], by linarith [hYs.2]⟩ hcot_le
    exact ⟨hHull_sub, hcap, hA_gt, hC_le, hwch_le, hYp_in⟩
  -- Continuity bootstrap: `Yp` cannot ever exit `[ε, 2π - ε]` on `[0, T]`!
  have hall_in : ∀ s ∈ Icc 0 T, Yp ε o.pivot w s ∈ Icc ε (2 * π - ε) := by
    by_contra hnot
    push_neg at hnot
    let Bad : Set ℝ := {s ∈ Icc 0 T | Yp ε o.pivot w s ∉ Ioo (2 * ε) (2 * π - 2 * ε)}
    have hBad_ne : Bad.Nonempty := by
      obtain ⟨s, hs, hns⟩ := hnot
      refine ⟨s, hs, fun h => ?_⟩
      exact hns ⟨by linarith [h.1], by linarith [h.2]⟩
    have hBad_closed : IsClosed Bad := by
      have heq : Bad = Icc 0 T ∩ (Yp ε o.pivot w) ⁻¹' (Ioo (2 * ε) (2 * π - 2 * ε))ᶜ := rfl
      rw [heq]
      exact hYp_cont.preimage_isClosed_of_isClosed isClosed_Icc isOpen_Ioo.isClosed_compl
    have hBad_bdd : BddBelow Bad := ⟨0, fun s hs => hs.1.1⟩
    let t₁ := sInf Bad
    have ht₁_mem : t₁ ∈ Bad := hBad_closed.csInf_mem hBad_ne hBad_bdd
    have ht₁_Icc : t₁ ∈ Icc 0 T := ht₁_mem.1
    have hprior : ∀ s ∈ Icc 0 t₁, Yp ε o.pivot w s ∈ Icc ε (2 * π - ε) := by
      intro s hs
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · -- At `t₁`, by continuity from the left (or `t₁ = 0`), `Yp t₁ ∈ [2ε, 2π - 2ε] ⊆ [ε, 2π - ε]`
        rcases eq_or_lt_of_le ht₁_Icc.1 with h0 | hpos
        · rw [← h0, Yp_zero hwc hε hεπ]
          exact ⟨by linarith [hpiv4.1], by linarith [hpiv4.2]⟩
        · have hle_nhds : 𝓝[<] t₁ ≤ 𝓝[Icc 0 T] t₁ :=
            le_inf nhdsWithin_le_nhds (le_principal_iff.2 (mem_of_superset (Ioo_mem_nhdsLT hpos)
              fun x hx => ⟨hx.1.le, hx.2.le.trans ht₁_Icc.2⟩))
          have hlim : Tendsto (Yp ε o.pivot w) (𝓝[<] t₁) (𝓝 (Yp ε o.pivot w t₁)) :=
            (hYp_cont t₁ ht₁_Icc).tendsto.mono_left hle_nhds
          have hev : ∀ᶠ x in 𝓝[<] t₁, Yp ε o.pivot w x ∈ Icc (2 * ε) (2 * π - 2 * ε) := by
            filter_upwards [Ioo_mem_nhdsLT hpos] with x hx
            have hx_not_bad : x ∉ Bad := fun hb => not_lt_of_ge (csInf_le hBad_bdd hb) hx.2
            have hx_in : Yp ε o.pivot w x ∈ Ioo (2 * ε) (2 * π - 2 * ε) := by
              by_contra hno
              exact hx_not_bad ⟨⟨hx.1.le, hx.2.le.trans ht₁_Icc.2⟩, hno⟩
            exact ⟨hx_in.1.le, hx_in.2.le⟩
          have hmem := isClosed_Icc.mem_of_tendsto hlim hev
          exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      · have hs_not_bad : s ∉ Bad := fun hb => not_lt_of_ge (csInf_le hBad_bdd hb) hlt
        have hs_in : Yp ε o.pivot w s ∈ Ioo (2 * ε) (2 * π - 2 * ε) := by
          by_contra hno
          exact hs_not_bad ⟨⟨hs.1, hs.2.trans ht₁_Icc.2⟩, hno⟩
        exact ⟨by linarith [hs_in.1], by linarith [hs_in.2]⟩
    have htight := (hStep t₁ ht₁_Icc hprior).2.2 t₁ ⟨ht₁_Icc.1, le_rfl⟩
    have h4 := htight.2.2.2.2.2
    exact ht₁_mem.2 ⟨by linarith [h4.1], by linarith [h4.2]⟩
  obtain ⟨hWin, hcd0, hall⟩ := hStep T ⟨hT0, le_rfl⟩ hall_in
  refine ⟨fun s hs => let h := (hall s hs).2.2.2.2.2; ⟨h.1.le, h.2.le⟩, hWin, hcd0, fun t ht => ?_⟩
  have htIcc : (t : ℝ) ∈ Icc 0 T := ⟨t.2, NNReal.coe_le_coe.2 ht⟩
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := hall (t : ℝ) htIcc
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Exact chart conjugation formula for `k_t(z) = fwdMap W (u t) z + W (u t)` on `[0, o.time r]`. -/
theorem opening_fwdMap_chart {o : Opening} (hR : 0 < o.R) (hz : 8 * o.R < o.z.im)
    {r : Radial} (hval : r.valid) (hlife : r.life = ⊤) (hWc : Continuous r.W)
    (hW0 : r.W 0 = o.a.w) {t : ℝ≥0} (ht : t ≤ o.time r) :
    let ε := openingEps o
    let w : ℝ → ℝ := fun s => r.W s.toNNReal
    let θ := θp (o.a.w + o.pivot) ε o.pivot w
    let A := Ap o.z.im ε o.pivot w
    let C := Cp o.z.im ε o.pivot w
    let u := up o.z.im ε o.pivot w
    let Wc := chordDriver A C θ r.W u (o.time r : ℝ)
    (∀ z ∈ QuantumZipper.H, o.f z ∈ r.dom t ↔ z ∉ QuantumZipper.fwdHull Wc (u t)) ∧
    (∀ z ∈ QuantumZipper.H \ QuantumZipper.fwdHull Wc (u t),
      QuantumZipper.fwdMap Wc (u t) z + Wc (u t) =
        mob (A t) (C t) (cis (θ t)) (r.g t (o.f z))) := by
  intro ε w θ A C u Wc
  have hz_pos : 0 < o.z.im := by linarith
  have hε : 0 < ε := openingEps_pos hz_pos
  have hεπ : ε < π := openingEps_lt_pi hz_pos
  have hwc : Continuous w := hWc.comp continuous_real_toNNReal
  have hpiv4 := pivot_mem_Icc_four_openingEps hz_pos
  obtain ⟨-, hWin, -, -⟩ := opening_chordal_window hR hz hval hlife hWc hW0
  have hbij := opening_full_disk o hz_pos
  have hA0 : A 0 = o.z.im := Ap_zero
  have hC0 : C 0 = o.z.re := by
    have hZ0 : Zp ε o.pivot w 0 = Real.cot (o.pivot / 2) := by
      rw [Zp, Yp_zero hwc hε hεπ, GapPath.gDrift_of_mem ⟨by linarith [hpiv4.1], by linarith [hpiv4.2]⟩]
      ring
    dsimp only [C]; rw [Cp_zero, hZ0]; linarith [location_zero_val o hz_pos]
  have hθ0 : cis (θ 0) = o.poleImage := by
    dsimp only [θ]; rw [θp_zero hwc hε hεπ]; exact (opening_pivot_spec o hz_pos).2
  have hmob0 : ∀ z ∈ D, mob (A 0) (C 0) (cis (θ 0)) z = o.inv z := by
    intro z hzD
    rw [hA0, hC0, hθ0]
    refine mob_eq_opening_inv o fun h => ?_
    have hn : ‖z‖ < 1 := by simpa [D, Metric.mem_ball] using hzD
    rw [h, ← hθ0] at hn
    have hnorm : ‖cis (θ 0)‖ = 1 := by unfold cis; exact Complex.norm_exp_ofReal_mul_I _
    linarith
  have hiff : ∀ z ∈ QuantumZipper.H, o.f z ∈ r.dom t ↔ z ∉ QuantumZipper.fwdHull Wc (u t) := by
    intro z hzH
    have hfzD : o.f z ∈ D := by
      simpa [points, dWin, win, D, isOpen_ball.interior_eq] using hbij.2.mapsTo hzH
    have h1 := hWin.mem_radialDomain_iff (NNReal.coe_le_coe.2 ht) hfzD
    rw [hmob0 (o.f z) hfzD, (N28_3.opening_inv_f_inside o hz_pos hzH).2] at h1
    exact h1
  refine ⟨hiff, fun z hz => ?_⟩
  have hfz_dom : o.f z ∈ r.dom t := (hiff z hz.1).2 hz.2
  have hfzD : o.f z ∈ D := by
    simpa [points, dWin, win, D, isOpen_ball.interior_eq] using hbij.2.mapsTo hz.1
  have hchart := hWin.fwdMap_chart (NNReal.coe_le_coe.2 ht) hfz_dom
  rw [hmob0 (o.f z) hfzD, (N28_3.opening_inv_f_inside o hz_pos hz.1).2] at hchart
  have hclk : Wc (u t) = wch A C θ r.W t := hWin.chordDriver_clock ⟨t.2, NNReal.coe_le_coe.2 ht⟩
  dsimp only [Radial.g]
  rw [hchart, hclk]
  ring

end IGBlueprint.Lib.N24_1
