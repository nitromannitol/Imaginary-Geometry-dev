import MoT.S05M3A

/-!
# 5.M3, part C, tool 1: reflection when only the imaginary part tends to zero

`reflect`: a univalent `K` from a half-disk into the half-plane with `Im K ≤ M` and `Im K → 0` at the diameter has a continuous real extension.
The barrier is `Re ((w-t)² - 2ρi(w-t)) = X² - Y² + 2ρY`, which is `≥ 0` on the diameter and `≥ ρ²` on the half-circle of radius `ρ`; so
`Im K ≤ (4M/s) Im w`, and by Koebe's covering theorem `K'` is bounded.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint Metric
open scoped Real

namespace MoT.S05M3

open Anc

/-- The barrier. -/
theorem barrier_re (t ρ : ℝ) (w : ℂ) : (Complex.I * ((w - t) ^ 2 - 2 * ρ * Complex.I * (w - t))).im =
    (w.re - t) ^ 2 - w.im ^ 2 + 2 * ρ * w.im := by
  simp [pow_two]

theorem im_bound {K : ℂ → ℂ} {t ρ M : ℝ} (hρ : 0 < ρ) (hM : 0 ≤ M) (hd : DifferentiableOn ℂ K (points hWin ∩ ball (t : ℂ) ρ))
    (hK : ∀ w ∈ points hWin ∩ ball (t : ℂ) ρ, (K w).im ≤ M)
    (h0 : ∀ x : ℝ, (x : ℂ) ∈ ball (t : ℂ) ρ → Tendsto (fun w => (K w).im) (𝓝[points hWin] (x : ℂ)) (𝓝 0)) :
    ∀ w ∈ points hWin ∩ ball (t : ℂ) ρ, (K w).im ≤ M / ρ ^ 2 * ((w.re - t) ^ 2 - w.im ^ 2 + 2 * ρ * w.im) := by
  set U := points hWin ∩ ball (t : ℂ) ρ with hU
  have hUo : IsOpen U := hWin.isOpen.inter isOpen_ball
  set b : ℂ → ℝ := fun w => (w.re - t) ^ 2 - w.im ^ 2 + 2 * ρ * w.im with hb
  have hbc : Continuous b := by fun_prop
  have hc : 0 ≤ M / ρ ^ 2 := by positivity
  have hnorm : ∀ w : ℂ, ‖w - t‖ ^ 2 = (w.re - t) ^ 2 + w.im ^ 2 := fun w => by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hfun : (fun w => (K w).im - M / ρ ^ 2 * b w) =
      fun w => (K w - ((M / ρ ^ 2 : ℝ) : ℂ) * (Complex.I * ((w - t) ^ 2 - 2 * ρ * Complex.I * (w - t)))).im := by
    funext w
    rw [Complex.sub_im, Complex.im_ofReal_mul, barrier_re]
  have hmax : ∀ z ∈ U, (K z).im - M / ρ ^ 2 * b z ≤ 0 := by
    refine InteractingSLE.le_zero_of_harmonicOnNhd_of_subset_H (f := fun w => (K w).im - M / ρ ^ 2 * b w) hUo inter_subset_left ?_ ?_ ?_
    · intro z hz
      rw [hfun]
      have h1 : AnalyticAt ℂ K z := hd.analyticAt (hUo.mem_nhds hz)
      exact (h1.sub (by fun_prop)).harmonicAt_im
    · refine ⟨M, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      have h1 : 0 < w.im := hw.1
      have h2 : ‖w - t‖ < ρ := mem_ball_iff_norm.1 hw.2
      have h3 : w.im ≤ ρ := by
        have := (Complex.abs_im_le_norm (w - t)).trans h2.le
        simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at this
        exact (le_abs_self _).trans this
      have h4 : 0 ≤ b w := by simp only [hb]; nlinarith [sq_nonneg (w.re - t)]
      have := hK w hw
      have := mul_nonneg hc h4
      show (K w).im - M / ρ ^ 2 * b w ≤ M
      linarith
    · intro q hq hqU ε hε
      have hq1 : 0 ≤ q.im := closure_minimal (s := U) (t := {z : ℂ | 0 ≤ z.im}) (fun z hz => (show 0 < z.im from hz.1).le)
        (isClosed_le continuous_const Complex.continuous_im) hq
      have hq2 : ‖q - t‖ ≤ ρ := by
        have := closure_mono (inter_subset_right (s := points hWin)) hq
        exact mem_closedBall_iff_norm.1 (closure_ball_subset_closedBall this)
      have hbq : Tendsto (fun z => M / ρ ^ 2 * b z) (𝓝[U] q) (𝓝 (M / ρ ^ 2 * b q)) :=
        ((continuous_const.mul hbc).tendsto q).mono_left nhdsWithin_le_nhds
      by_cases hqb : q ∈ ball (t : ℂ) ρ
      · have hq0 : q.im = 0 := le_antisymm (not_lt.1 fun h => hqU ⟨h, hqb⟩) hq1
        have e : q = (q.re : ℂ) := Complex.ext (by simp) (by simp [hq0])
        have h1 := h0 q.re (e ▸ hqb)
        rw [← e] at h1
        have h2 := (h1.mono_left (nhdsWithin_mono q (inter_subset_left : U ⊆ points hWin))).sub hbq
        refine (h2.eventually_lt_const ?_).mono fun z hz => hz.le
        have : 0 ≤ b q := by simp only [hb, hq0]; nlinarith [sq_nonneg (q.re - t)]
        have := mul_nonneg hc this
        linarith
      · have h3 : ‖q - t‖ = ρ := le_antisymm hq2 (not_lt.1 fun h => hqb (mem_ball_iff_norm.2 h))
        have h4 : q.im ≤ ρ := by
          have := (Complex.abs_im_le_norm (q - t)).trans hq2
          simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at this
          exact (le_abs_self _).trans this
        have h5 : ρ ^ 2 ≤ b q := by
          have := hnorm q
          rw [h3] at this
          simp only [hb]; nlinarith
        have h6 : M ≤ M / ρ ^ 2 * b q := by
          calc M = M / ρ ^ 2 * ρ ^ 2 := by field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_left h5 hc
        filter_upwards [hbq.eventually_const_lt (show M - ε < M / ρ ^ 2 * b q by linarith), self_mem_nhdsWithin] with z hz hzU
        have := hK z hzU
        linarith
  intro w hw
  have := hmax w hw
  linarith

section
variable {K : ℂ → ℂ} {a s M : ℝ} (hs : 0 < s) (hM : 0 ≤ M) (hd : DifferentiableOn ℂ K (points hWin ∩ ball (a : ℂ) s))
  (hi : InjOn K (points hWin ∩ ball (a : ℂ) s)) (hH : MapsTo K (points hWin ∩ ball (a : ℂ) s) (points hWin))
  (hK : ∀ w ∈ points hWin ∩ ball (a : ℂ) s, (K w).im ≤ M)
  (h0 : ∀ x : ℝ, (x : ℂ) ∈ ball (a : ℂ) s → Tendsto (fun w => (K w).im) (𝓝[points hWin] (x : ℂ)) (𝓝 0))
include hs hM hd hi hH hK h0

theorem deriv_bound {w : ℂ} (hw : w ∈ points hWin ∩ ball (a : ℂ) (s / 2)) : ‖deriv K w‖ ≤ 192 * M / s := by
  have hy : 0 < w.im := hw.1
  have hwa : ‖w - a‖ < s / 2 := mem_ball_iff_norm.1 hw.2
  have h1 : |w.re - a| < s / 2 := by simpa using (Complex.abs_re_le_norm (w - a)).trans_lt hwa
  have h2 : w.im < s / 2 := by simpa using (le_abs_self _).trans_lt ((Complex.abs_im_le_norm (w - a)).trans_lt hwa)
  have hsub : ball ((w.re : ℝ) : ℂ) (s / 2) ⊆ ball (a : ℂ) s := ball_subset_ball' (by
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; linarith)
  have hwt : w ∈ ball ((w.re : ℝ) : ℂ) (s / 2) := by
    rw [mem_ball_iff_norm]
    have : w - (w.re : ℂ) = (w.im : ℂ) * Complex.I := by apply Complex.ext <;> simp
    rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hy.le]
    exact h2
  have h3 := im_bound (half_pos hs) hM (hd.mono (inter_subset_inter_right _ hsub)) (fun w hw => hK w ⟨hw.1, hsub hw.2⟩)
    (fun x hx => h0 x (hsub hx)) w ⟨hy, hwt⟩
  have hb : ball w w.im ⊆ points hWin ∩ ball (a : ℂ) s := fun z hz => by
    have h4 : ‖z - w‖ < w.im := mem_ball_iff_norm.1 hz
    refine ⟨?_, mem_ball_iff_norm.2 ?_⟩
    · have := (Complex.abs_im_le_norm (z - w)).trans_lt h4
      rw [Complex.sub_im] at this
      show 0 < z.im
      linarith [(abs_lt.1 this).1]
    · calc ‖z - a‖ = ‖(z - w) + (w - a)‖ := by ring_nf
        _ ≤ ‖z - w‖ + ‖w - a‖ := norm_add_le _ _
        _ < s := by linarith
  have h5 := QuantumZipper.CA.Koebe.ball_subset_image_koebe (hd.mono hb) (hi.mono hb)
  have h6 := InteractingSLE.le_im_of_ball_subset_H (hH (hb (mem_ball_self hy)))
    (h5.trans (by rintro _ ⟨z, hz, rfl⟩; exact hH (hb hz)))
  rw [QuantumZipper.CA.Koebe.koebeCovConst] at h6
  have h7 : M / (s / 2) ^ 2 * ((w.re - w.re) ^ 2 - w.im ^ 2 + 2 * (s / 2) * w.im) ≤ 4 * M / s * w.im := by
    have e : 4 * M / s * w.im = M / (s / 2) ^ 2 * (2 * (s / 2) * w.im) := by field_simp; ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith [sq_nonneg w.im]
  have h8 : w.im * ‖deriv K w‖ ≤ w.im * (192 * M / s) := by
    have := h6.trans (h3.trans h7)
    have e : w.im * (192 * M / s) = 48 * (4 * M / s * w.im) := by ring
    rw [e]; linarith
  exact le_of_mul_le_mul_left h8 hy

/-- **Reflection when only the imaginary part tends to zero.** -/
theorem reflect : InteractingSLE.R16.IsRealBoundaryConformal (extendFrom (points hWin) K) a (s / 2) ∧
    (∀ z ∈ points hWin ∩ ball (a : ℂ) (s / 2), extendFrom (points hWin) K z = K z) ∧
    ∀ z ∈ ball (a : ℂ) (s / 2), 0 ≤ z.im → Tendsto K (𝓝[points hWin] z) (𝓝 (extendFrom (points hWin) K z)) := by
  set S := points hWin ∩ ball (a : ℂ) (s / 2) with hS
  have hSU : S ⊆ points hWin ∩ ball (a : ℂ) s := inter_subset_inter_right _ (ball_subset_ball (by linarith))
  have hSo : IsOpen S := hWin.isOpen.inter isOpen_ball
  have hcv : Convex ℝ S := (convex_halfSpace_im_gt 0).inter (convex_ball _ _)
  have hC : 0 ≤ 192 * M / s := by positivity
  have hl : LipschitzOnWith (Real.toNNReal (192 * M / s)) K S :=
    hcv.lipschitzOnWith_of_nnnorm_deriv_le (fun u hu => (hd.mono hSU).differentiableAt (hSo.mem_nhds hu)) fun u hu => by
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hC]
      exact deriv_bound hs hM hd hi hH hK h0 hu
  have hlim : ∀ z ∈ ball (a : ℂ) (s / 2), 0 ≤ z.im → Tendsto K (𝓝[points hWin] z) (𝓝 (extendFrom (points hWin) K z)) := by
    intro z hz hz0
    have : (𝓝[points hWin] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (mem_cl hz0)
    have h1 : 𝓝[points hWin] z ≤ 𝓟 S := le_principal_iff.2 (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hz)))
    exact tendsto_extendFrom (cauchy_map_iff_exists_tendsto.1 ((cauchy_nhds.mono nhdsWithin_le_nhds).map_of_le hl.uniformContinuousOn h1))
  have hext : ∀ z ∈ S, extendFrom (points hWin) K z = K z := fun z hz =>
    extendFrom_eq (subset_closure hz.1) (((hd.mono hSU).differentiableAt (hSo.mem_nhds hz)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds)
  refine ⟨⟨(hd.mono hSU).congr hext, cont_lim (fun z hz => hz.1) fun z hz => hlim z hz.2 hz.1, fun z hz hz0 => ?_, fun z hz => ?_, fun z hz w hw h => ?_⟩,
    hext, hlim⟩
  · have : (𝓝[points hWin] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (mem_cl hz0.ge)
    have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hz0])
    have h1 := h0 z.re (e ▸ ball_subset_ball (by linarith) hz)
    rw [← e] at h1
    exact tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp (hlim z hz hz0.ge)) h1
  · rw [hext z hz]; exact hH (hSU hz)
  · rw [hext z hz, hext w hw] at h; exact hi (hSU hz) (hSU hw) h

end

end MoT.S05M3
