import IGBlueprint.Lib.N43_5FinWnd
import IGBlueprint.Lib.N11_4RgaKoe

/-!
# Node 78.1, `GrowStep`: logarithmic growth of a function which is Lipschitz in the scale of the boundary

`Scl Ω C F`: on every ball of radius `r` whose double lies in `Ω`, the function `F` is Lipschitz with constant `C / r`. Read in any univalent map
`H → Ω`, such a function changes by at most `C` between two points of `H` at a small distance in the scale of the height (`scl_step`, by Koebe),
so it grows at most like a logarithm at the real line (`scl_bound`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open QuantumZipper.CA.Koebe

namespace IGBlueprint.Lib.N78_Myi

open IGBlueprint IGBlueprint.Lib

/-- Lipschitz in the scale of the boundary of `Ω`. -/
def Scl (Ω : Set ℂ) (C : ℝ) (F : ℂ → ℝ) : Prop :=
  ∀ (z : ℂ) (r : ℝ), 0 < r → ball z (2 * r) ⊆ Ω → ∀ y ∈ ball z r, ∀ y' ∈ ball z r, |F y - F y'| ≤ C / r * ‖y - y'‖

theorem Scl.mono {Ω Ω' : Set ℂ} {C : ℝ} {F : ℂ → ℝ} (h : Scl Ω C F) (hs : Ω' ⊆ Ω) : Scl Ω' C F :=
  fun z r hr hb => h z r hr (hb.trans hs)

/-- The size of a step, in the scale of the height. -/
def stp : ℝ := 1 / (192 * 2 ^ koebeDistExp + 2)

theorem stp_pos : 0 < stp := by
  have : (0 : ℝ) < 2 ^ koebeDistExp := Real.rpow_pos_of_pos two_pos _
  unfold stp; positivity

theorem stp_le : stp ≤ 1 / 2 := by
  have : (0 : ℝ) < 2 ^ koebeDistExp := Real.rpow_pos_of_pos two_pos _
  unfold stp; exact one_div_le_one_div_of_le two_pos (by linarith)

theorem stp_mul : 192 * 2 ^ koebeDistExp * stp < 1 := by
  have : (0 : ℝ) < 2 ^ koebeDistExp := Real.rpow_pos_of_pos two_pos _
  unfold stp; rw [mul_one_div, div_lt_one (by positivity)]; linarith

/-- **One step.** -/
theorem scl_step {Ω : Set ℂ} {C : ℝ} {F : ℂ → ℝ} (hC : 0 ≤ C) (hF : Scl Ω C F) {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f H) (hi : InjOn f H)
    (hm : MapsTo f H Ω) {z w : ℂ} (hz : z ∈ H) (hw : ‖w - z‖ ≤ stp * z.im) : |F (f w) - F (f z)| ≤ C := by
  have hz' : 0 < z.im := hz
  have hE : (0 : ℝ) < 2 ^ koebeDistExp := Real.rpow_pos_of_pos two_pos _
  have hw2 : ‖w - z‖ ≤ z.im / 2 := hw.trans (by nlinarith [stp_le])
  have hsub : closedBall z (z.im / 2) ⊆ {z : ℂ | 0 < z.im} := fun v hv => by
    have h1 := (abs_le.1 ((abs_im_le_norm (v - z)).trans (mem_closedBall_iff_norm.1 hv))).1
    rw [sub_im] at h1
    show 0 < v.im
    linarith
  have h1 : ‖f w - f z‖ ≤ 2 ^ koebeDistExp * ‖deriv f z‖ * ‖w - z‖ := by
    refine (convex_closedBall z (z.im / 2)).norm_image_sub_le_of_norm_deriv_le (fun v hv => ?_)
      (fun v hv => (deriv_ratio_le hd hi hz' (mem_closedBall.1 hv)).1) (mem_closedBall_self (by linarith)) (mem_closedBall_iff_norm.2 hw2)
    exact hd.differentiableAt ((isOpen_lt continuous_const continuous_im).mem_nhds (hsub hv))
  rcases (norm_nonneg (deriv f z)).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero, zero_mul] at h1
    have : f w = f z := sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm h1 (norm_nonneg _)))
    rw [this, sub_self, abs_zero]; exact hC
  have h2 := infDist_compl_image_ge hd hi hz'
  rw [koebeCovConst] at h2
  set r : ℝ := z.im * ‖deriv f z‖ / 96 with hr
  have hr0 : 0 < r := by positivity
  have hb : ball (f z) (2 * r) ⊆ Ω := fun v hv => by
    by_contra hv'
    have h3 : v ∈ (f '' {z : ℂ | 0 < z.im})ᶜ := fun ⟨u, hu, e⟩ => hv' (e ▸ hm hu)
    have h4 := infDist_le_dist_of_mem (x := f z) h3
    rw [mem_ball, dist_comm] at hv
    have : 2 * r = 1 / 48 * z.im * ‖deriv f z‖ := by rw [hr]; ring
    linarith
  have h5 : ‖f w - f z‖ < r := by
    refine h1.trans_lt ?_
    calc 2 ^ koebeDistExp * ‖deriv f z‖ * ‖w - z‖ ≤ 2 ^ koebeDistExp * ‖deriv f z‖ * (stp * z.im) := by gcongr
      _ = (192 * 2 ^ koebeDistExp * stp) * (z.im * ‖deriv f z‖) / 192 := by ring
      _ ≤ 1 * (z.im * ‖deriv f z‖) / 192 := by gcongr; exact stp_mul.le
      _ < r := by rw [hr]; have : 0 < z.im * ‖deriv f z‖ := by positivity
                  linarith
  refine (hF (f z) r hr0 hb _ (mem_ball_iff_norm.2 h5) _ (mem_ball_self hr0)).trans ?_
  calc C / r * ‖f w - f z‖ ≤ C / r * r := by gcongr
    _ = C := by field_simp

/-- **The chain**: a function with bounded steps grows at most like a logarithm. -/
theorem chain_bound {G : ℂ → ℝ} {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (h : ∀ z ∈ H, ∀ w : ℂ, ‖w - z‖ ≤ δ * z.im → |G w - G z| ≤ C) (r : ℝ) : chartBound G r := by
  intro u hu
  set K : Set ℂ := Icc (-u) u ×ℂ Icc 1 (max u 2) with hK
  have hKc : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ z ∈ K, |G z| ≤ M := by
    refine hKc.induction_on (p := fun S => ∃ M : ℝ, ∀ z ∈ S, |G z| ≤ M) ⟨0, fun z hz => hz.elim⟩
      (fun S T hST ⟨M, hM⟩ => ⟨M, fun z hz => hM z (hST hz)⟩)
      (fun S T ⟨M, hM⟩ ⟨M', hM'⟩ => ⟨max M M', fun z hz => hz.elim (fun a => (hM z a).trans (le_max_left _ _)) fun a => (hM' z a).trans (le_max_right _ _)⟩)
      fun z hz => ?_
    have hz1 : (1 : ℝ) ≤ z.im := hz.2.1
    refine ⟨ball z (δ * z.im), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (by positivity)), C + |G z|, fun w hw => ?_⟩
    have h1 := h z (show 0 < z.im by linarith) w (mem_ball_iff_norm.1 hw).le
    have h2 := abs_add_le (G w - G z) (G z)
    rw [sub_add_cancel] at h2; linarith
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ((0 : ℝ) + (1 : ℝ) * I) (by
    rw [hK, mem_reProdIm]
    have := hu.1
    simp only [ofReal_zero, ofReal_one, one_mul, zero_add, I_re, I_im, mem_Icc]
    exact ⟨⟨by linarith, this.le⟩, le_rfl, one_le_two.trans (le_max_right _ _)⟩))
  set y : ℝ := 1 + δ with hy
  have hy1 : 1 < y := by linarith
  have hlog : 0 < Real.log y := Real.log_pos hy1
  have up : ∀ (n : ℕ) {z : ℂ}, z ∈ H → |G ((z.re : ℂ) + ((z.im * y ^ n : ℝ) : ℂ) * I) - G z| ≤ n * C := by
    intro n z hz
    have hz' : 0 < z.im := hz
    induction n with
    | zero => rw [pow_zero, mul_one, re_add_im, sub_self, abs_zero]; simp
    | succ n ih =>
      have hp : 0 < z.im * y ^ n := by positivity
      have e1 : ((z.re : ℂ) + ((z.im * y ^ n : ℝ) : ℂ) * I).im = z.im * y ^ n := by
        simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add]
      have hq : (z.re : ℂ) + ((z.im * y ^ n : ℝ) : ℂ) * I ∈ H := show 0 < Complex.im _ by rw [e1]; exact hp
      have h1 := h ((z.re : ℂ) + ((z.im * y ^ n : ℝ) : ℂ) * I) hq
        ((z.re : ℂ) + ((z.im * y ^ (n + 1) : ℝ) : ℂ) * I) (by
          have e : (z.re : ℂ) + ((z.im * y ^ (n + 1) : ℝ) : ℂ) * I - ((z.re : ℂ) + ((z.im * y ^ n : ℝ) : ℂ) * I) =
              ((δ * (z.im * y ^ n) : ℝ) : ℂ) * I := by rw [hy]; push_cast; ring
          rw [e, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (by positivity), e1])
      have h2 := abs_sub_le (G ((z.re : ℂ) + ((z.im * y ^ (n + 1) : ℝ) : ℂ) * I)) (G ((z.re : ℂ) + ((z.im * y ^ n : ℝ) : ℂ) * I)) (G z)
      push_cast at h1 h2 ih ⊢
      linarith
  refine ⟨M + C + C / Real.log y + 1, by positivity, fun z hz => ?_⟩
  obtain ⟨hz0, hzu⟩ := hz
  have hz' : 0 < z.im := hz0
  rw [mem_ball_zero_iff] at hzu
  have hre : z.re ∈ Icc (-u) u := abs_le.1 ((abs_re_le_norm z).trans hzu.le)
  have him : z.im ≤ u := (le_abs_self _).trans ((abs_im_le_norm z).trans hzu.le)
  set L : ℝ := max 0 (-Real.log z.im) with hL
  have hL0 : 0 ≤ L := le_max_left _ _
  have hCl : 0 ≤ C / Real.log y := by positivity
  rcases le_or_gt 1 z.im with h1 | h1
  · have := hM z ⟨hre, h1, him.trans (le_max_left _ _)⟩
    nlinarith [mul_nonneg (add_nonneg (add_nonneg hM0 hC) hCl) hL0]
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near (one_le_inv₀ hz' |>.2 h1.le) hy1
  have a1 : (1 : ℝ) < z.im * y ^ (n + 1) := by
    have := mul_lt_mul_of_pos_left hn' hz'
    rwa [mul_inv_cancel₀ hz'.ne'] at this
  have a2 : z.im * y ^ (n + 1) ≤ 2 := by
    have := mul_le_mul_of_nonneg_left hn hz'.le
    rw [mul_inv_cancel₀ hz'.ne'] at this
    rw [pow_succ, ← mul_assoc]
    nlinarith
  have a3 : (n : ℝ) ≤ L / Real.log y := by
    rw [le_div_iff₀ hlog, ← Real.log_pow]
    refine (Real.log_le_log (by positivity) hn).trans ?_
    rw [Real.log_inv]; exact le_max_right _ _
  have a4 := up (n + 1) hz0
  have a5 := hM ((z.re : ℂ) + ((z.im * y ^ (n + 1) : ℝ) : ℂ) * I) (by
    rw [hK, mem_reProdIm]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero, add_im, mul_im, zero_add]
    exact ⟨hre, a1.le, a2.trans (le_max_right _ _)⟩)
  have a6 := abs_sub_abs_le_abs_sub (G z) (G ((z.re : ℂ) + ((z.im * y ^ (n + 1) : ℝ) : ℂ) * I))
  rw [abs_sub_comm] at a6
  have a7 : (n : ℝ) * C ≤ C / Real.log y * L := by
    calc (n : ℝ) * C ≤ L / Real.log y * C := by gcongr
      _ = _ := by ring
  have a8 : ((n + 1 : ℕ) : ℝ) * C = n * C + C := by push_cast; ring
  rw [a8] at a4
  have a9 : 0 ≤ (M + C + 1) * L := by positivity
  have a10 : (M + C + C / Real.log y + 1) * (1 + L) = M + C + C / Real.log y + 1 + (M + C + 1) * L + C / Real.log y * L := by ring
  rw [a10]
  linarith

/-- **Growth**: read in a univalent map from the half plane, a function which is Lipschitz in the scale of the boundary grows like a logarithm. -/
theorem scl_bound {Ω : Set ℂ} {C : ℝ} {F : ℂ → ℝ} (hC : 0 ≤ C) (hF : Scl Ω C F) {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f H) (hi : InjOn f H)
    (hm : MapsTo f H Ω) (r : ℝ) : chartBound (fun z => F (f z)) r :=
  chain_bound hC stp_pos stp_le (fun _ hz _ hw => scl_step hC hF hd hi hm hz hw) r

end IGBlueprint.Lib.N78_Myi
