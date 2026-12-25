import MoT.S03A2MB
import MoT.S03F1
import IGBlueprint.Lib.N31_1FinN2En

/-!
# A thin strip about the real line does not count

`strip_small`: let a field satisfy the uniform estimate `C A R^{3/2}` for bumps of size `R` and height `A`. Read on tests of bounded height and
Lipschitz constant `L j`, with support in `|im| ≤ 2/j`, it tends to `0`. The test is cut in the real direction by differences of the smooth step,
which have a telescoping sum; this gives about `2 M j` bumps of size `4/j`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped Real

namespace MoT.Weld.EvenField

open MoT.Anc MoT.S03A3

local notation "σ" => Real.smoothTransition

theorem step_lip : ∃ T : ℝ, 0 ≤ T ∧ ∀ s t : ℝ, |σ s - σ t| ≤ T * |s - t| := by
  obtain ⟨T, hT, h⟩ := IGBlueprint.Lib.N31_1Fin.exists_step_bound
  refine ⟨T, hT, fun s t => ?_⟩
  have := convex_univ.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := Real.smoothTransition) (C := T)
    (fun x _ => (Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) x) (fun x _ => (h x).1) (mem_univ t) (mem_univ s)
  simpa [Real.norm_eq_abs] using this

/-- One tooth of the partition. -/
def tooth (a : ℝ) : ℝ := σ a - σ (a - 1)

theorem tooth_abs (a : ℝ) : |tooth a| ≤ 1 := by
  have h1 := Real.smoothTransition.nonneg a
  have h2 := Real.smoothTransition.le_one a
  have h3 := Real.smoothTransition.nonneg (a - 1)
  have h4 := Real.smoothTransition.le_one (a - 1)
  exact abs_le.2 ⟨by unfold tooth; linarith, by unfold tooth; linarith⟩

theorem tooth_zero {a : ℝ} (h : 1 < |a - 1|) : tooth a = 0 := by
  unfold tooth
  rcases lt_abs.1 h with h | h
  · rw [Real.smoothTransition.one_of_one_le (by linarith), Real.smoothTransition.one_of_one_le (by linarith), sub_self]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]

theorem tooth_sum {t : ℝ} {N : ℕ} (h1 : 1 ≤ t + N) (h2 : t ≤ N) : ∑ i ∈ Finset.range (2 * N), tooth (t + N - i) = 1 := by
  have e : ∀ i : ℕ, tooth (t + N - i) = (fun i : ℕ => σ (t + N - i)) i - (fun i : ℕ => σ (t + N - i)) (i + 1) := fun i => by
    simp only [tooth, Nat.cast_add, Nat.cast_one]; congr 2; ring
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_range_sub']
  simp only [Nat.cast_zero, sub_zero, Nat.cast_mul, Nat.cast_ofNat]
  rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

theorem tooth_smooth (j N i : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun w : ℂ => tooth (j * w.re + N - i) := by
  have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun w : ℂ => j * w.re + N - i :=
    ((contDiff_const.mul Complex.reCLM.contDiff).add contDiff_const).sub contDiff_const
  exact (Real.smoothTransition.contDiff.comp h).sub (Real.smoothTransition.contDiff.comp (h.sub contDiff_const))

/-- One piece is a bump of size `4/j`. -/
theorem piece_bump {f : ℂ → ℝ} {B L T : ℝ} (hB : ∀ w, |f w| ≤ B) (hL : 0 ≤ L) (hT0 : 0 ≤ T) (hT : ∀ s t : ℝ, |σ s - σ t| ≤ T * |s - t|)
    {j : ℝ} (hj : 0 < j) (hl : ∀ w w', |f w - f w'| ≤ L * j * ‖w - w'‖) (h0 : ∀ w : ℂ, 2 < j * |w.im| → f w = 0) (N i : ℝ) :
    IsBump (((i + 1 - N) / j : ℝ) : ℂ) (4 / j) (4 * (L + 2 * B * T) + B) fun w => f w * tooth (j * w.re + N - i) := by
  have hBn : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  refine ⟨fun w hw => ?_, fun w => ?_, fun w w' => ?_⟩
  · by_cases h1 : 2 < j * |w.im|
    · rw [h0 w h1, zero_mul]
    · rw [tooth_zero, mul_zero]
      by_contra h2
      push Not at h1 h2
      have h3 := Complex.norm_le_abs_re_add_abs_im (w - (((i + 1 - N) / j : ℝ) : ℂ))
      rw [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero] at h3
      have h4 : j * |w.re - (i + 1 - N) / j| = |j * w.re + N - i - 1| := by
        rw [← abs_of_pos hj, ← abs_mul, abs_of_pos hj]; congr 1; field_simp; ring
      rw [div_lt_iff₀' hj] at hw
      have := mul_le_mul_of_nonneg_left h3 hj.le
      rw [mul_add, h4] at this
      linarith
  · rw [abs_mul]
    have : |f w| * |tooth (j * w.re + N - i)| ≤ B * 1 := mul_le_mul (hB w) (tooth_abs _) (abs_nonneg _) hBn
    have h2 : 0 ≤ L + 2 * B * T := by positivity
    linarith
  · have hre : |w.re - w'.re| ≤ ‖w - w'‖ := by simpa using Complex.abs_re_le_norm (w - w')
    have h1 : |tooth (j * w.re + N - i) - tooth (j * w'.re + N - i)| ≤ 2 * T * (j * ‖w - w'‖) := by
      have e : tooth (j * w.re + N - i) - tooth (j * w'.re + N - i) = (σ (j * w.re + N - i) - σ (j * w'.re + N - i)) -
        (σ (j * w.re + N - i - 1) - σ (j * w'.re + N - i - 1)) := by unfold tooth; ring
      have a1 := hT (j * w.re + N - i) (j * w'.re + N - i)
      have a2 := hT (j * w.re + N - i - 1) (j * w'.re + N - i - 1)
      rw [show j * w.re + N - i - (j * w'.re + N - i) = j * (w.re - w'.re) by ring, abs_mul, abs_of_pos hj] at a1
      rw [show j * w.re + N - i - 1 - (j * w'.re + N - i - 1) = j * (w.re - w'.re) by ring, abs_mul, abs_of_pos hj] at a2
      have a3 : T * (j * |w.re - w'.re|) ≤ T * (j * ‖w - w'‖) := by gcongr
      rw [e]
      refine (abs_sub _ _).trans ?_
      linarith
    have e : f w * tooth (j * w.re + N - i) - f w' * tooth (j * w'.re + N - i) =
      (f w - f w') * tooth (j * w.re + N - i) + f w' * (tooth (j * w.re + N - i) - tooth (j * w'.re + N - i)) := by ring
    rw [e]
    have b1 : |(f w - f w') * tooth (j * w.re + N - i)| ≤ L * j * ‖w - w'‖ * 1 := by
      rw [abs_mul]; exact mul_le_mul (hl w w') (tooth_abs _) (abs_nonneg _) (by positivity)
    have b2 : |f w' * (tooth (j * w.re + N - i) - tooth (j * w'.re + N - i))| ≤ B * (2 * T * (j * ‖w - w'‖)) := by
      rw [abs_mul]; exact mul_le_mul (hB w') h1 (abs_nonneg _) hBn
    have b3 : (4 * (L + 2 * B * T) + B) / (4 / j) * ‖w - w'‖ = (L + 2 * B * T) * j * ‖w - w'‖ + B * j * ‖w - w'‖ / 4 := by
      field_simp
    have b4 : 0 ≤ B * j * ‖w - w'‖ / 4 := by positivity
    rw [b3]
    refine (abs_add_le _ _).trans ?_
    linarith

/-- **Tests on a thin strip about the real line do not count.** -/
theorem strip_small {x : ℂ} {r : ℝ} {E : Fld (ballW x r)} (H : UnifTest (ballW x r) E) {y : ℂ} {ρ : ℝ}
    (hρ : Metric.closedBall y ρ ⊆ Metric.ball x r) {B L : ℝ} (hL : 0 ≤ L) {ψ : ℕ → Test (ballW x r)} (hB : ∀ j w, |ψ j w| ≤ B)
    (hl : ∀ j : ℕ, 1 ≤ j → ∀ w w', |ψ j w - ψ j w'| ≤ L * j * ‖w - w'‖) (h0 : ∀ (j : ℕ) (w : ℂ), 2 < (j : ℝ) * |w.im| → ψ j w = 0)
    (hs : ∀ j w, w ∉ Metric.closedBall y ρ → ψ j w = 0) : Tendsto (fun j => E (ψ j)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hT⟩ := H
  obtain ⟨T, hT0, hσ⟩ := step_lip
  obtain ⟨δ, hδ, hδb⟩ := (isCompact_closedBall y ρ).exists_cthickening_subset_open Metric.isOpen_ball hρ
  obtain ⟨M, hM⟩ := exists_nat_ge (‖y‖ + ρ + 1)
  have hBn : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
  set A : ℝ := 4 * (L + 2 * B * T) + B with hA
  have hA0 : 0 ≤ A := by positivity
  have key : ∀ᶠ j : ℕ in atTop, |E (ψ j)| ≤ 8 * M * C * A * √(4 / j) := by
    filter_upwards [eventually_ge_atTop 1, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (12 / δ)] with j hj hjδ
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have h12 : 12 / (j : ℝ) ≤ δ := by rw [div_le_iff₀ hj0]; rwa [div_le_iff₀' hδ] at hjδ
    set N : ℕ := j * M with hN
    -- the pieces
    let P : ℕ → Test (ballW x r) := fun i => ⟨fun w => ψ j w * tooth (j * w.re + N - i), (ψ j).contDiff.mul (tooth_smooth _ _ _),
      (ψ j).hasCompactSupport.mul_right, (tsupport_mul_subset_left).trans (ψ j).tsupport_subset⟩
    have hP : ∀ i w, P i w = ψ j w * tooth (j * w.re + N - i) := fun _ _ => rfl
    have hsum : ψ j = ∑ i ∈ Finset.range (2 * N), P i := by
      ext w
      have e1 : (∑ i ∈ Finset.range (2 * N), P i) w = ∑ i ∈ Finset.range (2 * N), P i w := by
        induction Finset.range (2 * N) using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
      rw [e1]
      simp only [hP]
      rw [← Finset.mul_sum]
      by_cases hw : w ∈ Metric.closedBall y ρ
      · have h1 : ‖w‖ ≤ M - 1 := by
          have h2 := mem_closedBall_iff_norm.1 hw
          have h3 := norm_le_norm_add_norm_sub' w y
          linarith
        have h2 := abs_le.1 ((Complex.abs_re_le_norm w).trans h1)
        rw [tooth_sum, mul_one]
        · rw [hN]; push_cast; nlinarith
        · rw [hN]; push_cast; nlinarith
      · rw [hs j w hw, zero_mul]
    have hone : ∀ i, |E (P i)| ≤ C * A * (4 / j) ^ (3 / 2 : ℝ) := fun i => by
      by_cases hz : ∀ w, P i w = 0
      · have : P i = 0 := by ext w; exact hz w
        rw [this, map_zero, abs_zero]; positivity
      push Not at hz
      obtain ⟨v, hv⟩ := hz
      have hbump : IsBump ((((i : ℝ) + 1 - N) / j : ℝ) : ℂ) (4 / j) A (P i) :=
        piece_bump (hB j) hL hT0 hσ hj0 (hl j hj) (h0 j) N i
      refine hT (P i) _ (4 / j) A (by positivity) (fun z hz => hδb ?_) hbump
      have hvK : v ∈ Metric.closedBall y ρ := by
        by_contra h; exact hv (by rw [hP, hs j v h, zero_mul])
      have hvc := not_lt.1 fun h => hv (hbump.supp v h)
      refine Metric.mem_cthickening_of_dist_le z v δ _ hvK (le_trans ?_ h12)
      have h1 := dist_triangle_right z v ((((i : ℝ) + 1 - N) / j : ℝ) : ℂ)
      have h2 := Metric.mem_ball.1 hz
      rw [dist_eq_norm v] at h1
      have h3 : 2 * (4 / (j : ℝ)) + 4 / j = 12 / j := by ring
      linarith
    rw [hsum, map_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hone i).trans_eq ?_)
    have h4 : (0 : ℝ) < 4 / j := by positivity
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add h4, Real.rpow_one,
      ← Real.sqrt_eq_rpow, hN]
    push_cast
    field_simp
    ring
  have hlim : Tendsto (fun j : ℕ => 8 * M * C * A * √(4 / (j : ℝ))) atTop (𝓝 0) := by
    have h1 := (Real.continuous_sqrt.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ))
    simpa using h1.const_mul (8 * M * C * A)
  exact squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using key) hlim

end MoT.Weld.EvenField
