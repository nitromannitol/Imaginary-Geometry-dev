import MoT.S03A1BF

/-!
# A5, part F: covariances of the averages at two different scales

For two averages of the same profile `φ` around `t`, `u` at the scales `e^{-s'} ≤ e^{-s}` the covariance is
`(1+σ) · min (s, log 1/|t-u|) + O(1)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S03A5

open MoT.S03A1B MoT.S03F1

variable {φ ψ : ℂ → ℝ} {B σ : ℝ}

theorem atScale_atScale (φ : ℂ → ℝ) (x : ℂ) (s s' : ℝ) : atScale (atScale φ 0 (s' - s)) x s = atScale φ x s' := by
  funext w
  unfold atScale
  have e : Real.exp s' = Real.exp (s' - s) * Real.exp s := by rw [← Real.exp_add]; congr 1; ring
  rw [e]; push_cast; rw [sub_zero]; ring_nf

/-- A profile made finer is a profile. -/
theorem fine (h : Dns φ) {r : ℝ} (hr : 0 ≤ r) : Dns (atScale φ 0 r) := by
  have he := Real.exp_pos r
  have h1 : 1 ≤ Real.exp r := Real.one_le_exp hr
  refine ⟨?_, fun z => mul_nonneg (by positivity) (h.nonneg _), ?_, fun z hz => ?_⟩
  · unfold atScale; exact continuous_const.mul (h.cont.comp (by fun_prop))
  · have := integral_atScale φ 0 r fun _ => 1
    simpa [h.mass] using this
  · have h2 : φ ((Real.exp r : ℂ) * (z - 0)) ≠ 0 := fun h0 => hz (by unfold atScale; rw [h0, mul_zero])
    have h3 := h.supp _ h2
    rw [sub_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg he.le] at h3
    nlinarith [norm_nonneg z]

/-- The cut logarithm: `log |v|` for `|v| ≥ 40`, `0` else. -/
theorem lam_all (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (hψ : Dns ψ) (pφ : Prof B φ) (v : ℂ) :
    |Lam ψ φ v + σ * Lam ψ (fun z => φ (star z)) v - (1 + σ) * max 0 (Real.log ‖v‖)| ≤ 2 * B + 80 := by
  have pφ' : Prof B fun z => φ (star z) := by
    refine ⟨pφ.toDns.star, fun x hx => ?_⟩
    have := pφ.pot (star x) (by rwa [norm_star])
    rw [← integral_star fun w => |Real.log ‖star x - w‖| * φ w] at this
    refine le_of_eq_of_le (integral_congr_ae (ae_of_all _ fun w => ?_)) this
    simp only [norm_star_sub]
  have hB : 0 ≤ B := (abs_nonneg _).trans (lam_near hψ pφ (v := 0) (by simp))
  have key : ∀ x y l : ℝ, ∀ e, |x - l| ≤ e → |y - l| ≤ e → |x + σ * y - (1 + σ) * l| ≤ 2 * e := fun x y l e hx hy => by
    have he : 0 ≤ e := (abs_nonneg _).trans hx
    rw [show x + σ * y - (1 + σ) * l = (x - l) + σ * (y - l) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg h0]
    nlinarith [mul_le_mul_of_nonneg_left hy h0]
  rcases le_total ‖v‖ 40 with hv | hv
  · have hl : |max 0 (Real.log ‖v‖)| ≤ 39 := by
      rw [abs_of_nonneg (le_max_left _ _)]
      refine max_le (by norm_num) ?_
      rcases (norm_nonneg v).eq_or_lt with h | h
      · rw [← h, Real.log_zero]; norm_num
      · exact (Real.log_le_sub_one_of_pos h).trans (by linarith)
    have b1 := lam_near hψ pφ (v := v) (by linarith)
    have b2 := lam_near hψ pφ' (v := v) (by linarith)
    refine (key _ _ _ (B + 39) ((abs_sub _ _).trans (by linarith)) ((abs_sub _ _).trans (by linarith))).trans (by linarith)
  · have hl : max 0 (Real.log ‖v‖) = Real.log ‖v‖ := max_eq_right (Real.log_nonneg (by linarith))
    have h40 : 40 / ‖v‖ ≤ 1 := (div_le_one (by linarith)).2 hv
    rw [hl]
    refine (key _ _ _ 1 ((lam_far hψ pφ.toDns hv).trans h40) ((lam_far hψ pφ'.toDns hv).trans h40)).trans (by linarith)

/-- **Two scales.** `s ≤ s'`: the finer average is the first one. -/
theorem pair_two (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (pφ : Prof B φ) {f : ℂ → ℂ → ℝ} (hf : Measurable fun p : ℂ × ℂ => f p.1 p.2) {t u : ℂ}
    (hu : σ = 0 ∨ star u = u) {s s' e : ℝ} (hs : s ≤ s')
    (hc : ∀ z w, ‖z - t‖ ≤ 10 * Real.exp (-s') → ‖w - u‖ ≤ 10 * Real.exp (-s) → atScale φ t s' z ≠ 0 → atScale φ u s w ≠ 0 → |f z w| ≤ e) :
    t ≠ u ∧ |pair (lk σ f) (atScale φ t s') (atScale φ u s) - (1 + σ) * (s - max 0 (s + Real.log ‖t - u‖))| ≤ 2 * B + 80 + e ∨ t = u ∧
      |pair (lk σ f) (atScale φ t s') (atScale φ u s) - (1 + σ) * s| ≤ 2 * B + 80 + e := by
  have hψ := fine pφ.toDns (sub_nonneg.2 hs)
  have he := Real.exp_pos (-s)
  have hid : ∀ x z : ℂ, (Real.exp s : ℂ) * (x + Real.exp (-s) • z - x) = z := fun x z => by
    rw [add_sub_cancel_left, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    simp
  have key := pair_prof (σ := σ) hψ pφ.toDns hf hu (t := t) (s := s) (c := 0) (e := e) fun z w hz hw => by
    rw [sub_zero]
    have n1 : atScale φ t s' (t + Real.exp (-s) • z) ≠ 0 := by
      rw [← atScale_atScale φ t s s']
      show Real.exp s ^ 2 * atScale φ 0 (s' - s) ((Real.exp s : ℂ) * (t + Real.exp (-s) • z - t)) ≠ 0
      rw [hid]; exact mul_ne_zero (by positivity) hz
    have n2 : atScale φ u s (u + Real.exp (-s) • w) ≠ 0 := by
      show Real.exp s ^ 2 * φ ((Real.exp s : ℂ) * (u + Real.exp (-s) • w - u)) ≠ 0
      rw [hid]; exact mul_ne_zero (by positivity) hw
    refine hc _ _ ?_ ?_ n1 n2
    · have h3 : φ ((Real.exp (s' - s) : ℂ) * (z - 0)) ≠ 0 := fun h0 => hz (by unfold atScale; rw [h0, mul_zero])
      have h4 := pφ.supp _ h3
      rw [sub_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h4
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg he.le]
      have e5 : Real.exp (-s) = Real.exp (-s') * Real.exp (s' - s) := by rw [← Real.exp_add]; congr 1; ring
      rw [e5, mul_assoc]
      nlinarith [Real.exp_pos (-s')]
    · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg he.le]
      nlinarith [pφ.supp w hw]
  rw [atScale_atScale, add_zero] at key
  have h2 := lam_all h0 h1 hψ pφ (Real.exp s • (t - u))
  set L := Lam (atScale φ 0 (s' - s)) φ (Real.exp s • (t - u))
  set L' := Lam (atScale φ 0 (s' - s)) (fun z => φ (star z)) (Real.exp s • (t - u))
  set Q := pair (lk σ f) (atScale φ t s') (atScale φ u s)
  have fin : ∀ l, max 0 (Real.log ‖Real.exp s • (t - u)‖) = l → |Q - (1 + σ) * (s - l)| ≤ 2 * B + 80 + e := fun l hl => by
    rw [hl] at h2
    rw [show Q - (1 + σ) * (s - l) = (Q - ((1 + σ) * s - L - σ * L')) - (L + σ * L' - (1 + σ) * l) by ring]
    exact (abs_sub _ _).trans (by linarith)
  by_cases htu : t = u
  · exact Or.inr ⟨htu, by simpa using fin 0 (by simp [htu])⟩
  · refine Or.inl ⟨htu, fin _ ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos s).le, Real.log_mul (Real.exp_pos s).ne'
      (norm_ne_zero_iff.2 (sub_ne_zero.2 htu)), Real.log_exp]

/-- Consequences in the form of `LF`. -/
theorem pair_up (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (pφ : Prof B φ) {f : ℂ → ℂ → ℝ} (hf : Measurable fun p : ℂ × ℂ => f p.1 p.2) {t u : ℂ}
    (hu : σ = 0 ∨ star u = u) {s s' e : ℝ} (hs : s ≤ s')
    (hc : ∀ z w, ‖z - t‖ ≤ 10 * Real.exp (-s') → ‖w - u‖ ≤ 10 * Real.exp (-s) → atScale φ t s' z ≠ 0 → atScale φ u s w ≠ 0 → |f z w| ≤ e) :
    (∀ ρ, s ≤ ρ ∨ Real.exp (-ρ) / 2 ≤ ‖t - u‖ → pair (lk σ f) (atScale φ t s') (atScale φ u s) ≤ (1 + σ) * ρ + (2 * B + 82 + e)) ∧
    ∀ ρ, ρ ≤ s → ‖t - u‖ ≤ Real.exp (-ρ) → (1 + σ) * ρ - (2 * B + 82 + e) ≤ pair (lk σ f) (atScale φ t s') (atScale φ u s) := by
  have hσ : 0 ≤ 1 + σ := by linarith
  have hl2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  rcases pair_two h0 h1 pφ hf hu hs hc with ⟨hne, h⟩ | ⟨htu, h⟩
  · have h' := abs_le.1 h
    refine ⟨fun ρ hρ => ?_, fun ρ hρ hd => ?_⟩
    · have : s - max 0 (s + Real.log ‖t - u‖) ≤ ρ + 1 := by
        rcases hρ with h2 | h2
        · linarith [le_max_left 0 (s + Real.log ‖t - u‖)]
        · have h3 := Real.log_le_log (by positivity) h2
          rw [Real.log_div (Real.exp_pos _).ne' two_ne_zero, Real.log_exp] at h3
          linarith [le_max_right 0 (s + Real.log ‖t - u‖)]
      nlinarith [mul_le_mul_of_nonneg_left this hσ]
    · have : ρ ≤ s - max 0 (s + Real.log ‖t - u‖) := by
        rw [le_sub_comm]
        refine max_le (by linarith) ?_
        have h4 := Real.log_le_log (norm_pos_iff.2 (sub_ne_zero.2 hne)) hd
        rw [Real.log_exp] at h4; linarith
      nlinarith [mul_le_mul_of_nonneg_left this hσ]
  · have h' := abs_le.1 h
    refine ⟨fun ρ hρ => ?_, fun ρ hρ hd => ?_⟩
    · have : s ≤ ρ := by
        rcases hρ with h2 | h2
        · exact h2
        · rw [htu, sub_self, norm_zero] at h2
          linarith [Real.exp_pos (-ρ)]
      nlinarith [mul_le_mul_of_nonneg_left this hσ]
    · nlinarith [mul_le_mul_of_nonneg_left hρ hσ]

end MoT.S03A5
