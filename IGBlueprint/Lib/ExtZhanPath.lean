import IGBlueprint.Lib.ExtZhanTame

/-! # Pathwise derivative bounds of the rate in the positions -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtZhan

variable {W : ℝ → ℝ} {ι : Type} [Fintype ι]

theorem norm_iteratedFDeriv_coord {φ : ℝ → ℝ} {n : ℕ} (hφ : ContDiffOn ℝ n φ (Ioi 0)) (i : ι)
    {x : ι → ℝ} (hx : 0 < x i) :
    ‖iteratedFDeriv ℝ n (fun y : ι → ℝ => φ (y i)) x‖ ≤ |iteratedDeriv n φ (x i)| := by
  let p : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hS : IsOpen (p ⁻¹' Ioi 0) := isOpen_Ioi.preimage p.continuous
  have h1 := p.iteratedFDerivWithin_comp_right hφ isOpen_Ioi.uniqueDiffOn hS.uniqueDiffOn
    (x := x) hx (i := n) le_rfl
  rw [iteratedFDerivWithin_of_isOpen n hS hx, iteratedFDerivWithin_of_isOpen n isOpen_Ioi hx] at h1
  change ‖iteratedFDeriv ℝ n (φ ∘ p) x‖ ≤ _
  rw [h1]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  rw [Finset.prod_const]
  refine pow_le_one₀ (norm_nonneg _) ?_
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
    rw [one_mul]; exact norm_le_pi_norm y i

/-- `1 / X` is smooth in the starting point. -/
theorem Alive.contDiffOn_q (h : Alive W) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    ContDiffOn ℝ n (q W t) (Ioi 0) := by
  have hd : ∀ (j : ℕ) (y : ℝ), 0 < y →
      HasDerivAt (iteratedDeriv j (q W t)) (iteratedDeriv (j + 1) (q W t) y) y := fun j y hy => by
    obtain ⟨A, hA, hAc⟩ := h.exists_ctl hy t
    exact (h.q_deriv hy hA hAc ⟨ht, le_rfl⟩ j).2
  rw [contDiffOn_nat_iff_continuousOn_differentiableOn_deriv isOpen_Ioi.uniqueDiffOn]
  have he : ∀ j : ℕ, EqOn (iteratedDerivWithin j (q W t) (Ioi 0)) (iteratedDeriv j (q W t)) (Ioi 0) :=
    fun j => iteratedDerivWithin_of_isOpen isOpen_Ioi
  refine ⟨fun j _ => ?_, fun j _ => ?_⟩
  · refine ContinuousOn.congr (fun y hy => ?_) (he j)
    exact (hd j y hy).continuousAt.continuousWithinAt
  · refine DifferentiableOn.congr (fun y hy => ?_) (he j)
    exact (hd j y hy).differentiableAt.differentiableWithinAt

/-- The constants of the derivative bounds. -/
def cq (n : ℕ) : ℝ := 4 * n.factorial * 16 ^ n

theorem cq_pos (n : ℕ) : 0 < cq n := by unfold cq; positivity

/-- Bound for the derivatives of the difference `1/X_i - 1/X_j`. -/
theorem Alive.diff_bound (h : Alive W) {x : ι → ℝ} {u v S A : ℝ} (hu : 0 < u) (huv : u < v)
    (hxu : ∀ i, u ≤ x i) (hxv : ∀ i, x i ≤ v) {t : ℝ} (ht : 0 ≤ t) (hA0 : 0 < A)
    (hA : ∀ i, Ctl W (x i) t A) (hS : D W v t / X W u t ≤ S) (n : ℕ) (i j : ι) :
    ‖iteratedFDeriv ℝ n (fun y : ι → ℝ => q W t (y i) - q W t (y j)) x‖ ≤
      2 * cq n * ((v - u) * S * (1 / X W u t)) * ((1 + (v - u) * A) / (v - u)) ^ n := by
  have hd : 0 < v - u := by linarith
  have hx : ∀ i, 0 < x i := fun i => hu.trans_le (hxu i)
  have hXu := h.X_pos hu ht
  have hv := hu.trans huv
  have hXv := h.X_pos hv ht
  have hS0 : 0 ≤ S := (div_pos D_pos hXu).le.trans hS
  have hsm : ∀ k : ι, ContDiffAt ℝ n (fun y : ι → ℝ => q W t (y k)) x := fun k =>
    ContDiffAt.comp (g := q W t) (f := fun y : ι → ℝ => y k) x
      ((h.contDiffOn_q ht n).contDiffAt (Ioi_mem_nhds (hx k))) (contDiff_apply ℝ ℝ k).contDiffAt
  have hB : 0 ≤ (v - u) * S * (1 / X W u t) := by positivity
  rcases n with _ | n
  · -- order zero
    simp only [pow_zero, mul_one, norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    have hab : ∀ k, 1 / X W v t ≤ q W t (x k) ∧ q W t (x k) ≤ 1 / X W u t := fun k =>
      ⟨one_div_le_one_div_of_le (h.X_pos (hx k) ht) (h.X_le (hx k) (hxv k) ht),
        one_div_le_one_div_of_le hXu (h.X_le hu (hxu k) ht)⟩
    have h1 : |q W t (x i) - q W t (x j)| ≤ 1 / X W u t - 1 / X W v t :=
      abs_sub_le_iff.2 ⟨by linarith [(hab i).2, (hab j).1], by linarith [(hab j).2, (hab i).1]⟩
    have h2 : 1 / X W u t - 1 / X W v t ≤ (v - u) * S * (1 / X W u t) := by
      have e1 : 1 / X W u t - 1 / X W v t = (X W v t - X W u t) / X W v t * (1 / X W u t) := by
        field_simp
      rw [e1]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have e2 : X W v t - X W u t ≤ (v - u) * D W v t := by
        rw [h.X_sub hu hv ht]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) hd.le
        refine intervalIntegral.integral_mono_on ht
          (intervalIntegrable_of_Ici (h.contOn_div hv 2 2) le_rfl ht)
          (intervalIntegrable_of_Ici (h.contOn_div_mul hv hu 2) le_rfl ht) fun s hs => ?_
        have a1 := h.X_pos hu hs.1
        have a2 := h.X_le hu huv.le hs.1
        have a3 := h.X_pos hv hs.1
        rw [pow_two]
        gcongr
      calc (X W v t - X W u t) / X W v t ≤ (v - u) * D W v t / X W u t := by
            have a2 := h.X_le hu huv.le ht
            have := (D_pos (W := W) (x := v) (t := t)).le
            gcongr
        _ = (v - u) * (D W v t / X W u t) := by ring
        _ ≤ (v - u) * S := mul_le_mul_of_nonneg_left hS hd.le
    have h3 : (1 : ℝ) ≤ 2 * cq 0 := by norm_num [cq]
    exact h1.trans (h2.trans (le_mul_of_one_le_left hB h3))
  · have hk : ∀ k, ‖iteratedFDeriv ℝ (n + 1) (fun y : ι → ℝ => q W t (y k)) x‖ ≤
        cq (n + 1) * ((v - u) * S * (1 / X W u t)) * ((1 + (v - u) * A) / (v - u)) ^ (n + 1) := by
      intro k
      refine (norm_iteratedFDeriv_coord (h.contDiffOn_q ht (n + 1)) k (hx k)).trans ?_
      refine (h.q_deriv (hx k) hA0 (hA k) ⟨ht, le_rfl⟩ n).1.trans ?_
      have a1 : D W (x k) t / X W (x k) t ^ 2 ≤ S * (1 / X W u t) := by
        have b1 := h.X_pos (hx k) ht
        have b2 := h.X_le hu (hxu k) ht
        have b3 := h.D_mono (hx k) (hxv k) ht
        calc D W (x k) t / X W (x k) t ^ 2 ≤ D W v t / X W u t ^ 2 := by
              have := (D_pos (W := W) (x := v) (t := t)).le
              gcongr
          _ = D W v t / X W u t * (1 / X W u t) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right hS (by positivity)
      have a2 : (16 * A) ^ n ≤ 16 ^ (n + 1) * ((v - u) * ((1 + (v - u) * A) / (v - u)) ^ (n + 1)) := by
        have b1 : A ≤ (1 + (v - u) * A) / (v - u) := by
          rw [le_div_iff₀ hd]; linarith
        have b2 : 1 ≤ (v - u) * ((1 + (v - u) * A) / (v - u)) := by
          rw [mul_div_cancel₀ _ hd.ne']
          have : 0 ≤ (v - u) * A := by positivity
          linarith
        calc (16 * A) ^ n = 16 ^ n * A ^ n := mul_pow _ _ _
          _ ≤ 16 ^ (n + 1) * ((1 + (v - u) * A) / (v - u)) ^ n := by
              gcongr
              · norm_num
              · omega
          _ ≤ 16 ^ (n + 1) * (((v - u) * ((1 + (v - u) * A) / (v - u))) *
              ((1 + (v - u) * A) / (v - u)) ^ n) := by
              refine mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) b2) (by positivity)
          _ = _ := by rw [pow_succ ((1 + (v - u) * A) / (v - u)) n]; ring
      calc ((n + 1).factorial : ℝ) * (4 * (D W (x k) t / X W (x k) t ^ 2)) * (16 * A) ^ n
          ≤ ((n + 1).factorial : ℝ) * (4 * (S * (1 / X W u t))) *
            (16 ^ (n + 1) * ((v - u) * ((1 + (v - u) * A) / (v - u)) ^ (n + 1))) := by gcongr
        _ = _ := by unfold cq; ring
    have e : (fun y : ι → ℝ => q W t (y i) - q W t (y j)) =
        (fun y : ι → ℝ => q W t (y i)) - fun y : ι → ℝ => q W t (y j) := rfl
    rw [e, iteratedFDeriv_sub_apply (hsm i) (hsm j)]
    refine (norm_sub_le _ _).trans ((add_le_add (hk i) (hk j)).trans (le_of_eq (by ring)))

end IGBlueprint.Lib.ExtZhan
