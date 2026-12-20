import IGBlueprint.Lib.N21_1Pair
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N21_1Pair

/-- A uniform bound for the initial costs of every equal subdivision of a
line segment between positive-width starts. The constant depends on the
larger width only. This is the integrable singularity behind the entrance
comparison when one endpoint may be arbitrarily close to zero. -/
theorem mesh_inverse_width_bound {s₀ s₁ α : ℝ} (hs₀ : 0 < s₀) (hs₁ : 0 < s₁)
    (hα : 0 < α) (hα₁ : α < 1) {N : ℕ} (hN : 0 < N) :
    (∑ j ∈ Finset.range N,
      let θ := ((j : ℝ) + 1/2) / (N : ℝ)
      (1 / (N : ℝ)) * (((1-θ)*s₀+θ*s₁)^(-α))) ≤
      (max s₀ s₁ / 2)^(-α) * (2 / (1-α)) := by
  let a (j : ℕ) := (j : ℝ) / (N : ℝ)
  let θ (j : ℕ) := ((j : ℝ)+1/2)/(N : ℝ)
  let S (j : ℕ) := (1-θ j)*s₀+θ j*s₁
  let m := max s₀ s₁
  let K := (m/2)^(-α)
  let f (v : ℝ) := v^(-α)+(1-v)^(-α)
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hm : 0 < m := hs₀.trans_le (le_max_left _ _)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have ha0 : a 0 = 0 := by simp [a]
  have haN : a N = 1 := by simp [a, hNr.ne']
  have hamono : Monotone a := fun i j hij => div_le_div_of_nonneg_right (Nat.cast_le.2 hij) hNr.le
  have ha (j : ℕ) (hj : j < N) : Icc (a j) (a (j+1)) ⊆ Icc 0 1 := by
    apply Icc_subset_Icc
    · dsimp [a]; positivity
    · rw [← haN]
      exact hamono (Nat.succ_le_of_lt hj)
  have ht (j : ℕ) (hj : j < N) : 0 < θ j ∧ θ j < 1 := by
    have hjr : (j : ℝ) < N := by exact_mod_cast hj
    have hjr' : (j : ℝ)+1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt hj
    refine ⟨by dsimp [θ]; positivity, (div_lt_one hNr).2 (by linarith)⟩
  have hf₁ : IntervalIntegrable (fun v : ℝ => v^(-α)) volume 0 1 := intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hf₂ : IntervalIntegrable (fun v : ℝ => (1-v)^(-α)) volume 0 1 := by
    simpa only [sub_zero,sub_self] using (hf₁.comp_sub_left 1).symm
  have hf : IntervalIntegrable f volume 0 1 := hf₁.add hf₂
  have hFint (j : ℕ) (hj : j < N) : IntervalIntegrable (fun v => K*f v) volume (a j) (a (j+1)) :=
    ((hf.const_mul K).mono_set (by rw [uIcc_of_le (hamono (Nat.le_succ _)), uIcc_of_le zero_le_one]; exact ha j hj))
  have hF (j : ℕ) (hj : j < N) :
      (1/(N:ℝ))*(S j)^(-α) ≤ ∫ v in a j..a (j+1), K*f v := by
    have hθ := ht j hj
    have hS : 0 < S j := add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.2 hθ.2.le) hs₀.le) (mul_pos hθ.1 hs₁)
    have hlen : a (j+1)-a j = 1/(N:ℝ) := by simp [a,Nat.cast_add]; ring
    have heq : (∫ v in a j..a (j+1), (S j)^(-α)) = (1/(N:ℝ))*(S j)^(-α) := by
      rw [intervalIntegral.integral_const, hlen, smul_eq_mul]
    rw [← heq]
    apply intervalIntegral.integral_mono_ae_restrict (hamono (Nat.le_succ _)) intervalIntegrable_const (hFint j hj)
    have hneq0 : ∀ᵐ v : ℝ ∂volume, v ≠ 0 := by rw [ae_iff]; simp
    have hneq1 : ∀ᵐ v : ℝ ∂volume, v ≠ 1 := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hneq0, ae_restrict_of_ae hneq1] with v hv hn0 hn1
    have hv' := ha j hj hv
    have hv0 : 0 < v := lt_of_le_of_ne hv'.1 (Ne.symm hn0)
    have hv1 : v < 1 := lt_of_le_of_ne hv'.2 hn1
    have hmidR : v/2 ≤ θ j := by
      have hh : v ≤ ((j : ℝ)+1)/(N:ℝ) := by simpa [a,Nat.cast_add] using hv.2
      dsimp [θ]
      have hh' := (le_div_iff₀ hNr).1 hh
      apply (le_div_iff₀ hNr).2
      have hj0 : 0 ≤ (j : ℝ) := by positivity
      nlinarith
    have hmidL : (1-v)/2 ≤ 1-θ j := by
      have hh := hv.1
      change (j : ℝ)/(N:ℝ) ≤ v at hh
      have hh' := (div_le_iff₀ hNr).1 hh
      have hj' : (j : ℝ)+1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt hj
      dsimp [θ]
      have heq : 1 - ((j : ℝ)+1/2)/(N:ℝ) = ((N:ℝ)-(j:ℝ)-1/2)/(N:ℝ) := by field_simp; ring
      rw [heq]
      apply (le_div_iff₀ hNr).2
      nlinarith
    rcases le_total s₀ s₁ with h | h
    · have hK' : K = (s₁/2)^(-α) := by dsimp [K,m]; rw [max_eq_right h]
      have hS' : s₁/2*v ≤ S j := by
        dsimp [S]
        have h1 := mul_le_mul_of_nonneg_left hmidR hs₁.le
        have hn : 0 ≤ (1-θ j)*s₀ := mul_nonneg (by linarith [hθ.2]) hs₀.le
        nlinarith
      have hp := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < s₁/2*v) hS' (neg_nonpos.2 hα.le)
      rw [Real.mul_rpow (by positivity : 0 ≤ s₁/2) hv0.le, ← hK'] at hp
      exact hp.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity : 0 ≤ (1-v)^(-α))) hK)
    · have hK' : K = (s₀/2)^(-α) := by dsimp [K,m]; rw [max_eq_left h]
      have hS' : s₀/2*(1-v) ≤ S j := by
        dsimp [S]
        have h1 := mul_le_mul_of_nonneg_left hmidL hs₀.le
        have hn : 0 ≤ θ j*s₁ := mul_nonneg hθ.1.le hs₁.le
        nlinarith
      have hp := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < s₀/2*(1-v)) hS' (neg_nonpos.2 hα.le)
      rw [Real.mul_rpow (by positivity : 0 ≤ s₀/2) (sub_nonneg.2 hv1.le), ← hK'] at hp
      exact hp.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity : 0 ≤ v^(-α))) hK)
  have hsum : (∑ j ∈ Finset.range N, (1/(N:ℝ))*(S j)^(-α)) ≤
      ∑ j ∈ Finset.range N, ∫ v in a j..a (j+1), K*f v :=
    Finset.sum_le_sum fun j hj => hF j (Finset.mem_range.1 hj)
  rw [intervalIntegral.sum_integral_adjacent_intervals (fun k hk => hFint k hk),ha0,haN,
    intervalIntegral.integral_const_mul] at hsum
  have hi₁ : (∫ v in (0 : ℝ)..1, v^(-α)) = 1/(1-α) := by
    rw [integral_rpow (Or.inl (by linarith)),Real.one_rpow,Real.zero_rpow (by linarith),sub_zero]
    ring
  have hi₂ : (∫ v in (0 : ℝ)..1, (1-v)^(-α)) = 1/(1-α) := by
    rw [intervalIntegral.integral_comp_sub_left (f := fun v : ℝ => v^(-α)) 1,sub_zero,sub_self]
    exact hi₁
  have hi : (∫ v in (0 : ℝ)..1, f v) = 2/(1-α) := by
    unfold f
    rw [intervalIntegral.integral_add hf₁ hf₂,hi₁,hi₂]
    ring
  rw [hi] at hsum
  exact hsum

end IGBlueprint.Lib.N21_1Pair
