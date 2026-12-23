import IGBlueprint.Lib.N47_2FinGen
import IGBlueprint.Lib.N35_2FinGap

/-!
# Node 47.2, no full fusion: gap systems

`Sys`: finitely many angular gaps with one noise. The distance `D` of the extreme gaps decays at the exact rate
`2 / (X Z)` of the product of the extreme gaps (`Sys.decay`), by a product formula for a singular rate (`exp_decay`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N47_2Fin

open IGBlueprint IGBlueprint.Lib.N35_2Fin

/-- **Decay with a singular rate.** -/
theorem exp_decay {D K : ℝ≥0 → ℝ} (hK : Continuous K) (hK0 : K 0 = 0) (hKm : Monotone K)
    (h : ∀ s t, s ≤ t → D t * (1 + (K t - K s)) ≤ D s) (t : ℝ≥0) : D t ≤ D 0 * Real.exp (-K t) := by
  have hKt : 0 ≤ K t := hK0 ▸ hKm (zero_le : 0 ≤ t)
  have step : ∀ N : ℕ, 0 < N → D t * (1 + K t / N) ^ N ≤ D 0 := by
    intro N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have key : ∀ i : ℕ, i ≤ N → ∃ s ≤ t, K s = i * (K t / N) ∧ D s * (1 + K t / N) ^ i ≤ D 0 := by
      intro i
      induction i with
      | zero => exact fun _ => ⟨0, zero_le, by simp [hK0], by simp⟩
      | succ i ih =>
        intro hi
        obtain ⟨s, hst, hs, hb⟩ := ih (Nat.le_of_succ_le hi)
        have h1 : ((i + 1 : ℕ) : ℝ) * (K t / N) ∈ Icc (K s) (K t) := by
          have h2 : ((i + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hi
          refine ⟨?_, ?_⟩
          · rw [hs]; push_cast
            nlinarith [div_nonneg hKt hN'.le]
          · calc ((i + 1 : ℕ) : ℝ) * (K t / N) ≤ N * (K t / N) :=
                  mul_le_mul_of_nonneg_right h2 (div_nonneg hKt hN'.le)
              _ = K t := mul_div_cancel₀ _ hN'.ne'
        obtain ⟨s', hs', he⟩ := intermediate_value_Icc hst hK.continuousOn h1
        refine ⟨s', hs'.2, he, ?_⟩
        have h3 := h s s' hs'.1
        rw [he, hs, show ((i + 1 : ℕ) : ℝ) * (K t / N) - i * (K t / N) = K t / N by push_cast; ring] at h3
        have h4 : 0 ≤ (1 + K t / N) ^ i := pow_nonneg (by linarith [div_nonneg hKt hN'.le]) _
        calc D s' * (1 + K t / N) ^ (i + 1) = D s' * (1 + K t / N) * (1 + K t / N) ^ i := by ring
          _ ≤ D s * (1 + K t / N) ^ i := mul_le_mul_of_nonneg_right h3 h4
          _ ≤ D 0 := hb
    obtain ⟨s, hst, hs, hb⟩ := key N le_rfl
    have h5 := h s t hst
    rw [hs, mul_div_cancel₀ _ hN'.ne', sub_self, add_zero, mul_one] at h5
    exact (mul_le_mul_of_nonneg_right h5 (pow_nonneg (by linarith [div_nonneg hKt hN'.le]) _)).trans hb
  have hlim : Tendsto (fun N : ℕ => D t * (1 + K t / N) ^ N) atTop (𝓝 (D t * Real.exp (K t))) :=
    (Real.tendsto_one_add_div_pow_exp (K t)).const_mul _
  have h6 := le_of_tendsto hlim (eventually_atTop.2 ⟨1, fun N hN => step N hN⟩)
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact h6

variable {ι : Type*} [Fintype ι] {ρ : ι → ℝ} {e ε η : ℝ} {m i₀ : ι} {X : ι → Angle} {B : Angle}

/-- A system of gaps with extreme labels `i₀` and `m`. -/
structure Sys (ρ : ι → ℝ) (e ε : ℝ) (m i₀ : ι) (X : ι → Angle) (B : Angle) : Prop where
  cont : ∀ i, Continuous (X i)
  mem : ∀ i t, X i t ∈ Icc 0 (2 * π)
  le : ∀ i t, X i₀ t ≤ X i t ∧ X i t ≤ X m t
  nc : ∀ i t, noCollisionTime (X i) t
  eq : ∀ i t, X i t = X i 0 + e * B t + cotInt (X i) t + ∑ j, ρ j / 2 * cotInt (X j) t
  low : ∀ t (y : ℝ), -2 + ε ≤ ∑ j, if X j t ≤ y then ρ j else 0

/-- The rate of the extreme gaps, with the last gap cut below at `η`. -/
def rate (η : ℝ) (m i₀ : ι) (X : ι → Angle) (t : ℝ≥0) : ℝ := 2 / (max (X m t) η * X i₀ t)

namespace Sys

variable (h : Sys ρ e ε m i₀ X B)
include h

theorem cot_int (i : ι) (a b : ℝ) : IntervalIntegrable (fun u : ℝ => Real.cot (X i u.toNNReal / 2)) volume a b := by
  have h1 : ∀ c : ℝ, IntervalIntegrable (fun u : ℝ => Real.cot (X i u.toNNReal / 2)) volume 0 c := fun c => by
    rcases le_total 0 c with hc | hc
    · have := GapContraction.intervalIntegrable_cot (h.cont i) (h.nc i c.toNNReal)
      rwa [Real.coe_toNNReal _ hc] at this
    · refine (intervalIntegrable_const (c := Real.cot (X i 0 / 2))).congr fun u hu => ?_
      rw [uIoc_of_ge hc] at hu
      show _ = Real.cot (X i u.toNNReal / 2)
      rw [Real.toNNReal_of_nonpos hu.2]
  exact (h1 a).symm.trans (h1 b)

theorem ae_mem (i : ι) (T : ℝ≥0) : ∀ᵐ u ∂volume.restrict (Icc 0 (T : ℝ)), X i u.toNNReal ∈ Ioo 0 (2 * π) := (h.nc i T).1

theorem rate_nonneg (hη : 0 < η) (t : ℝ≥0) : 0 ≤ rate η m i₀ X t :=
  div_nonneg zero_le_two (mul_nonneg (hη.le.trans (le_max_right _ _)) (h.mem i₀ t).1)

theorem rate_int (hη : 0 < η) (a b : ℝ) : IntervalIntegrable (fun u : ℝ => rate η m i₀ X u.toNNReal) volume a b := by
  have hc : Continuous fun u : ℝ => 2 / max (X m u.toNNReal) η :=
    continuous_const.div (((h.cont m).comp continuous_real_toNNReal).max continuous_const) fun u =>
      (hη.trans_le (le_max_right _ _)).ne'
  have h1 : ∀ c : ℝ, IntervalIntegrable (fun u : ℝ => (X i₀ u.toNNReal)⁻¹) volume 0 c := fun c => by
    rcases le_total 0 c with hc | hc
    · have := (h.nc i₀ c.toNNReal).2.1
      rwa [Real.coe_toNNReal _ hc] at this
    · refine (intervalIntegrable_const (c := (X i₀ 0)⁻¹)).congr fun u hu => ?_
      rw [uIoc_of_ge hc] at hu
      show _ = (X i₀ u.toNNReal)⁻¹
      rw [Real.toNNReal_of_nonpos hu.2]
  refine (((h1 a).symm.trans (h1 b)).continuousOn_mul hc.continuousOn).congr fun u _ => ?_
  show 2 / max (X m u.toNNReal) η * (X i₀ u.toNNReal)⁻¹ = 2 / (max (X m u.toNNReal) η * X i₀ u.toNNReal)
  rw [div_mul_eq_div_div, div_eq_mul_inv (2 / _)]

theorem diff_eq {s t : ℝ≥0} : (X m t - X i₀ t) - (X m s - X i₀ s) =
    ∫ u in (s : ℝ)..t, (Real.cot (X m u.toNNReal / 2) - Real.cot (X i₀ u.toNNReal / 2)) := by
  rw [intervalIntegral.integral_sub (h.cot_int m _ _) (h.cot_int i₀ _ _), ← cotInt_sub (h.cont m) (h.nc m),
    ← cotInt_sub (h.cont i₀) (h.nc i₀), h.eq m t, h.eq i₀ t, h.eq m s, h.eq i₀ s]
  ring

/-- **The distance of the extreme gaps** decays at the exact rate. -/
theorem decay (hη : 0 < η) (t : ℝ≥0) :
    X m t - X i₀ t ≤ 2 * π * Real.exp (-∫ u in (0 : ℝ)..t, rate η m i₀ X u.toNNReal) := by
  set K : ℝ≥0 → ℝ := fun t => ∫ u in (0 : ℝ)..t, rate η m i₀ X u.toNNReal with hKdef
  have hKs : ∀ s t : ℝ≥0, K t - K s = ∫ u in (s : ℝ)..t, rate η m i₀ X u.toNNReal := fun s t =>
    intervalIntegral.integral_interval_sub_left (h.rate_int hη _ _) (h.rate_int hη _ _)
  have hKm : Monotone K := fun s t hst => by
    have := intervalIntegral.integral_nonneg (μ := volume) (NNReal.coe_le_coe.2 hst) fun u _ => h.rate_nonneg hη u.toNNReal
    rw [← hKs] at this; linarith
  have hD : ∀ t, 0 ≤ X m t - X i₀ t := fun t => by linarith [(h.le m t).1]
  -- the differential inequality
  have hae : ∀ s t : ℝ≥0, s ≤ t → ∀ᵐ u ∂volume.restrict (Ioc (s : ℝ) t),
      Real.cot (X m u.toNNReal / 2) - Real.cot (X i₀ u.toNNReal / 2) ≤
        -(rate η m i₀ X u.toNNReal * (X m u.toNNReal - X i₀ u.toNNReal)) := fun s t _ => by
    have hsub : Ioc (s : ℝ) t ⊆ Icc 0 (t : ℝ) := fun u hu => ⟨s.2.trans hu.1.le, hu.2⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (h.ae_mem m t),
      ae_restrict_of_ae_restrict_of_subset hsub (h.ae_mem i₀ t)] with u h1 h2
    have h3 := cot_diff h2.1 (h.le m u.toNNReal).1 h1.2
    have h4 : rate η m i₀ X u.toNNReal ≤ 2 / (X m u.toNNReal * X i₀ u.toNNReal) :=
      div_le_div_of_nonneg_left zero_le_two (mul_pos h1.1 h2.1)
        (mul_le_mul_of_nonneg_right (le_max_left _ _) h2.1.le)
    have h5 := mul_le_mul_of_nonneg_right h4 (hD u.toNNReal)
    linarith
  have hant : ∀ s t : ℝ≥0, s ≤ t → X m t - X i₀ t ≤ X m s - X i₀ s := fun s t hst => by
    have h1 : ∫ u in (s : ℝ)..t, (Real.cot (X m u.toNNReal / 2) - Real.cot (X i₀ u.toNNReal / 2)) ≤
        ∫ _u in (s : ℝ)..t, (0 : ℝ) := by
      rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.2 hst), intervalIntegral.integral_of_le (NNReal.coe_le_coe.2 hst)]
      refine integral_mono_ae ((h.cot_int m _ _).sub (h.cot_int i₀ _ _)).1 (integrable_zero _ _ _) ?_
      filter_upwards [hae s t hst] with u hu
      exact hu.trans (neg_nonpos.2 (mul_nonneg (h.rate_nonneg hη _) (hD _)))
    rw [← h.diff_eq, intervalIntegral.integral_zero] at h1
    linarith
  have key : ∀ s t : ℝ≥0, s ≤ t → (X m t - X i₀ t) * (1 + (K t - K s)) ≤ X m s - X i₀ s := fun s t hst => by
    have h1 : ∫ u in (s : ℝ)..t, (Real.cot (X m u.toNNReal / 2) - Real.cot (X i₀ u.toNNReal / 2)) ≤
        ∫ u in (s : ℝ)..t, -((X m t - X i₀ t) * rate η m i₀ X u.toNNReal) := by
      rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.2 hst), intervalIntegral.integral_of_le (NNReal.coe_le_coe.2 hst)]
      refine integral_mono_ae ((h.cot_int m _ _).sub (h.cot_int i₀ _ _)).1 ((h.rate_int hη _ _).const_mul _).neg.1 ?_
      filter_upwards [hae s t hst, ae_restrict_mem measurableSet_Ioc] with u hu hum
      refine hu.trans (neg_le_neg ?_)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hant _ _ (Real.toNNReal_le_iff_le_coe.2 hum.2)) (h.rate_nonneg hη _)
    rw [← h.diff_eq, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, ← hKs] at h1
    linarith
  have hKc : Continuous K := LbHit.continuous_prim fun T _ => h.rate_int hη 0 T
  refine (exp_decay hKc (by simp [K]) hKm key t).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  linarith [(h.mem m 0).2, (h.mem i₀ 0).1]

end Sys

end IGBlueprint.Lib.N47_2Fin
