import IGBlueprint.Lib.LbHitB

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal

/-! # The exponential bound for the gap to stay on one side

`measure_stay_le`: `P(G, s (X - b₂) < 0 on [0, T]) ≤ A e^{-θ T}`. -/

namespace IGBlueprint.Lib.LbHit

open InteractingSLE IGBlueprint.Lib.LbGen

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓗 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {κ m e x : ℝ} {X B : ℝ≥0 → Ω → ℝ} {G : Set Ω}

namespace LbHyp

variable (h : LbHyp 𝓗 P κ m e x X B G)
include h

/-- The bound at a fixed localization level `n`. -/
theorem measure_stay_n_le [IsProbabilityMeasure P] (he : e ≠ 0) {s b2 : ℝ}
    (hs : s = 1 ∨ s = -1) (hb2 : b2 ∈ Ioo 0 (2 * π)) (hxs : s * (x - b2) ≤ 0) (T : ℝ≥0)
    (n : ℕ) :
    P {ω | ω ∈ G ∧ ∀ t ≤ T, s * (X t ω - b2) < 0 ∧ |B t ω| < n ∧ Ic X t ω < n} ≤
      ENNReal.ofReal (lyA κ m e s b2 * Real.exp (-(lyθ κ m e s b2 * T))) := by
  set lam := lyLam κ m e s b2
  set A := lyA κ m e s b2
  set θ := lyθ κ m e s b2
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hM := h.martingale_ML (κ := κ) (m := m) hxs hn T θ lam A
  have hint := hM.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ T) MeasurableSet.univ
  simp only [setIntegral_univ] at hint
  have e0 : (fun ω => ML κ m e x X B G s b2 n T θ lam A 0 ω) =
      fun _ => A - Real.exp (lam * s * x) := funext fun ω => h.ML_zero s b2 n T θ lam A ω
  rw [e0, integral_const, probReal_univ, one_smul] at hint
  set g := ML κ m e x X B G s b2 n T θ lam A T with hg
  have hlow := fun ω => h.exp_le_ML he hs hb2 hxs hn T ω
  have hg0 : ∀ ω, 0 ≤ g ω := fun ω => le_trans (Real.exp_pos _).le (hlow ω)
  have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hg0) (hM.integrable T)
    (Real.exp (θ * T))
  rw [← hint] at hmk
  have hA : A - Real.exp (lam * s * x) ≤ A := by linarith [Real.exp_pos (lam * s * x)]
  have hsub : {ω | ω ∈ G ∧ ∀ t ≤ T, s * (X t ω - b2) < 0 ∧ |B t ω| < n ∧ Ic X t ω < n} ⊆
      {ω | Real.exp (θ * T) ≤ g ω} := by
    rintro ω ⟨hω, hall⟩
    have hσ : sigL X B G s b2 n T ω = T := by
      simp only [sigL, hω, if_true]
      rw [hittingBtwn, if_neg]
      rintro ⟨j, hj, hjs⟩
      obtain ⟨h1, h2, h3⟩ := hall j hj.2
      simp only [phiL, hω, if_true, mem_Ici, le_max_iff] at hjs
      rcases hjs with h4 | h4 | h4 <;> linarith
    have := hlow ω
    rw [hσ] at this
    exact this
  have hreal : P.real {ω | ω ∈ G ∧ ∀ t ≤ T, s * (X t ω - b2) < 0 ∧ |B t ω| < n ∧
      Ic X t ω < n} ≤ A * Real.exp (-(θ * T)) := by
    have h1 := measureReal_mono hsub (measure_ne_top P _)
    have he := Real.exp_pos (θ * T)
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ he]
    nlinarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- **The exponential bound for the gap to stay on one side of `b₂`.** -/
theorem measure_stay_le [IsProbabilityMeasure P] (he : e ≠ 0) {s b2 : ℝ}
    (hs : s = 1 ∨ s = -1) (hb2 : b2 ∈ Ioo 0 (2 * π)) (hxs : s * (x - b2) ≤ 0) (T : ℝ≥0) :
    P {ω | ω ∈ G ∧ ∀ t ≤ T, s * (X t ω - b2) < 0} ≤
      ENNReal.ofReal (lyA κ m e s b2 * Real.exp (-(lyθ κ m e s b2 * T))) := by
  set W : ℕ → Set Ω := fun n =>
    {ω | ω ∈ G ∧ ∀ t ≤ T, s * (X t ω - b2) < 0 ∧ |B t ω| < n ∧ Ic X t ω < n} with hW
  have hmono : Monotone W := by
    intro n n' hnn' ω ⟨hω, hall⟩
    refine ⟨hω, fun t ht => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hall t ht
    have : (n : ℝ) ≤ n' := Nat.cast_le.2 hnn'
    exact ⟨h1, by linarith, by linarith⟩
  have hsub : {ω | ω ∈ G ∧ ∀ t ≤ T, s * (X t ω - b2) < 0} ⊆ ⋃ n, W n := by
    rintro ω ⟨hω, hall⟩
    obtain ⟨R, hR⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
      (h.hBc ω).continuousOn
    obtain ⟨n, hn⟩ := exists_nat_gt (max R (Ic X T ω))
    refine mem_iUnion.2 ⟨n, hω, fun t ht => ⟨hall t ht, ?_, ?_⟩⟩
    · have := hR t ⟨zero_le, ht⟩
      rw [Real.norm_eq_abs] at this
      linarith [le_max_left R (Ic X T ω)]
    · have hIc : Ic X t ω ≤ Ic X T ω := by
        refine intervalIntegral.integral_mono_interval le_rfl t.coe_nonneg
          (NNReal.coe_le_coe.2 ht) (ae_of_all _ fun u => abs_nonneg _)
          (h.intervalIntegrable_cot hω T T.coe_nonneg).abs
      linarith [le_max_right R (Ic X T ω)]
  have hlim := tendsto_measure_iUnion_atTop (μ := P) hmono
  refine (measure_mono hsub).trans (le_of_tendsto' hlim fun n => ?_)
  exact h.measure_stay_n_le he hs hb2 hxs T n

end LbHyp

end IGBlueprint.Lib.LbHit
