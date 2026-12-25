import IGBlueprint.Lib.P17ManySwallow
import IGBlueprint.Lib.P17ManyStep

/-!
# The estimate with many force points: the proof

The martingale of `expect_line`, stopped when the force points below `y` have met the driver and `y` is near, has mean `y ^ p`;
on the event `hitBand` it is at least `(y - x) ^ (- a)` times a constant (`exists_swallow`, `exists_lower`), once the bounds are large.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.BoundaryPoint.Many

open MeasureTheory Set
open InteractingSLE InteractingSLE.MartChar.RealFlow
open scoped NNReal ENNReal

theorem manyGood_mono {nR : ℕ} {xR : Fin nR → ℝ} {y x c c' : ℝ} {n n' N : ℕ} {w : ℝ≥0 → ℝ} {vR : Fin nR → ℝ≥0 → ℝ} {b : ℝ≥0 → ℝ}
    {ζ : ℝ≥0∞} (hc : c' ≤ c) (hn : n ≤ n') (h : ManyGood xR y x c n N w vR b ζ) : ManyGood xR y x c' n' N w vR b ζ := by
  obtain ⟨τ, Z, h1, h2, h3, h4, h5⟩ := h
  have hn' : (n : ℝ) ≤ n' := by exact_mod_cast hn
  exact ⟨τ, Z, h1, h2, fun r hr => hc.trans_lt (h3 r hr), fun r hr => ⟨(h4 r hr).1.trans_le hn', (h4 r hr).2.1.trans_le hn',
    (h4 r hr).2.2.trans_le hn'⟩, h5⟩

theorem manyEstimate : ManyEstimateStmt := by
  intro κ y nL nR xL xR ρL ρR hκ hy h1 h2 hord Ω _ P _ 𝓕 W VL VR B ζ hB hW hVL hVR hpath N
  obtain ⟨K, hK⟩ := exists_lower xL xR ρL ρR hκ hy h1 h2 hord (N + 1) (Nat.le_add_left 1 N)
  refine ⟨Real.exp K * y ^ powerY κ (∑ i with xR i ≤ y, ρR i), fun x hx hnear => ?_⟩
  have hyx : 0 < y - x := sub_pos.2 hx.2
  let E : ℕ → Set Ω := fun m =>
    {ω | ManyGood xR y x (1 / ((m : ℝ) + 1)) (m + 1) (N + 1) (W · ω) (fun i t => VR i t ω) (B · ω) (ζ ω)}
  have hmono : Monotone E := by
    intro m m' hm ω hω
    have h0 : ManyGood xR y x (1 / ((m : ℝ) + 1)) (m + 1) (N + 1) (W · ω) (fun i t => VR i t ω) (B · ω) (ζ ω) := hω
    have h3 : (m : ℝ) ≤ m' := by exact_mod_cast hm
    have h4 : 1 / ((m' : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
    exact manyGood_mono h4 (Nat.add_le_add_right hm 1) h0
  have hE : ∀ m, P (E m) ≤ ENNReal.ofReal (Real.exp K * y ^ powerY κ (∑ i with xR i ≤ y, ρR i) * (y - x) ^
      (exponent κ (∑ i with xR i < y, ρR i) ((∑ i with xR i ≤ y, ρR i) - (∑ i with xR i < y, ρR i)))) := by
    intro m
    by_cases hcy : 1 / ((m : ℝ) + 1) ≤ y
    · obtain ⟨M, M0, Mi, Me, Ml⟩ := exists_step (K := K) xL xR ρL ρR hκ (by positivity) hcy (m + 1) (N + 1)
        (fun {w vL vR b ζ} => hK x hx) P 𝓕 W VL VR B ζ hB hW hVL hVR hpath
      generalize exponent κ (∑ i with xR i < y, ρR i) ((∑ i with xR i ≤ y, ρR i) - (∑ i with xR i < y, ρR i)) = α at Ml ⊢
      generalize y ^ powerY κ (∑ i with xR i ≤ y, ρR i) = Y at Me ⊢
      have hq : 0 < (y - x) ^ (-α) * Real.exp (-K) := mul_pos (Real.rpow_pos_of_pos hyx _) (Real.exp_pos _)
      have h3 := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall M0) Mi ((y - x) ^ (-α) * Real.exp (-K))
      rw [Me] at h3
      refine (measure_mono (t := {ω | (y - x) ^ (-α) * Real.exp (-K) ≤ M ω}) fun ω hω => Ml ω hω).trans ?_
      rw [← ofReal_measureReal]
      refine ENNReal.ofReal_le_ofReal ?_
      have e : Real.exp K * Y * (y - x) ^ α * ((y - x) ^ (-α) * Real.exp (-K)) = Y := by
        have e1 : (y - x) ^ α * (y - x) ^ (-α) = 1 := by rw [← Real.rpow_add hyx, add_neg_cancel, Real.rpow_zero]
        have e2 : Real.exp K * Real.exp (-K) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        linear_combination (Y * Real.exp K * Real.exp (-K)) * e1 + Y * e2
      refine le_of_mul_le_mul_right ?_ hq
      rw [e, mul_comm]
      exact h3
    · have : E m = ∅ := by
        refine eq_empty_of_forall_notMem fun ω hω => hcy ?_
        obtain ⟨τ, Z, -, hZ, hc, -⟩ := hω
        have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) τ := ⟨le_rfl, τ.coe_nonneg⟩
        have h4 := (hZ.2 0 h0).2
        simp only [Real.toNNReal_zero, (hpath ω).2.2.1, sub_zero, intervalIntegral.integral_same, add_zero] at h4
        exact (h4 ▸ hc 0 h0).le
      rw [this, measure_empty]
      exact zero_le
  have hsub : hitBand W VR ζ xR y x N ⊆ ⋃ m, E m := by
    rintro ω ⟨⟨s, hsζ, ⟨X, hX⟩, hdead⟩, hband⟩
    obtain ⟨τ, hτ0, hτs, halive, hmet, hXτ⟩ := exists_swallow (hpath ω).2.2 hx.1 hx.2 hnear hsζ hX hdead
    have hτζ : (τ : ℝ≥0∞) < ζ ω := (ENNReal.coe_le_coe.2 hτs).trans_lt hsζ
    have hXm : IsPosSol (fun u : ℝ => W u.toNNReal ω) y τ X := hX.mono (NNReal.coe_le_coe.2 hτs)
    have hb : ∀ r ≤ τ, (r : ℝ) ≤ N ∧ |W r ω| ≤ N ∧ ∀ i, y < xR i → (N : ℝ)⁻¹ ≤ VR i r ω - W r ω - X r := fun r hr => by
      obtain ⟨q1, q2, q3⟩ := hband r ((ENNReal.coe_le_coe.2 hr).trans_lt hτζ) fun q hq => halive q (hq.trans_le hr)
      exact ⟨q1, q2, fun i hi => q3 i hi X (hXm.mono (NNReal.coe_le_coe.2 hr))⟩
    have hN0 : (0 : ℝ) < N := (NNReal.coe_pos.2 hτ0).trans_le (hb τ le_rfl).1
    obtain ⟨r0, hr0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 τ.coe_nonneg) hXm.1
    have hδ : 0 < X r0 := (hXm.2 r0 hr0).1
    obtain ⟨D, hD⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := τ)).exists_bound_of_continuousOn (hpath ω).1.continuousOn
    obtain ⟨m, hm⟩ := exists_nat_gt (max (1 / X r0) (max N D))
    have hm1 : 1 / X r0 < (m : ℝ) + 1 := by linarith [le_max_left (1 / X r0) (max (N : ℝ) D)]
    have hm2 : (N : ℝ) < (m : ℝ) + 1 := by
      linarith [le_max_right (1 / X r0) (max (N : ℝ) D), le_max_left (N : ℝ) D]
    have hm3 : D < (m : ℝ) + 1 := by linarith [le_max_right (1 / X r0) (max (N : ℝ) D), le_max_right (N : ℝ) D]
    refine mem_iUnion.2 ⟨m, τ, X, hτζ, hXm, fun r hr => ?_, fun r hr => ?_, hmet, hXτ, fun r hr => ?_⟩
    · exact ((one_div_lt (by positivity) hδ).2 hm1).trans_le (hmin hr)
    · obtain ⟨q1, q2, -⟩ := hb r hr
      push_cast
      exact ⟨q1.trans_lt hm2, q2.trans_lt hm2, (hD r ⟨zero_le, hr⟩).trans_lt hm3⟩
    · obtain ⟨q1, q2, q3⟩ := hb r hr
      push_cast
      refine ⟨by linarith, by linarith, fun i hi => le_trans ?_ (q3 i hi)⟩
      exact inv_anti₀ hN0 (by linarith)
  refine (measure_mono hsub).trans ?_
  rw [hmono.measure_iUnion]
  exact iSup_le hE

end IGBlueprint.Lib.BoundaryPoint.Many
