import IGBlueprint.Lib.N21_1PairSingularVector

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- For a single singular gap driving a finite vector of additional
coordinates, deterministic pathwise comparison follows from the same
cancellation used in the original-clock strong construction. -/
theorem singular_vector_comparison {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : ℝ≥0} {p : ℝ} (hp : 0 < p) (c : E)
    {G : ℝ × E → ℝ} {H : ℝ × E → E} {L₁ L₂ : ℝ≥0}
    (hG : LipschitzWith L₁ G) (hH : LipschitzWith L₂ H)
    {U V : ℝ≥0 → ℝ × E} (hU : Continuous U) (hV : Continuous V)
    {B : ℝ≥0 → ℝ} {N : ℝ≥0 → E}
    (hUi : IntervalIntegrable (fun u : ℝ => ((U u.toNNReal).1)⁻¹) volume 0 T)
    (hVi : IntervalIntegrable (fun u : ℝ => ((V u.toNNReal).1)⁻¹) volume 0 T)
    (hUp : ∀ᵐ u ∂volume.restrict (Icc 0 (T : ℝ)), 0 < (U u.toNNReal).1)
    (hVp : ∀ᵐ u ∂volume.restrict (Icc 0 (T : ℝ)), 0 < (V u.toNNReal).1)
    (hU₁ : ∀ t ≤ T, (U t).1 = (U 0).1 + B t +
      p * (∫ u in (0 : ℝ)..t, ((U u.toNNReal).1)⁻¹) + ∫ u in (0 : ℝ)..t, G (U u.toNNReal))
    (hV₁ : ∀ t ≤ T, (V t).1 = (V 0).1 + B t +
      p * (∫ u in (0 : ℝ)..t, ((V u.toNNReal).1)⁻¹) + ∫ u in (0 : ℝ)..t, G (V u.toNNReal))
    (hU₂ : ∀ t ≤ T, (U t).2 = (U 0).2 + N t +
      (∫ u in (0 : ℝ)..t, ((U u.toNNReal).1)⁻¹) • c + ∫ u in (0 : ℝ)..t, H (U u.toNNReal))
    (hV₂ : ∀ t ≤ T, (V t).2 = (V 0).2 + N t +
      (∫ u in (0 : ℝ)..t, ((V u.toNNReal).1)⁻¹) • c + ∫ u in (0 : ℝ)..t, H (V u.toNNReal)) :
    ∃ C > 0, ∀ t ≤ T, ‖U t-V t‖ ≤ C*‖U 0-V 0‖ := by
  let a : E := p⁻¹ • c
  let H' (v : ℝ × E) := H v-G v • a
  let N' (t : ℝ≥0) := N t-B t • a
  have ha : p • a = c := by dsimp [a]; rw [smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
  have hHL : LipschitzWith (L₂+L₁*‖a‖₊) H' := hH.sub (lipschitz_smul_vector hG a)
  have hread (Q : ℝ≥0 → ℝ × E) (hQ : Continuous Q)
      (hQ₁ : ∀ t ≤ T, (Q t).1 = (Q 0).1 + B t +
        p * (∫ u in (0 : ℝ)..t, ((Q u.toNNReal).1)⁻¹) + ∫ u in (0 : ℝ)..t, G (Q u.toNNReal))
      (hQ₂ : ∀ t ≤ T, (Q t).2 = (Q 0).2 + N t +
        (∫ u in (0 : ℝ)..t, ((Q u.toNNReal).1)⁻¹) • c + ∫ u in (0 : ℝ)..t, H (Q u.toNNReal)) :
      ∀ t ≤ T, (Q t).2 = (Q 0).2 + N' t + ((Q t).1-(Q 0).1) • a +
        ∫ u in (0 : ℝ)..t, H' (Q u.toNNReal) := by
    intro t ht
    let I := ∫ u in (0:ℝ)..t, ((Q u.toNNReal).1)⁻¹
    let J := ∫ u in (0:ℝ)..t, G (Q u.toNNReal)
    let K := ∫ u in (0:ℝ)..t, H (Q u.toNNReal)
    have hInt : (∫ u in (0:ℝ)..t, H' (Q u.toNNReal)) = K-J • a := by
      unfold H' K J
      have h1 : IntervalIntegrable (fun u : ℝ => H (Q u.toNNReal)) volume 0 t :=
        (hH.continuous.comp (hQ.comp continuous_real_toNNReal)).intervalIntegrable _ _
      have h2 : IntervalIntegrable (fun u : ℝ => G (Q u.toNNReal) • a) volume 0 t :=
        ((hG.continuous.comp (hQ.comp continuous_real_toNNReal)).smul continuous_const).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub h1 h2,intervalIntegral.integral_smul_const]
    have hqa : (Q t).1-(Q 0).1 = B t+p*I+J := by rw [hQ₁ t ht]; dsimp [I,J]; ring
    rw [hQ₂ t ht,hInt,hqa,add_smul,add_smul,
      show (p*I) • a = I • c by rw [mul_comm,← smul_smul,ha]]
    dsimp [N',I,K]
    abel
  have hc := bessel_vector_comparison hp.le a hG hHL hU hV hUi hVi hUp hVp hU₁ hV₁
    (hread U hU hU₁ hU₂) (hread V hV hV₁ hV₂)
  let K : ℝ := 1+(1+‖a‖)*(L₁:ℝ)+((L₂+L₁*‖a‖₊ : ℝ≥0):ℝ)
  let C := (1+2*‖a‖)*Real.exp (K*T)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,fun t ht => (hc t ht).trans ?_⟩
  have hExp := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 ht) hK)
  change (1+2*‖a‖)*‖U 0-V 0‖*Real.exp (K*t) ≤ C*‖U 0-V 0‖
  have h := mul_le_mul_of_nonneg_left hExp (mul_nonneg (by positivity : 0 ≤ 1+2*‖a‖) (norm_nonneg (U 0-V 0)))
  dsimp [C]
  exact h.trans_eq (by ring)

end IGBlueprint.Lib.N21_1Pair
