import IGBlueprint.Lib.N21_1PairVectorCompare

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- A globally Lipschitz scalar drift times a fixed vector is globally
Lipschitz, including for the finite family of other force angles. -/
theorem lipschitz_smul_vector {V E : Type*} [PseudoMetricSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {G : V → ℝ} {L : ℝ≥0}
    (hG : LipschitzWith L G) (a : E) : LipschitzWith (L*‖a‖₊) (fun v => G v • a) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs,NNReal.coe_mul,coe_nnnorm]
  exact (mul_le_mul_of_nonneg_right (by simpa only [Real.dist_eq] using hG.dist_le_mul x y)
    (norm_nonneg a)).trans_eq (by ring)

/-- A single singular coordinate with positive Bessel coefficient may
supply a reciprocal drift to every component of a vector. Subtracting
its prescribed multiple removes that singularity from the remaining
components and gives the original-clock strong construction. -/
theorem exists_singular_vector_window {Ω : Type} {E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {q p C : ℝ} (hq : 0 < q) (hp : 0 < p) (hC : 0 ≤ C)
    {z : Ω → ℝ × E} (hzm : Measurable[F 0] z) (hz : ∀ ω, 0 ≤ (z ω).1)
    (hnull : ∀ A : Set Ω, MeasurableSet A → P A = 0 → MeasurableSet[F 0] A)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredBrownianReal F B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hB₀ : ∀ ω, B 0 ω = 0)
    (c b : E) {G : ℝ × E → ℝ} {H : ℝ × E → E} {L₁ L₂ : ℝ≥0}
    (hG : LipschitzWith L₁ G) (hGb : ∀ v, |G v| ≤ C) (hH : LipschitzWith L₂ H) (T : ℝ≥0) :
    ∃ U : IterPaths F z, ∀ᵐ ω ∂P,
      (∀ t, 0 ≤ (U.1 t ω).1) ∧
      volume {u : ℝ | 0 ≤ u ∧ (U.1 u.toNNReal ω).1 = 0} = 0 ∧
      (∀ t : ℝ≥0, IntervalIntegrable (fun u : ℝ => ((U.1 u.toNNReal ω).1)⁻¹) volume 0 t) ∧
      ∀ t ≤ T,
        (U.1 t ω).1 = (z ω).1 + Real.sqrt q * B t ω +
          p * (∫ u in (0 : ℝ)..t, ((U.1 u.toNNReal ω).1)⁻¹) + ∫ u in (0 : ℝ)..t, G (U.1 u.toNNReal ω) ∧
        (U.1 t ω).2 = (z ω).2 + (B t ω) • b +
          (∫ u in (0 : ℝ)..t, ((U.1 u.toNNReal ω).1)⁻¹) • c +
          ∫ u in (0 : ℝ)..t, H (U.1 u.toNNReal ω) := by
  let a : E := p⁻¹ • c
  let H' (v : ℝ × E) := H v-G v • a
  have ha : p • a = c := by dsimp [a]; rw [smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
  have hHL : LipschitzWith (L₂+L₁*‖a‖₊) H' := hH.sub (lipschitz_smul_vector hG a)
  obtain ⟨U,hU⟩ := exists_bessel_vector_window (Ω := Ω) (E := E) (P := P) (F := F) hq hp hC hzm hz hnull hB hBc hB₀
    a (b-Real.sqrt q • a) hG hGb hHL T
  refine ⟨U,hU.mono fun ω hw => ⟨hw.1,hw.2.1,hw.2.2.1,fun t ht => ?_⟩⟩
  obtain ⟨hx,hy⟩ := hw.2.2.2 t ht
  refine ⟨hx,?_⟩
  let I := ∫ u in (0:ℝ)..t, ((U.1 u.toNNReal ω).1)⁻¹
  let J := ∫ u in (0:ℝ)..t, G (U.1 u.toNNReal ω)
  let K := ∫ u in (0:ℝ)..t, H (U.1 u.toNNReal ω)
  have hInt : (∫ u in (0:ℝ)..t, H' (U.1 u.toNNReal ω)) = K-J • a := by
    unfold H' K J
    have h1 : IntervalIntegrable (fun u : ℝ => H (U.1 u.toNNReal ω)) volume 0 t :=
      (hH.continuous.comp ((U.2.2.1 ω).comp continuous_real_toNNReal)).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun u : ℝ => G (U.1 u.toNNReal ω) • a) volume 0 t :=
      ((hG.continuous.comp ((U.2.2.1 ω).comp continuous_real_toNNReal)).smul continuous_const).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub h1 h2,intervalIntegral.integral_smul_const]
  have hxa : (U.1 t ω).1-(z ω).1 = Real.sqrt q*B t ω+p*I+J := by
    rw [hx]; dsimp [I,J]; ring
  rw [hy,hInt,hxa,smul_sub,add_smul,add_smul,mul_comm (Real.sqrt q),← smul_smul,
    show (p*I) • a = I • c by rw [mul_comm,← smul_smul,ha]]
  change _ = (z ω).2+(B t ω) • b+I • c+K
  abel

end IGBlueprint.Lib.N21_1Pair
