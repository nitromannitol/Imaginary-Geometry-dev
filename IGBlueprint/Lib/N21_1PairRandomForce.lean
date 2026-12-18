import IGBlueprint.Lib.N21_1PairRandom
import IGBlueprint.Lib.ChartGirs

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N21_1Pair

open OneRad OneLaw

/-- Random-start scalar forcing on the same original clock, preserving the
given adapted initial condition and measurability throughout the filtration. -/
theorem exists_forced_random_gap {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {q r : ℝ}
    (hq : 0 < q) (hr : -2 < r) {Z : Ω → ℝ} (hZm : Measurable[F 0] Z)
    (hZ : ∀ ω, Z ω ∈ Icc 0 (2 * π))
    (hnull : ∀ A : Set Ω, MeasurableSet A → P A = 0 → MeasurableSet[F 0] A)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredBrownianReal F B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hB₀ : ∀ ω, B 0 ω = 0)
    {Y : ℝ≥0 → Ω → ℝ} (hYm : ∀ t, Measurable[F t] (Y t)) (hYc : ∀ ω, Continuous (Y · ω))
    {G : ℝ → ℝ} (hG : Continuous G) {C : ℝ} (hC : ∀ y, |G y| ≤ C) (T : ℝ≥0) :
    ∃ X : ℝ≥0 → Ω → ℝ, (∀ t, Measurable[F t] (X t)) ∧
      (∀ ω, Continuous (X · ω)) ∧ (∀ ω t, X t ω ∈ Icc 0 (2 * π)) ∧
      (∀ ω, X 0 ω = Z ω) ∧
      ∀ᵐ ω ∂P, (∀ t, noCollisionTime (fun u => X u ω) t) ∧
        ∀ t ≤ T, X t ω = Z ω - Real.sqrt q * B t ω + (r + 2) / 2 * cotInt (fun u => X u ω) t +
          ∫ u in (0 : ℝ)..t, G (Y u.toNNReal ω) := by
  let H (y : ℝ) := (-1 / Real.sqrt q) * G y
  have hH : Continuous H := continuous_const.mul hG
  have hHb (y : ℝ) : |H y| ≤ |-1 / Real.sqrt q| * C := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hC y) (abs_nonneg _)
  obtain ⟨Q,hPQ,B',hB',hB'c,hB'e⟩ := ChartGirs.exists_girsanov hB hBc hYm hYc hH hHb T
  haveI : IsProbabilityMeasure Q := hPQ.isProb
  have hB'₀ (ω : Ω) : B' 0 ω = 0 := by rw [hB'e ω 0 bot_le, hB₀]; simp
  obtain ⟨X,hXm,hXc,hXI,hX₀,hEq⟩ := exists_adapted_random_gap (P := Q) (μ := 0) hq hr hZm hZ
    (fun A hA hQ => hnull A hA (hPQ.ac' hQ)) hB' hB'c hB'₀
  refine ⟨X,hXm,hXc,hXI,hX₀,?_⟩
  filter_upwards [hPQ.ac'.ae_le hEq] with ω hsol
  refine ⟨hsol.2.2.1, fun t ht => ?_⟩
  have hEq := hsol.2.2.2 t
  change X t ω = Z ω - Real.sqrt q * B' t ω - q * 0 * t + (r + 2) / 2 * cotInt (fun u => X u ω) t at hEq
  rw [hEq, hB'e ω t ht]
  have hq' : Real.sqrt q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  rw [show (∫ u in (0 : ℝ)..t, H (Y u.toNNReal ω)) =
    (-1 / Real.sqrt q) * ∫ u in (0 : ℝ)..t, G (Y u.toNNReal ω) by
      unfold H; rw [intervalIntegral.integral_const_mul]]
  field_simp
  ring

end IGBlueprint.Lib.N21_1Pair
