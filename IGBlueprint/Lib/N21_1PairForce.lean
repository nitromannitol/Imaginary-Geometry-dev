import IGBlueprint.Lib.LbFin
import IGBlueprint.Lib.ChartGirs

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N21_1Pair

open OneLaw OneRad LbFin GapLimit

/-- A scalar gap with an additional bounded adapted continuous drift can be
constructed in the original filtration by equivalence of measures. The
measurable null-event modification preserves adaptation in any filtration
containing the ambient null sets at time zero. -/
theorem exists_forced_gap {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {q r x : ℝ}
    (hq : 0 < q) (hr : -2 < r) (hx : x ∈ Icc 0 (2 * π))
    (hnull : ∀ A : Set Ω, MeasurableSet A → P A = 0 → MeasurableSet[F 0] A)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredBrownianReal F B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hB₀ : ∀ ω, B 0 ω = 0)
    {Y : ℝ≥0 → Ω → ℝ} (hYm : ∀ t, Measurable[F t] (Y t)) (hYc : ∀ ω, Continuous (Y · ω))
    {G : ℝ → ℝ} (hG : Continuous G) {C : ℝ} (hC : ∀ y, |G y| ≤ C) (T : ℝ≥0) :
    ∃ X : ℝ≥0 → Ω → ℝ, (∀ t, Measurable[F t] (X t)) ∧
      (∀ ω, Continuous (X · ω)) ∧ (∀ ω t, X t ω ∈ Icc 0 (2 * π)) ∧
      (∀ ω, X 0 ω = x) ∧
      ∀ᵐ ω ∂P, (∀ t, noCollisionTime (fun u => X u ω) t) ∧
        ∀ t ≤ T, X t ω = x - Real.sqrt q * B t ω + (r + 2) / 2 * cotInt (fun u => X u ω) t +
          ∫ u in (0 : ℝ)..t, G (Y u.toNNReal ω) := by
  let H (y : ℝ) := (-1 / Real.sqrt q) * G y
  have hH : Continuous H := continuous_const.mul hG
  have hHb (y : ℝ) : |H y| ≤ |-1 / Real.sqrt q| * C := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hC y) (abs_nonneg _)
  obtain ⟨Q,hPQ,B',hB',hB'c,hB'e⟩ := ChartGirs.exists_girsanov hB hBc hYm hYc hH hHb T
  haveI : IsProbabilityMeasure Q := hPQ.isProb
  have hB'm (t : ℝ≥0) : Measurable (B' t) := (hB'.2.1 t).mono (F.le t) le_rfl
  have hB'₀ (ω : Ω) : B' 0 ω = 0 := by rw [hB'e ω 0 bot_le, hB₀]; simp
  let E := Gd q r 0 x B' Q
  let X := Xg q r 0 x B' Q
  have hE : Q Eᶜ = 0 := measure_compl_Gd hB'.1 hB'm hB'c hr hx
  have hEm : MeasurableSet Eᶜ := by
    unfold E Gd
    rw [compl_compl]
    exact measurableSet_toMeasurable _ _
  have hE0 : MeasurableSet[F 0] E := by
    simpa only [compl_compl] using (hnull _ hEm (hPQ.ac' hE)).compl
  have hp : 0 < (r + 2) / 2 := by linarith
  have hXm (t : ℝ≥0) : Measurable[F t] (X t) :=
    Measurable.ite (F.mono zero_le E hE0) (gLim_measurable F hB'.2.1 hB'c hp t) measurable_const
  have hXg (ω : Ω) (hω : ω ∈ E) :
      GoodGap q r 0 x (fun t => B' t ω) (fun t => X t ω) := by
    have hh := goodGap_of_mem hB'c hr hω
    have heq : (fun t => X t ω) = gapPath q r 0 x B' ω := funext (Xg_of_mem hω)
    rw [heq]
    exact hh
  have hXc (ω : Ω) : Continuous (X · ω) := by
    by_cases hω : ω ∈ E
    · exact (hXg ω hω).1
    · simp only [X,Xg,show ω ∉ Gd q r 0 x B' Q from hω,if_false]
      exact continuous_const
  have hXI (ω : Ω) (t : ℝ≥0) : X t ω ∈ Icc 0 (2 * π) := by
    by_cases hω : ω ∈ E
    · exact (hXg ω hω).2.1 t
    · simpa only [X,Xg,show ω ∉ Gd q r 0 x B' Q from hω,if_false] using hx
  have hX₀ (ω : Ω) : X 0 ω = x := by
    by_cases hω : ω ∈ E
    · exact goodGap_zero (hXg ω hω) (hB'₀ ω)
    · simp only [X,Xg,show ω ∉ Gd q r 0 x B' Q from hω,if_false]
  refine ⟨X,hXm,hXc,hXI,hX₀,?_⟩
  have hEa : ∀ᵐ ω ∂P, ω ∈ E := by rw [ae_iff]; exact hPQ.ac' hE
  filter_upwards [hEa] with ω hω
  have hsol := hXg ω hω
  refine ⟨hsol.2.2.1, fun t ht => ?_⟩
  have hEq := hsol.2.2.2 t
  change X t ω = x - Real.sqrt q * B' t ω - q * 0 * t + (r + 2) / 2 * cotInt (fun u => X u ω) t at hEq
  rw [hEq, hB'e ω t ht]
  have hq' : Real.sqrt q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  rw [show (∫ u in (0 : ℝ)..t, H (Y u.toNNReal ω)) =
    (-1 / Real.sqrt q) * ∫ u in (0 : ℝ)..t, G (Y u.toNNReal ω) by
      unfold H; rw [intervalIntegral.integral_const_mul]]
  field_simp
  ring

end IGBlueprint.Lib.N21_1Pair
