import IGBlueprint.Lib.N21_1PairBesselRandom
import IGBlueprint.Lib.ChartGirs
import IGBlueprint.Lib.BesselHit

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Bessel

/-- The half-line singular gap with any bounded continuous adapted forcing,
started from a nonnegative random gap known at time zero. Its only singularity
is the one at zero, so it also supplies the response for the extended
positive-width system used in the entrance comparison. -/
theorem exists_forced_bessel_gap {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {q p : ℝ} (hq : 0 < q) (hp : 0 < p)
    {Z : Ω → ℝ} (hZm : Measurable[F 0] Z) (hZ : ∀ ω, 0 ≤ Z ω)
    (hnull : ∀ A : Set Ω, MeasurableSet A → P A = 0 → MeasurableSet[F 0] A)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredBrownianReal F B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hB₀ : ∀ ω, B 0 ω = 0)
    {Y : ℝ≥0 → Ω → ℝ} (hYm : ∀ t, Measurable[F t] (Y t)) (hYc : ∀ ω, Continuous (Y · ω))
    {G : ℝ → ℝ} (hG : Continuous G) {C : ℝ} (hC : ∀ y, |G y| ≤ C) (T : ℝ≥0) :
    ∃ X : ℝ≥0 → Ω → ℝ, (∀ t, Measurable[F t] (X t)) ∧
      (∀ ω, Continuous (X · ω)) ∧ (∀ ω t, 0 ≤ X t ω) ∧
      (∀ ω, X 0 ω = Z ω) ∧
      ∀ᵐ ω ∂P, volume {u : ℝ | 0 ≤ u ∧ X u.toNNReal ω = 0} = 0 ∧
        (∀ t : ℝ≥0, IntervalIntegrable (fun u : ℝ => (X u.toNNReal ω)⁻¹) volume 0 t) ∧
        ∀ t ≤ T, X t ω = Z ω + Real.sqrt q * B t ω +
          (∫ u in (0 : ℝ)..t, p / X u.toNNReal ω) +
          ∫ u in (0 : ℝ)..t, G (Y u.toNNReal ω) := by
  let σ := Real.sqrt q
  have hσ : 0 < σ := Real.sqrt_pos.2 hq
  have hσq : σ^2 = q := Real.sq_sqrt hq.le
  let H (y : ℝ) := σ⁻¹ * G y
  have hH : Continuous H := continuous_const.mul hG
  have hHb (y : ℝ) : |H y| ≤ |σ⁻¹| * C := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC y) (abs_nonneg _)
  obtain ⟨Q,hPQ,B',hB',hB'c,hB'e⟩ := ChartGirs.exists_girsanov hB hBc hYm hYc hH hHb T
  haveI : IsProbabilityMeasure Q := hPQ.isProb
  have hB'₀ (ω : Ω) : B' 0 ω = 0 := by rw [hB'e ω 0 bot_le,hB₀]; simp
  let Z' (ω : Ω) := Z ω / σ
  obtain ⟨U,hUm,hUc,hUI,hU₀,hU⟩ := exists_adapted_random_bessel (P := Q) (c := p/q)
    (div_pos hp hq) (Z := Z') (hZm.div_const _) (fun ω => div_nonneg (hZ ω) hσ.le)
    (fun A hA hQ => hnull A hA (hPQ.ac' hQ)) hB' hB'c hB'₀
  let X (t : ℝ≥0) (ω : Ω) := σ * U t ω
  have hX₀ (ω : Ω) : X 0 ω = Z ω := by dsimp [X]; rw [hU₀]; dsimp [Z']; field_simp
  refine ⟨X,fun t => measurable_const.mul (hUm t),fun ω => continuous_const.mul (hUc ω),
    fun ω t => mul_nonneg hσ.le (hUI ω t),hX₀,?_⟩
  filter_upwards [hPQ.ac'.ae_le hU] with ω hu
  have hh := hu.const_mul hσ
  have hcoef : σ^2*(p/q)=p := by rw [hσq]; field_simp
  have hinit : σ * Z' ω = Z ω := by dsimp [Z']; field_simp
  rw [hcoef,hinit] at hh
  change IsBesselPath p (Z ω) (fun t => σ * B' t ω) (fun t => X t ω) at hh
  refine ⟨hh.2.2.1,hh.2.2.2.1,fun t ht => ?_⟩
  have he := hh.2.2.2.2 t
  change X t ω = Z ω + σ*B' t ω + ∫ u in (0 : ℝ)..t, p / X u.toNNReal ω at he
  rw [he,hB'e ω t ht]
  have hI : (∫ u in (0 : ℝ)..t, H (Y u.toNNReal ω)) =
      σ⁻¹ * ∫ u in (0 : ℝ)..t, G (Y u.toNNReal ω) := by unfold H; rw [intervalIntegral.integral_const_mul]
  rw [hI]
  field_simp
  ring

end IGBlueprint.Lib.N21_1Pair
