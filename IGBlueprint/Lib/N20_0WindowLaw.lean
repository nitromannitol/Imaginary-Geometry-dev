import IGBlueprint.Lib.ChartFinC

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N20_0

open ChartInst ChartProc ChartPath WinDet RadSew

/-- The Schramm–Wilson trace theorem applies to a continuous adapted radial
system with random initial gap, on any full-measure initial event on which the
integrated equations hold. -/
theorem ae_winTraced_of_equations {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓗 : Filtration ℝ≥0 mΩ} {q μ ρ : ℝ} {w g β : ℝ≥0 → Ω → ℝ}
    (hq : 0 < q) (hρ : -2 < ρ) (hwm : StronglyAdapted 𝓗 w) (hwc : ∀ ω, Continuous (w · ω))
    (hgm : StronglyAdapted 𝓗 g) (hgc : ∀ ω, Continuous (g · ω))
    (hβ : IsFilteredBrownianReal 𝓗 β P) (hβc : ∀ ω, Continuous (β · ω)) (hβ0 : ∀ ω, β 0 ω = 0)
    {E : Set Ω} (hE : MeasurableSet[𝓗 0] E) (hEa : ∀ᵐ ω ∂P, ω ∈ E)
    (hpath : ∀ ω ∈ E, GoodPath q μ ρ (rp w ω) (rp g ω) (rp β ω))
    (hgap : ∀ ω ∈ E, ∀ T : ℝ, 0 ≤ T → GapOn (rp w ω) (rp g ω) T) {T : ℝ} (hT : 0 ≤ T) (z : ℝ) :
    ∀ᵐ ω ∂P, AvoidsMod z (w 0 ω + g 0 ω) → WinTracedE (fun t => w t ω) 0 T z := by
  let cap : ℝ≥0 := T.toNNReal + 1
  have hcap0 : 0 < cap := by dsimp [cap]; positivity
  have hTc : T < (cap : ℝ) := by
    change T < (↑(T.toNNReal + 1 : ℝ≥0) : ℝ)
    rw [NNReal.coe_add, Real.coe_toNNReal _ hT, NNReal.coe_one]
    linarith
  have hAll : ∀ k : ℤ, ∀ n : ℕ, ∀ᵐ ω ∂P, ω ∈ E →
      y0 (prmOf z k n) w ω ∈ Icc (4 * (prmOf z k n).ε) (2 * π - 4 * (prmOf z k n).ε) →
      Real.sin ((y0 (prmOf z k n) w ω - g 0 ω) / 2) ≠ 0 →
      CanonW (prmOf z k n) cap (a0F (prmOf z k n) w g) w ω := fun k n => by
    have hε : 0 < (prmOf z k n).ε := by simp only [prmOf]; positivity
    have hε4 : 4 * (prmOf z k n).ε ≤ π := by
      simp only [prmOf]
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
      linarith [Real.pi_gt_three]
    exact ae_canonW (𝓗 := 𝓗) (μ := μ) hq hε hε4 hρ hcap0 hwm hwc hgm hgc hβ hβc hβ0 hE hpath hgap
  filter_upwards [ae_all_iff.2 fun k => ae_all_iff.2 fun n => hAll k n, hEa] with ω hall hω havoid
  apply winTracedE_of_canon (hwc ω) hT
  intro k n hin
  have hy0 : y0 (prmOf z k n) w ω = z - wOf (fun t => w t ω) 0 0 - 2 * π * k := by
    simp [y0, prmOf, wOf, shiftW]
  have hrp : rp w ω = wOf (fun t => w t ω) 0 := by funext r; simp [rp, wOf, shiftW]
  have h4 : 4 * (1 / ((n : ℝ) + 1) / 4) = 1 / ((n : ℝ) + 1) := by ring
  have hin' : ∀ r ∈ Icc 0 T, Yp (prmOf z k n).ε (y0 (prmOf z k n) w ω) (rp w ω) r ∈
      Icc (4 * (prmOf z k n).ε) (2 * π - 4 * (prmOf z k n).ε) := fun r hr => by
    rw [hy0, hrp]
    show Yp (1 / ((n : ℝ) + 1) / 4) _ _ r ∈ Icc (4 * (1 / ((n : ℝ) + 1) / 4)) (2 * π - 4 * (1 / ((n : ℝ) + 1) / 4))
    rw [h4]
    exact hin r hr
  have hε : 0 < (prmOf z k n).ε := by simp only [prmOf]; positivity
  have hεπ : (prmOf z k n).ε < π := by
    simp only [prmOf]
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    linarith [Real.pi_gt_three]
  have hy4 : y0 (prmOf z k n) w ω ∈ Icc (4 * (prmOf z k n).ε) (2 * π - 4 * (prmOf z k n).ε) := by
    have := hin' 0 ⟨le_rfl, hT⟩
    rwa [Yp_zero (continuous_rp hwc ω) hε hεπ] at this
  have hsin : Real.sin ((y0 (prmOf z k n) w ω - g 0 ω) / 2) ≠ 0 := by
    intro h0
    obtain ⟨j, hj⟩ := Real.sin_eq_zero_iff.1 h0
    apply havoid (k + j)
    simp only [y0, prmOf] at hj
    push_cast
    linarith
  obtain ⟨η', h1, h2⟩ := hall k n hω hy4 hsin T hT hTc hin'
  have hyI : y0 (prmOf z k n) w ω ∈ Ioo 0 (2 * π) := ⟨by linarith [hy4.1], by linarith [hy4.2]⟩
  refine ⟨a0F (prmOf z k n) w g ω, aOf_pos hyI, η', ?_, ?_⟩
  · rwa [hy0, hrp] at h1
  · rwa [hy0, hrp] at h2

end IGBlueprint.Lib.N20_0
