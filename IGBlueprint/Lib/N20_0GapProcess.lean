import IGBlueprint.Lib.N20_0GapShifts
import IGBlueprint.Lib.N20_1Z

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N20_0

open OneLaw OneRad N20_1Z InteractingSLE.Bessel

variable {Ω : Type} [MeasurableSpace Ω]

/-- The Brownian increment used by the finite-time radial process starting at `-n`. -/
def entranceIncrement (B : ℝ → Ω → ℝ) (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  B (-(n : ℝ) + t) ω - B (-(n : ℝ)) ω

/-- The finite-start gap, with the observation time in the original real clock. -/
def entranceGapApprox (q ρ μ : ℝ) (B : ℝ → Ω → ℝ) (n : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  (radProc q ρ μ 0 π (entranceIncrement B n) ω).oneGap (t + (n : ℝ)).toNNReal

/-- A measurable version of the pathwise pullback on the real time line. -/
def entranceGap (q ρ μ : ℝ) (B : ℝ → Ω → ℝ) (ω : Ω) (t : ℝ) : ℝ :=
  limUnder atTop fun n : ℕ => entranceGapApprox q ρ μ B n t ω

theorem measurable_entranceGap {q ρ μ : ℝ} {B : ℝ → Ω → ℝ}
    (hρ : -2 < ρ) (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous (fun t => B t ω)) :
    Measurable (entranceGap q ρ μ B) := by
  refine Measurable.of_eval fun t => ?_
  refine (StronglyMeasurable.limUnder (l := atTop) (fun n => ?_)).measurable
  have hBnm (u : ℝ≥0) : Measurable (entranceIncrement B n u) := (hBm _).sub (hBm _)
  have hBnc (ω : Ω) : Continuous (fun u => entranceIncrement B n u ω) :=
    ((hBc ω).comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const
  have hm : Measurable (radProc q ρ μ 0 π (entranceIncrement B n)) :=
    measurable_radProc hBnm hBnc hρ
  let s := (t + (n : ℝ)).toNNReal
  have hV := (measurable_pi_apply s).comp ((measurable_pi_apply 0).comp measurable_V)
  have hW := (measurable_pi_apply s).comp N20_1T.measurable_W
  exact ((hV.sub hW).comp hm).stronglyMeasurable

/-- All finite Brownian starts solve the same exterior gap equation on their
common windows. -/
theorem ae_entranceGapApprox_family {P : Measure Ω} [IsProbabilityMeasure P]
    {q ρ μ : ℝ} {B : ℝ → Ω → ℝ} (hρ : -2 < ρ)
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous (fun t => B t ω))
    (hB : ∀ n : ℕ, IsBrownianReal (entranceIncrement B n) P) :
    ∀ᵐ ω ∂P, GapPullbackFamily q ρ μ (fun r => -B r ω)
      (fun n t => entranceGapApprox q ρ μ B n t ω) := by
  have hπ : π ∈ Icc (0 : ℝ) (2 * π) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  have hAll : ∀ᵐ ω ∂P, ∀ n,
      ((radProc q ρ μ 0 π (entranceIncrement B n) ω).oneGap =
        gapPath q ρ μ π (entranceIncrement B n) ω) ∧
      GoodGap q ρ μ π (fun u => entranceIncrement B n u ω)
        (gapPath q ρ μ π (entranceIncrement B n) ω) := by
    rw [ae_all_iff]
    intro n
    have hBnm (u : ℝ≥0) : Measurable (entranceIncrement B n u) := (hBm _).sub (hBm _)
    have hBnc (ω : Ω) : Continuous (fun u => entranceIncrement B n u ω) :=
      ((hBc ω).comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const
    filter_upwards [ae_fin_eq (q := q) (μ := μ) (hB n) hBnm hBnc hρ hπ] with ω hω
    exact ⟨by funext t; simp [radProc, hω.1, Radial.oneGap, build],
      goodGap_gapPath hBnc hρ hω.1 hω.2⟩
  filter_upwards [hAll] with ω hω
  let X (n : ℕ) (t : ℝ) := entranceGapApprox q ρ μ B n t ω
  have hInit (n : ℕ) : GapEq q ρ μ (fun u : ℝ≥0 => -B (-(n : ℝ) + u) ω - -B (-(n : ℝ)) ω)
      (fun u : ℝ≥0 => X n (-(n : ℝ) + u)) := by
    let G := gapPath q ρ μ π (entranceIncrement B n) ω
    have hGX : (fun u : ℝ≥0 => X n (-(n : ℝ) + u)) = G := by
      funext u
      have htime : -(n : ℝ) + (u : ℝ) + (n : ℝ) = u := by ring
      simpa only [X, entranceGapApprox, htime, Real.toNNReal_coe] using congrFun (hω n).1 u
    rw [hGX]
    have h₀ : G 0 = π := by
      simpa only [entranceIncrement, NNReal.coe_zero, add_zero, sub_self, mul_zero, sub_zero,
        cotInt_zero, add_zero] using (hω n).2.2.2.2 0
    refine ⟨(hω n).2.1, (hω n).2.2.1 0, fun u => ⟨(hω n).2.2.1 u, (hω n).2.2.2.1 u, ?_⟩⟩
    have hu : G u = π - Real.sqrt q * entranceIncrement B n u ω - q * μ * u +
        (ρ + 2) / 2 * cotInt G u := (hω n).2.2.2.2 u
    rw [h₀, hu]
    simp only [entranceIncrement]
    ring
  exact gapPullbackFamily_of_starts (B := fun r : ℝ => -B r ω) (X := X) hInit

/-- The canonical one-force solves from all finite starts converge on the same
sample of a two-sided noise. The sign here is the exterior gap sign. -/
theorem ae_entranceGap_uniform {P : Measure Ω} [IsProbabilityMeasure P]
    {q ρ μ : ℝ} {B : ℝ → Ω → ℝ} (hρ : -2 < ρ)
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous (fun t => B t ω))
    (hB : ∀ n : ℕ, IsBrownianReal (entranceIncrement B n) P) :
    ∀ᵐ ω ∂P, Continuous (entranceGap q ρ μ B ω) ∧
      (∀ t, entranceGap q ρ μ B ω t ∈ Icc 0 (2 * π)) ∧
      ∀ s, TendstoUniformlyOn (fun n t => entranceGapApprox q ρ μ B n t ω)
        (entranceGap q ρ μ B ω) atTop (Ici s) := by
  filter_upwards [ae_entranceGapApprox_family (q := q) (μ := μ) hρ hBm hBc hB] with ω hω
  obtain ⟨G, hGc, hGb, hG⟩ := gapPullback_limit hρ hω
  have he : entranceGap q ρ μ B ω = G := by
    funext t
    exact ((hG t).tendsto_at (mem_Ici.2 le_rfl)).limUnder_eq
  rw [he]
  exact ⟨hGc, hGb, hG⟩

end IGBlueprint.Lib.N20_0
