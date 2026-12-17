import IGBlueprint.Lib.N20_0WindowLaw
import IGBlueprint.Lib.N20_0GapRestart
import IGBlueprint.Lib.N20_0PastFiltration
import IGBlueprint.Lib.N20_0Angular

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N20_0

open OneRad ChartRad ChartProc ChartPath ChartInst RadSew

variable {Ω : Type} [MeasurableSpace Ω]

/-- The real driver relative to a cut has no angular-seed coordinate. Its
reciprocal sign is the sign of the disk radial driver. -/
def relativeDriver (q ρ μ : ℝ) (B : ℝ → Ω → ℝ) (s : ℝ) (u : ℝ≥0) (ω : Ω) : ℝ :=
  ρ / (ρ + 2) * (entranceGap q ρ μ B ω (s + u) - entranceGap q ρ μ B ω s) -
    2 / (ρ + 2) * (Real.sqrt q * entranceFuture B s u ω + q * μ * u)

theorem relativeDriver_eq_phaseDriver (q ρ μ θ : ℝ) (B : ℝ → Ω → ℝ) (s : ℝ) (u : ℝ≥0) (ω : Ω) :
    relativeDriver q ρ μ B s u ω =
      -(normalizedPhaseDriver q ρ μ θ (fun t => B t ω) (entranceGap q ρ μ B ω) (s + u) -
        normalizedPhaseDriver q ρ μ θ (fun t => B t ω) (entranceGap q ρ μ B ω) s) := by
  unfold relativeDriver entranceFuture normalizedPhaseDriver phaseDriver
  ring

theorem ae_relative_window {P : Measure Ω} [IsProbabilityMeasure P]
    {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) {B : ℝ → Ω → ℝ} (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous (fun t => B t ω)) (hB : ∀ n, IsBrownianReal (entranceIncrement B n) P)
    (s : ℝ) {T : ℝ} (hT : 0 ≤ T) (z : ℝ) :
    ∀ᵐ ω ∂P, AvoidsMod z (2 * π - entranceGap q ρ μ B ω s) →
      WinTracedE (fun u => relativeDriver q ρ μ B s u ω) 0 T z := by
  classical
  let X := entranceGap q ρ μ B
  let C := entranceFuture B s
  let G := relativeDriver q ρ μ B s
  let E := (toMeasurable P {ω | ¬GoodGap q ρ μ (X ω s) (fun u => C u ω) (fun u : ℝ≥0 => X ω (s + u))})ᶜ
  have hEm : MeasurableSet E := (measurableSet_toMeasurable _ _).compl
  have hEa : ∀ᵐ ω ∂P, ω ∈ E := by
    rw [ae_iff, show {ω | ω ∉ E} = toMeasurable P {ω | ¬GoodGap q ρ μ (X ω s) (fun u => C u ω)
      (fun u : ℝ≥0 => X ω (s + u))} by ext ω; simp [E], measure_toMeasurable]
    exact ae_iff.1 (ae_entranceGap_goodFrom hq hρ hBm hBc hB s)
  have hgood (ω : Ω) (hw : ω ∈ E) : GoodGap q ρ μ (X ω s) (fun u => C u ω) (fun u : ℝ≥0 => X ω (s + u)) := by
    by_contra h
    exact hw (subset_toMeasurable _ _ h)
  let H := RMk.hullFilt (entranceFiltration hBm s) P
  have hE0 : MeasurableSet[H 0] E := by
    refine MeasurableSpace.measurableSet_inf.2 ⟨hEm, ⟨univ, MeasurableSet.univ, ?_⟩⟩
    filter_upwards [hEa] with ω hw
    simp [hw]
  let w (u : ℝ≥0) (ω : Ω) := if ω ∈ E then G u ω else 0
  let g (u : ℝ≥0) (ω : Ω) := if ω ∈ E then 2 * π - X ω (s + u) else π
  let β (u : ℝ≥0) (ω : Ω) := -C u ω
  have hC := isFilteredBrownianReal_entranceFuture hBm hB s (P := P)
  have hCH : IsFilteredBrownianReal H C P := by
    refine ⟨hC.1, fun u => (hC.2.1 u).mono (RMk.le_hullFilt _ _ u) le_rfl, fun u v huv => ?_⟩
    exact (RMk.indep_hull (hC.2.2 u v huv).symm).symm
  have hβ : IsFilteredBrownianReal H β P := hCH.neg
  have hCc (ω : Ω) : Continuous (C · ω) := ((hBc ω).comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const
  have hβc (ω : Ω) : Continuous (β · ω) := (hCc ω).neg
  have hβ0 (ω : Ω) : β 0 ω = 0 := by simp [β, C, entranceFuture]
  have hXm (u : ℝ≥0) : Measurable[H u] (fun ω => X ω (s + u)) := measurable_entranceGap_hull hρ hBm hBc hB s u
  have hX₀ (u : ℝ≥0) : Measurable[H u] (fun ω => X ω s) := by
    simpa only [NNReal.coe_zero, add_zero] using (hXm 0).mono (H.mono bot_le) le_rfl
  have hwm : StronglyAdapted H w := fun u =>
    (Measurable.ite (H.mono zero_le _ hE0)
      ((measurable_const.mul ((hXm u).sub (hX₀ u))).sub
      (measurable_const.mul ((measurable_const.mul (hCH.2.1 u)).add measurable_const))) measurable_const).stronglyMeasurable
  have hgm : StronglyAdapted H g := fun u =>
    (Measurable.ite (H.mono zero_le _ hE0) (measurable_const.sub (hXm u)) measurable_const).stronglyMeasurable
  have hwc (ω : Ω) : Continuous (w · ω) := by
    by_cases hw : ω ∈ E
    · simp only [w, if_pos hw, G, relativeDriver, X, C]
      exact (continuous_const.mul ((hgood ω hw).1.sub continuous_const)).sub
        (continuous_const.mul ((continuous_const.mul (hCc ω)).add (continuous_const.mul NNReal.continuous_coe)))
    · simp only [w, if_neg hw]; exact continuous_const
  have hgc (ω : Ω) : Continuous (g · ω) := by
    by_cases hw : ω ∈ E
    · simp only [g, if_pos hw]
      exact continuous_const.sub (hgood ω hw).1
    · simp only [g, if_neg hw]; exact continuous_const
  have hY (ω : Ω) (hw : ω ∈ E) (u : ℝ≥0) :
      g u ω = 2 * π - X ω (s + u) := if_pos hw
  have hnc (ω : Ω) (hw : ω ∈ E) (u : ℝ≥0) : noCollisionTime (fun v => g v ω) u := by
    rw [show (fun v => g v ω) = fun v : ℝ≥0 => 2 * π - X ω (s + v) from funext (hY ω hw)]
    exact N21_3.noCollisionTime_reflect ((hgood ω hw).2.2.1 u)
  have hcot (ω : Ω) (hw : ω ∈ E) (u : ℝ≥0) : cotInt (fun v => g v ω) u = -cotInt (fun v => X ω (s + v)) u := by
    simp only [cotInt, hY ω hw, N21_3.cot_two_pi_sub, intervalIntegral.integral_neg]
  have hwEq (ω : Ω) (hw : ω ∈ E) (u : ℝ≥0) :
      w u ω = Real.sqrt q * β u ω + q * (-μ) * u - ρ / 2 * cotInt (fun v => g v ω) u := by
    rw [show w u ω = G u ω from if_pos hw]
    change relativeDriver q ρ μ B s u ω = _
    rw [relativeDriver_eq_phaseDriver q ρ μ 0 B s u ω,
      phaseDriver_delta (θ := 0) hρ (hgood ω hw) u, hcot ω hw u]
    dsimp [β, C, entranceFuture, X]
    ring
  have hpath (ω : Ω) (hw : ω ∈ E) : GoodPath q (-μ) ρ (rp w ω) (rp g ω) (rp β ω) := by
    have hw₀ : w 0 ω = 0 := by simp [w, hw, G, relativeDriver, C, entranceFuture]
    refine ⟨fun r hr => ?_, fun r hr => ?_⟩
    · simpa only [rp, Real.toNNReal_zero, hw₀, zero_add, Real.coe_toNNReal _ hr, cotInt, kg] using hwEq ω hw r.toNNReal
    · have hc := GapContraction.intervalIntegrable_cot (hgc ω) (hnc ω hw r.toNNReal)
      change IntervalIntegrable (fun v : ℝ => Real.cot (g v.toNNReal ω / 2)) volume 0 r
      simpa only [Real.coe_toNNReal _ hr] using hc
  have hgap (ω : Ω) (hw : ω ∈ E) (T : ℝ) (hT : 0 ≤ T) : GapOn (rp w ω) (rp g ω) T := by
    have hw₀ : w 0 ω = 0 := by simp [w, hw, G, relativeDriver, C, entranceFuture]
    refine ⟨continuous_rp hgc ω, fun r => ?_, fun r hr => ?_, ?_, (hpath ω hw).gi T hT, ?_⟩
    · rw [rp, hY ω hw]
      exact ⟨by linarith [((hgood ω hw).2.1 r.toNNReal).2], by linarith [((hgood ω hw).2.1 r.toNNReal).1]⟩
    · simp only [rp, Real.toNNReal_zero, kg]
      change g r.toNNReal ω = g 0 ω - (w r.toNNReal ω - w 0 ω) +
        ∫ v in (0 : ℝ)..r, Real.cot (g v.toNNReal ω / 2)
      have hi : (∫ v in (0 : ℝ)..r, Real.cot (g v.toNNReal ω / 2)) = cotInt (fun u => g u ω) r.toNNReal := by
        simp only [cotInt, Real.coe_toNNReal _ hr.1]
      rw [hi, hY ω hw r.toNNReal, hY ω hw 0, hw₀, hwEq ω hw r.toNNReal, hcot ω hw]
      have h := (hgood ω hw).2.2.2 r.toNNReal
      change X ω (s + (r.toNNReal : ℝ)) = X ω s - Real.sqrt q * C r.toNNReal ω - q * μ * r.toNNReal +
        (ρ + 2) / 2 * cotInt (fun v => X ω (s + v)) r.toNNReal at h
      rw [h]
      simp only [β, NNReal.coe_zero, add_zero]
      ring
    · have ha := (hnc ω hw T.toNNReal).1
      rw [Real.coe_toNNReal _ hT, ae_restrict_iff' measurableSet_Icc] at ha
      exact ha
    · simpa only [rp, Real.coe_toNNReal _ hT] using ChartRad.intervalIntegrable_csc (hgc ω) (hnc ω hw T.toNNReal)
  filter_upwards [ae_winTraced_of_equations hq hρ hwm hwc hgm hgc hβ hβc hβ0 hE0 hEa hpath hgap hT z, hEa]
    with ω hω hEω havoid
  have hw₀ : w 0 ω = 0 := by simp [w, hEω, G, relativeDriver, C, entranceFuture]
  have h := hω (by simpa [hw₀, g, hEω] using havoid)
  have he : (fun u => w u ω) = (fun u => G u ω) := funext fun u => if_pos hEω
  rwa [he] at h

end IGBlueprint.Lib.N20_0
