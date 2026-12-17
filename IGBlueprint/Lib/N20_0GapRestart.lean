import IGBlueprint.Lib.N20_0CausalGap
import IGBlueprint.Lib.N20_0RandomGap

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N20_0

open OneRad OneLaw RadTransfer QuantumZipper.RS

/-- The limiting gap continues from its value at each real deterministic cut
by the actual future Brownian increments. -/
theorem ae_entranceGap_goodFrom {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) {B : ℝ → Ω → ℝ}
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous (fun t => B t ω))
    (hB : ∀ n, IsBrownianReal (entranceIncrement B n) P) (s : ℝ) :
    ∀ᵐ ω ∂P, GoodGap q ρ μ (entranceGap q ρ μ B ω s) (fun u => entranceFuture B s u ω)
      (fun u : ℝ≥0 => entranceGap q ρ μ B ω (s + u)) := by
  let C := entranceFuture B s
  have hC := isBrownianReal_entranceFuture hB s
  have hCm (u : ℝ≥0) : Measurable (C u) := (hBm _).sub (hBm _)
  have hCc (ω : Ω) : Continuous (fun u => C u ω) :=
    ((hBc ω).comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const
  have hC₀ (ω : Ω) : C 0 ω = 0 := by simp [C, entranceFuture]
  let H := toCPath C hCc
  have hHm := measurable_toCPath hCm hCc
  let Z (ω : Ω) := entranceGap q ρ μ B ω s
  have hZm : Measurable Z := (measurable_pi_apply s).comp (measurable_entranceGap hρ hBm hBc)
  have hI₀ := indep_entranceGap_future (q := q) (μ := μ) hρ hBm hBc hB s
  have hI : IndepFun Z H P := by
    let m : MeasurableSpace Ω := observed (fun ω t => C t ω)
    have ho : @Measurable Ω CPath m _ H := by
      letI : MeasurableSpace Ω := m
      have hm : Measurable (fun ω t => C t ω) := Measurable.of_comap_le le_rfl
      exact measurable_toCPath (fun u => (measurable_pi_apply u).comp hm) hCc
    rw [IndepFun_iff_Indep] at hI₀ ⊢
    exact indep_of_indep_of_le_right hI₀ ho.comap_le
  have hcanon (u : ℝ≥0) (ω : Ω) : canonBM0 u (H ω) = C u ω := by
    change C u ω - C 0 ω = C u ω
    rw [hC₀, sub_zero]
  have hH₀ : ∀ᵐ p ∂P.map H, p.1 0 = 0 :=
    (ae_map_iff hHm.aemeasurable (measurableSet_eq_fun (measurable_canonBM 0) measurable_const)).2
      (ae_of_all _ hC₀)
  have hCH := isBrownianReal_canonBM hC.toIsPreBrownianReal hCm hCc
  have hCH₀ : IsBrownianReal canonBM0 (P.map H) := by
    refine ⟨hCH.toIsPreBrownianReal.congr fun u => ?_, ae_of_all _ continuous_canonBM0⟩
    filter_upwards [hH₀] with p hp
    simp [canonBM, canonBM0, hp]
  have hG := ae_entranceGap_uniform (q := q) (μ := μ) hρ hBm hBc hB
  have hZ : ∀ᵐ ω ∂P, Z ω ∈ Icc 0 (2 * π) := hG.mono fun _ h => h.2.1 s
  have hY := ae_goodGap_indep (μ := μ) hq hρ hZm hHm hI hZ hCH₀
  filter_upwards [hY, hG, ae_entranceGapApprox_family (q := q) (μ := μ) hρ hBm hBc hB]
    with ω hY' hG' hX
  rw [show (fun t => canonBM0 t (H ω)) = (fun t => C t ω) from funext fun u => hcanon u ω] at hY'
  let Y := gapPath q ρ μ (Z ω) canonBM0 (H ω)
  have hY₀ : Y 0 = Z ω := by
    simpa only [NNReal.coe_zero, hC₀, mul_zero, sub_zero, cotInt_zero, add_zero] using hY'.2.2.2 0
  have hYeq : GapEq q ρ μ (fun u : ℝ≥0 => -B (s + u) ω - -B s ω) Y := by
    refine ⟨hY'.1, hY'.2.1 0, fun u => ⟨hY'.2.1 u, hY'.2.2.1 u, ?_⟩⟩
    have he : Y u = Z ω - Real.sqrt q * C u ω - q * μ * u + (ρ + 2) / 2 * cotInt Y u := hY'.2.2.2 u
    rw [he, hY₀]
    simp only [C, entranceFuture]
    ring
  have he := gapPullback_eq_solution_from hρ.le hX
    (fun t => (hG'.2.2 t).tendsto_at (mem_Ici.2 le_rfl)) hYeq hY₀
  rw [he]
  exact hY'

end IGBlueprint.Lib.N20_0
