import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.Lib.N29_7FinSlit
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.Lib.N76_1FinRefl
import IGBlueprint.S76WeldingData
import MoT.S11U

/-!
# Section 9, the join, part A: the limit does not see the pin (`12-inward.tex`, `eq:uniform`)

`soft`: a bounded reading `g(ω, t)` of the experiment with the additive constant `t`. If its means at `t = c - b` and at `t = -b` converge as
`b → ∞`, the two limits are equal, for each random `c`. (Both means are averaged over `b` uniform on `[N, 2N]`, and `S11U.uniform_shift_prod`.)
`inwardPair_circleRay`: `h¹` and the ray are the common experiment.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper.TV (tvDist tvDist_comm lintegral_le_lintegral_add_tvDist)
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk09

theorem tendsto_average {J : ℝ → ℝ≥0∞} {l : ℝ≥0∞} (h : Tendsto J atTop (𝓝 l)) :
    Tendsto (fun N : ℝ => ∫⁻ b, J b ∂(volume[|Icc N (2 * N)])) atTop (𝓝 l) := by
  have key : ∀ N₀ : ℝ, ∀ᶠ N in atTop, IsProbabilityMeasure (volume[|Icc N (2 * N)]) ∧
      ∀ᵐ b ∂(volume[|Icc N (2 * N)]), N₀ ≤ b := by
    intro N₀
    filter_upwards [eventually_ge_atTop (max N₀ 1)] with N hN
    refine ⟨S11U.isProb_uniform (by linarith [le_max_right N₀ 1]), ?_⟩
    filter_upwards [ae_cond_mem measurableSet_Icc] with b hb
    exact (le_max_left _ _).trans (hN.trans hb.1)
  refine tendsto_order.2 ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨y, hxy, hyl⟩ := exists_between hx
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (h.eventually (lt_mem_nhds hyl))
    filter_upwards [key N₀] with N ⟨hp, hN⟩
    refine hxy.trans_le ?_
    calc y = ∫⁻ _, y ∂(volume[|Icc N (2 * N)]) := by simp
      _ ≤ _ := lintegral_mono_ae (hN.mono fun b hb => (hN₀ b hb).le)
  · obtain ⟨y, hly, hyx⟩ := exists_between hx
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds hly))
    filter_upwards [key N₀] with N ⟨hp, hN⟩
    refine lt_of_le_of_lt ?_ hyx
    calc _ ≤ ∫⁻ _, y ∂(volume[|Icc N (2 * N)]) := lintegral_mono_ae (hN.mono fun b hb => (hN₀ b hb).le)
      _ = y := by simp

/-- **The limit does not see the pin.** -/
theorem soft {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {g : Ω × ℝ → ℝ≥0∞} (hg : Measurable g)
    (hg1 : ∀ x, g x ≤ 1) {c : Ω → ℝ} (hc : AEMeasurable c P) {l₁ l₂ : ℝ≥0∞}
    (h₁ : Tendsto (fun b : ℝ => ∫⁻ ω, g (ω, c ω - b) ∂P) atTop (𝓝 l₁))
    (h₂ : Tendsto (fun b : ℝ => ∫⁻ ω, g (ω, -b) ∂P) atTop (𝓝 l₂)) : l₁ = l₂ := by
  set c' := hc.mk c with hc'
  have hm : Measurable c' := hc.measurable_mk
  have h₁' : Tendsto (fun b : ℝ => ∫⁻ ω, g (ω, c' ω - b) ∂P) atTop (𝓝 l₁) := by
    refine h₁.congr fun b => lintegral_congr_ae ?_
    filter_upwards [hc.ae_eq_mk] with ω hω
    rw [hω]
  let G : Ω × ℝ → ℝ≥0∞ := fun p => g (p.1, -p.2)
  have hG : Measurable G := hg.comp (measurable_fst.prodMk measurable_snd.neg)
  have hT : Measurable fun p : Ω × ℝ => (p.1, p.2 + (-c' p.1)) :=
    measurable_fst.prodMk (measurable_snd.add (hm.comp measurable_fst).neg)
  let tv : ℝ → ℝ≥0∞ := fun N => ∫⁻ ω, min 1 (ENNReal.ofReal (|(-c' ω)| / N)) ∂P
  have htv : Tendsto tv atTop (𝓝 0) := S11U.tendsto_uniform_bound (C := fun ω => -c' ω) hm.neg.aemeasurable
  have a1 := tendsto_average h₁'
  have a2 := tendsto_average h₂
  have cmp : ∀ᶠ N : ℝ in atTop,
      (∫⁻ b, ∫⁻ ω, g (ω, -b) ∂P ∂(volume[|Icc N (2 * N)])) ≤ (∫⁻ b, ∫⁻ ω, g (ω, c' ω - b) ∂P ∂(volume[|Icc N (2 * N)])) + tv N ∧
      (∫⁻ b, ∫⁻ ω, g (ω, c' ω - b) ∂P ∂(volume[|Icc N (2 * N)])) ≤ (∫⁻ b, ∫⁻ ω, g (ω, -b) ∂P ∂(volume[|Icc N (2 * N)])) + tv N := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    have := S11U.isProb_uniform hN
    have hle := S11U.uniform_shift_prod (Λ := P) (δ := fun ω => -c' ω) hm.neg hN
    have e1 : ∫⁻ p, G p ∂(P.prod (volume[|Icc N (2 * N)])) = ∫⁻ b, ∫⁻ ω, g (ω, -b) ∂P ∂(volume[|Icc N (2 * N)]) :=
      lintegral_prod_symm _ hG.aemeasurable
    have e2 : ∫⁻ p, G p ∂((P.prod (volume[|Icc N (2 * N)])).map fun p => (p.1, p.2 + (-c' p.1))) =
        ∫⁻ b, ∫⁻ ω, g (ω, c' ω - b) ∂P ∂(volume[|Icc N (2 * N)]) := by
      rw [lintegral_map hG hT]
      refine (lintegral_prod_symm (fun p : Ω × ℝ => G (p.1, p.2 + (-c' p.1))) (hG.comp hT).aemeasurable).trans ?_
      refine lintegral_congr fun b => lintegral_congr fun ω => ?_
      show g (ω, -(b + -c' ω)) = _
      congr 2; ring
    rw [← e1, ← e2]
    refine ⟨(lintegral_le_lintegral_add_tvDist hG fun x => hg1 _).trans (add_le_add_right hle _), ?_⟩
    refine (lintegral_le_lintegral_add_tvDist hG fun x => hg1 _).trans (add_le_add_right ?_ _)
    rw [tvDist_comm]; exact hle
  refine le_antisymm ?_ ?_
  · simpa using le_of_tendsto_of_tendsto a1 (a2.add htv) (cmp.mono fun _ h => h.2)
  · simpa using le_of_tendsto_of_tendsto a2 (a1.add htv) (cmp.mono fun _ h => h.1)

end MoT.Sk09
