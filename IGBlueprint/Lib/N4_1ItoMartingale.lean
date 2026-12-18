import MathFin.Probability.Martingales.MartingaleSetIntegral
import IGBlueprint.Lib.N4_1ItoCube
import IGBlueprint.Lib.N4_1ItoGrid
import IGBlueprint.Lib.N4_1ItoTest

/-! Martingale identification for a bounded stopped observable by two
predictable coefficients and a pathwise Taylor estimate. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace IGBlueprint.Lib.N4_1
open Semimart
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ}

theorem martingale_of_controlled_trades {M Q G D H : ℝ≥0 → Ω → ℝ} {α : ℝ → Ω → ℝ}
    {K L R B C J : ℝ} (hm : Martingale M 𝓕 P) (hk : ∀ t ω, |M t ω| ≤ K)
    (hc : ∀ ω, Continuous (M · ω))
    (hQ : Q = fun t ω => M t ω ^ 2 - ∫ u in (0 : ℝ)..t, α u ω)
    (hq : Martingale Q 𝓕 P) (hα0 : ∀ u ω, 0 ≤ α u ω) (hαK : ∀ u ω, α u ω ≤ K)
    (hαm : ∀ ω, Measurable (α · ω)) (hd : StronglyAdapted 𝓕 D) (hh : StronglyAdapted 𝓕 H)
    (hdL : ∀ t ω, |D t ω| ≤ L) (hhR : ∀ t ω, |H t ω| ≤ R)
    (hg : StronglyAdapted 𝓕 G) (hj : 0 ≤ J) (hgJ : ∀ t ω, |G t ω| ≤ J)
    (hb : 0 ≤ B) (h : ∀ᵐ ω ∂P, ControlledTrades M Q D H G C B ω) :
    Martingale G 𝓕 P := by
  have hi (t) : Integrable (G t) P :=
    integrable_of_abs_le ((hg t).mono (𝓕.le t)).measurable (hgJ t)
  refine martingale_iff_setIntegral_eq.2 ⟨hg,hi,?_⟩
  intro s t hst A hA
  obtain ⟨hi',hl⟩ := scalar_cube hm hk hc (hQ ▸ hq) hα0 hαK hαm hst C
  refine trade_test hm hq hd hh hdL hhR hi hst hi' hl
    (show 0 ≤ J+J+B*B by positivity) ?_ (h.mono fun _ hω => grid_trade_limit hb hst hω) A hA
  intro n
  filter_upwards [h] with ω hω
  by_cases hn : n = 0
  · subst n
    simp only [trade,cubeSum,Finset.range_zero,Finset.sum_empty,mul_zero,add_zero,sub_zero,zero_add]
    exact ((abs_sub _ _).trans (add_le_add (hgJ t ω) (hgJ s ω))).trans
      (le_add_of_nonneg_right (mul_self_nonneg _))
  obtain ⟨V,hV,hstep,-⟩ := hω
  have hle : B * (V t - V s) ≤ J+J+B*B :=
    (mul_le_mul_of_nonneg_left (hV _ _ hst).2 hb).trans (le_add_of_nonneg_left (add_nonneg hj hj))
  exact (grid_trade_bound (L := V) (C := C) (e := B) (M := M) (Q := Q) (G := G)
    (D := D) (H := H) (ω := ω) hst hn (fun i _ => hstep _ _ (grid_mono n (Nat.le_succ i)))).trans
    (add_le_add le_rfl hle)

end IGBlueprint.Lib.N4_1
