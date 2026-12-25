import IGBlueprint.S76QuantumData
import MoT.S04B2A

/-!
# B2, part D: the limit `ε ↓ 0` in the glued path
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real BoundedContinuousFunction

namespace MoT.S04B2

open S04L1 S04L2 QuantumZipper.Williams

/-- The first hits of levels which increase to `m` tend to the first hit of `-m`. -/
theorem tendsto_hit {m : ℝ} {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n) (ham : ∀ n, a n ≤ m) (ha : Tendsto a atTop (𝓝 m)) {w : HalfPath}
    (h0 : w 0 = 0) (hw : w ∈ Hits m) : Tendsto (fun n => hit (a n) w) atTop (𝓝 (hit m w)) := by
  have hle : ∀ n, w (hit (a n) w) = -a n ∧ hit (a n) w ≤ hit m w := by
    intro n
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' (zero_le : (0 : ℝ≥0) ≤ hit m w) w.continuous.continuousOn
      (show -a n ∈ Icc (w (hit m w)) (w 0) from ⟨by rw [at_hit hw]; linarith [ham n], by rw [h0]; linarith [ha0 n]⟩)
    exact ⟨at_hit ⟨t, ht0⟩, (csInf_le (OrderBot.bddBelow _) ht0 : hit (a n) w ≤ t).trans ht.2⟩
  rw [tendsto_order]
  refine ⟨fun s hs => ?_, fun s hs => Eventually.of_forall fun n => (hle n).2.trans_lt hs⟩
  obtain ⟨p, hp, hmin⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) s)).exists_isMinOn ⟨0, left_mem_Icc.2 zero_le⟩ w.continuous.continuousOn
  have hm0 : 0 ≤ m := (ha0 0).trans (ham 0)
  have hpm : -m < w p := by
    by_contra h
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' (zero_le : (0 : ℝ≥0) ≤ p) w.continuous.continuousOn
      (show -m ∈ Icc (w p) (w 0) from ⟨not_lt.1 h, by rw [h0]; linarith⟩)
    exact absurd ((csInf_le (OrderBot.bddBelow _) ht0 : hit m w ≤ t).trans (ht.2.trans hp.2)) (not_le.2 hs)
  filter_upwards [ha.eventually_const_lt (show -w p < m by linarith)] with n hn
  by_contra h
  have h1 : w p ≤ w (hit (a n) w) := hmin ⟨zero_le, not_lt.1 h⟩
  rw [(hle n).1] at h1
  linarith

/-- **Weak limit of the second part**, with parameters. -/
theorem tendsto_second (v c : ℝ) {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    [TopologicalSpace.PseudoMetrizableSpace Z] (F : Z × HalfPath →ᵇ ℝ≥0) {z : ℕ → Z} {z₀ : Z} (hz : Tendsto z atTop (𝓝 z₀)) {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ r, F (z n, r) ∂condPosFrom v c (e n)) atTop (𝓝 (∫⁻ r, F (z₀, r) ∂condPosFrom v c 0)) := by
  have h1 : Tendsto (fun n => (diracProba (z n)).prod (pm v (c, e n))) atTop (𝓝 ((diracProba z₀).prod (pm v (c, 0)))) := by
    refine (ProbabilityMeasure.continuous_prod.tendsto (diracProba z₀, pm v (c, 0))).comp (Tendsto.prodMk_nhds ?_ ?_)
    · exact (continuous_diracProba.tendsto z₀).comp hz
    · exact ((continuous_pm v).tendsto (c, 0)).comp (tendsto_const_nhds.prodMk_nhds he)
  have h2 := ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1 h1 F
  have hF : Measurable fun p : Z × HalfPath => (F p : ℝ≥0∞) := F.continuous.measurable.coe_nnreal_ennreal
  have h3 : ∀ (y : Z) (x : ℝ), ∫⁻ p, F p ∂((diracProba y).prod (pm v (c, x)) : ProbabilityMeasure (Z × HalfPath)).toMeasure =
      ∫⁻ r, F (y, r) ∂condPosFrom v c x := by
    intro y x
    have := isProbabilityMeasure' v c x
    show ∫⁻ p, F p ∂(Measure.dirac y).prod (condPosFrom v c x) = _
    rw [lintegral_prod _ hF.aemeasurable, lintegral_dirac' _ hF.lintegral_prod_right']
  simpa only [h3] using h2

end MoT.S04B2
