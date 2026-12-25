import QuantumZipper.Proofs.Section5.TVLocal
import Mathlib

/-!
# 11.P2, part A: total variation of a mixture

If for almost every value `u` of a random variable the conditional laws tend to `W` in total variation, so do the unconditional laws. No measurability
of `u ↦ tvDist` is used: one event for each `n` is enough.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper.TV (tvDist le_tvDist le_tvDist' tvDist_le_one)
open scoped NNReal ENNReal

namespace MoT.S11P

/-- The difference of two numbers in `[0,∞]`. -/
def gap (a b : ℝ≥0∞) : ℝ≥0∞ := (a - b) ⊔ (b - a)

theorem gap_le {Y : Type} [MeasurableSpace Y] {μ ν : Measure Y} {s : Set Y} (hs : MeasurableSet s) : gap (μ s) (ν s) ≤ tvDist μ ν :=
  sup_le (le_tvDist hs) (le_tvDist' hs)

/-- One event is nearly optimal. -/
theorem exists_event {Y : Type} [MeasurableSpace Y] (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ s, MeasurableSet s ∧ tvDist μ ν ≤ gap (μ s) (ν s) + ε := by
  rcases eq_or_ne (tvDist μ ν) 0 with h0 | h0
  · exact ⟨univ, MeasurableSet.univ, by rw [h0]; exact zero_le⟩
  have h1 : tvDist μ ν - ε < tvDist μ ν := ENNReal.sub_lt_self (ne_top_of_le_ne_top ENNReal.one_ne_top tvDist_le_one) h0 hε
  obtain ⟨s, hs⟩ := lt_iSup_iff.1 (show tvDist μ ν - ε < ⨆ (s : Set Y) (_ : MeasurableSet s), (μ s - ν s) ⊔ (ν s - μ s) from h1)
  obtain ⟨hm, hs⟩ := lt_iSup_iff.1 hs
  exact ⟨s, hm, tsub_le_iff_right.1 hs.le⟩

theorem gap_lintegral {E : Type} [MeasurableSpace E] {ν : Measure E} [IsProbabilityMeasure ν] {f : E → ℝ≥0∞} (hf : Measurable f) (c : ℝ≥0∞) :
    gap (∫⁻ u, f u ∂ν) c ≤ ∫⁻ u, gap (f u) c ∂ν := by
  have hc : ∫⁻ _, c ∂ν = c := by simp
  refine sup_le ?_ ?_
  · rw [tsub_le_iff_right]
    calc ∫⁻ u, f u ∂ν ≤ ∫⁻ u, (gap (f u) c + c) ∂ν := lintegral_mono fun u => tsub_le_iff_right.1 le_sup_left
      _ = _ := by rw [lintegral_add_right _ measurable_const, hc]
  · rw [tsub_le_iff_right]
    calc c = ∫⁻ _, c ∂ν := hc.symm
      _ ≤ ∫⁻ u, (gap (f u) c + f u) ∂ν := lintegral_mono fun u => tsub_le_iff_right.1 le_sup_right
      _ = _ := lintegral_add_right _ hf

/-- **Mixtures.** -/
theorem tv_mix {E Y : Type} [MeasurableSpace E] [MeasurableSpace Y] {ν : Measure ℝ} [IsProbabilityMeasure ν] {κ : Kernel ℝ E} [IsMarkovKernel κ]
    {W : Measure Y} [IsProbabilityMeasure W] {g : ℕ → ℝ × E → Y} (hg : ∀ n, Measurable (g n))
    (h : ∀ᵐ u ∂ν, Tendsto (fun n => tvDist ((κ u).map fun e => g n (u, e)) W) atTop (𝓝 0)) :
    Tendsto (fun n => tvDist ((ν ⊗ₘ κ).map (g n)) W) atTop (𝓝 0) := by
  have hp : ∀ n, IsProbabilityMeasure ((ν ⊗ₘ κ).map (g n)) := fun n => inferInstance
  have hε : ∀ n : ℕ, ((n : ℝ≥0∞) + 1)⁻¹ ≠ 0 := fun n => ENNReal.inv_ne_zero.2 (by finiteness)
  choose s hs hb using fun n : ℕ => exists_event ((ν ⊗ₘ κ).map (g n)) W (hε n)
  set f : ℕ → ℝ → ℝ≥0∞ := fun n u => κ u (Prod.mk u ⁻¹' (g n ⁻¹' s n)) with hfd
  have hf : ∀ n, Measurable (f n) := fun n => Kernel.measurable_kernel_prodMk_left ((hg n) (hs n))
  have e1 : ∀ n, (ν ⊗ₘ κ).map (g n) (s n) = ∫⁻ u, f n u ∂ν := fun n => by
    rw [Measure.map_apply (hg n) (hs n), Measure.compProd_apply ((hg n) (hs n))]
  have e2 : ∀ n u, f n u = (κ u).map (fun e => g n (u, e)) (s n) := fun n u => by
    exact (Measure.map_apply ((hg n).comp measurable_prodMk_left) (hs n)).symm
  have hle : ∀ n u, gap (f n u) (W (s n)) ≤ tvDist ((κ u).map fun e => g n (u, e)) W := fun n u => by
    rw [e2]; exact gap_le (hs n)
  have hlim : Tendsto (fun n => ∫⁻ u, gap (f n u) (W (s n)) ∂ν) atTop (𝓝 0) := by
    have h2 := tendsto_lintegral_of_dominated_convergence (μ := ν) (F := fun n u => gap (f n u) (W (s n))) (f := fun _ => 0) (fun _ => 1)
      (fun n => ((hf n).sub_const _).sup (measurable_const.sub (hf n))) (fun n => Eventually.of_forall fun u => by
        have : IsProbabilityMeasure ((κ u).map fun e => g n (u, e)) := inferInstance
        exact (hle n u).trans tvDist_le_one) (by simp) (by
        filter_upwards [h] with u hu
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => zero_le) fun n => hle n u)
    simpa using h2
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    have := (tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_inv_nat_nhds_zero
    simpa using this
  have hsum := hlim.add hinv
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le) fun n => (hb n).trans ?_
  gcongr
  rw [e1]
  exact gap_lintegral (hf n) _

end MoT.S11P
