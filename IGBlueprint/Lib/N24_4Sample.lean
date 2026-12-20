import IGBlueprint.Lib.N24_4AllCuts
import IGBlueprint.Lib.N24_4Recover

/-! Shift both events once, then read them from opposite families of cuts. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal
namespace IGBlueprint.Lib.N24_4
open N20_0
open QuantumZipper.RS QuantumZipper.StrongMarkov
local instance : Fact (0 < fullTurn) := ⟨by unfold fullTurn; linarith [Real.pi_pos]⟩

theorem mix_sample {W : Measure CPath} [IsProbabilityMeasure W]
    (hB : IsBrownianReal RadTransfer.canonBM0 W) (hW : ∀ᵐ f ∂W, f.1 0 = 0)
    {q ρ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (μ : ℝ) {d : ℝ} (hd : 0 < d)
    {A B : Set EntranceSample} (hA : MeasurableSet A) (hD : MeasurableSet B) :
    let P := (W.prod W).prod circleAngleLaw
    Tendsto (corr P (shiftEntranceSample q ρ μ d) A B)
      atTop (𝓝 (P.real A * P.real B)) := by
  intro P
  let T := shiftEntranceSample q ρ μ d
  have := circleAngleLaw_probability
  have ht : Measurable T := measurable_shiftEntranceSample q ρ μ d
  have hp : P.map T = P := map_shiftEntranceSample_eq hB hW q ρ μ d
  have he {S : Set EntranceSample} (hS : MeasurableSet S) : P.real (T ⁻¹' S) = P.real S :=
    real_preimage_iterate ht hp 1 hS
  have h : Tendsto (corr P T (T ⁻¹' A) (T ⁻¹' B)) atTop
      (𝓝 (P.real (T ⁻¹' A) * P.real (T ⁻¹' B))) :=
    mix_all_cuts hB hW hq hρ μ hd (read_from_past q ρ μ d hA) (read_from_future q ρ μ d hD)
  rw [he hA,he hD] at h
  refine h.congr fun n => ?_
  have hpre : T^[n] ⁻¹' (T ⁻¹' B) = T ⁻¹' (T^[n] ⁻¹' B) := by
    ext x
    simp only [mem_preimage,← Function.iterate_succ_apply',← Function.iterate_succ_apply]
  unfold corr
  rw [hpre,← preimage_inter,he (hA.inter ((ht.iterate n) hD))]

end IGBlueprint.Lib.N24_4
