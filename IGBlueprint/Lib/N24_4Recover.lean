import IGBlueprint.Lib.N24_4Skew

/-! Recover a shifted noise sample from each family of cuts separately. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal
namespace IGBlueprint.Lib.N24_4
open N20_0
open QuantumZipper.RS QuantumZipper.StrongMarkov
local instance : Fact (0 < fullTurn) := ⟨by unfold fullTurn; linarith [Real.pi_pos]⟩

theorem read_from_past (q ρ μ d : ℝ) :
    Measurable[⨆ t, phasePastSpace q ρ μ t] (shiftEntranceSample q ρ μ d) := by
  have hm (t : ℝ) : Measurable[⨆ t, phasePastSpace q ρ μ t] (phasePast q ρ μ t) :=
    Measurable.of_comap_le (le_iSup (phasePastSpace q ρ μ) t)
  letI : MeasurableSpace EntranceSample := ⨆ t, phasePastSpace q ρ μ t
  refine (measurable_halfPaths.comp (Measurable.of_eval fun u => ?_)).prodMk (hm d).snd
  let s := max (d+u) d
  have hh := ((measurable_pi_apply (d+u)).comp (hm s).fst).sub
    ((measurable_pi_apply d).comp (hm s).fst)
  simpa only [Pi.sub_def,Function.comp_def,phasePast,pastNoiseRead,s,
    min_eq_right (le_max_left (d+u) d),min_eq_right (le_max_right (d+u) d),
    sub_sub_sub_cancel_right,shiftedNoise] using hh

theorem read_from_future (q ρ μ d : ℝ) :
    Measurable[⨆ t, observed (phaseFuture q ρ μ t)] (shiftEntranceSample q ρ μ d) := by
  have hm (t : ℝ) :
      Measurable[⨆ t, observed (phaseFuture q ρ μ t)] (phaseFuture q ρ μ t) :=
    Measurable.of_comap_le (le_iSup (fun u => observed (phaseFuture q ρ μ u)) t)
  letI : MeasurableSpace EntranceSample := ⨆ t, observed (phaseFuture q ρ μ t)
  refine (measurable_halfPaths.comp (Measurable.of_eval fun u => ?_)).prodMk (hm d).fst
  let s := min (d+u) d
  have he (v : ℝ) (hv : s ≤ v) : s + ((v-s).toNNReal : ℝ) = v := by
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr hv)]
    ring
  have hh := ((measurable_pi_apply (d+u-s).toNNReal).comp (hm s).snd).sub
    ((measurable_pi_apply (d-s).toNNReal).comp (hm s).snd)
  simpa only [Pi.sub_def,Function.comp_def,phaseFuture,noiseAhead,entranceFuture,
    he (d+u) (min_le_left _ _),he d (min_le_right _ _),
    sub_sub_sub_cancel_right,shiftedNoise] using hh

end IGBlueprint.Lib.N24_4
