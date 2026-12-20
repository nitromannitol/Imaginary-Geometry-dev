import IGBlueprint.Lib.N21_1RestartGridClip

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N2_2Ito IGBlueprint.Lib.N2_2Avg

/-- The overlap length of two finite intervals before the lifetime. -/
def restartOverlap {Ω : Type} (τ : Ω → ℝ≥0∞) (ω : Ω) (s t s' t' : ℝ≥0) : ℝ :=
  clockA τ (max (max s s') (min t t')) ω - clockA τ (max s s') ω

/-- The actual clipped overlap is continuous as a function of the four
finite endpoints, including when the underlying lifetime is infinite. -/
theorem continuous_restartOverlap {Ω : Type} (τ : Ω → ℝ≥0∞) (ω : Ω) :
    Continuous (fun p : ℝ≥0 × ℝ≥0 × ℝ≥0 × ℝ≥0 => restartOverlap τ ω p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hc : Continuous fun t : ℝ≥0 => clockA τ t ω := by
    by_cases h : τ ω=⊤
    · have he : (fun t : ℝ≥0 => clockA τ t ω)=fun t : ℝ≥0 => (t:ℝ) := by
        funext t; simp [clockA,h]
      rw [he]; exact NNReal.continuous_coe
    · let t := (τ ω).toNNReal
      have ht : (t:ℝ≥0∞)=τ ω := ENNReal.coe_toNNReal h
      have he : (fun t' : ℝ≥0 => clockA τ t' ω)=fun t' : ℝ≥0 => min (t':ℝ) (t:ℝ) := by
        funext t'
        simp [clockA,← ht,ENNReal.toReal_min]
      rw [he];fun_prop
  unfold restartOverlap
  exact (hc.comp ((continuous_fst.max continuous_snd.snd.fst).max (continuous_snd.fst.min continuous_snd.snd.snd))).sub
    (hc.comp (continuous_fst.max continuous_snd.snd.fst))

/-- Length bounds for the clipped overlap. -/
theorem restartOverlap_bound {Ω : Type} (τ : Ω → ℝ≥0∞) (ω : Ω) {s t s' t' : ℝ≥0} (hst : s≤t) :
    0≤restartOverlap τ ω s t s' t' ∧ restartOverlap τ ω s t s' t'≤(t:ℝ)-s := by
  unfold restartOverlap
  rw [clockA_overlap]
  refine ⟨ENNReal.toReal_nonneg,?_⟩
  rw [← Real.volume_real_Ioc_of_le (NNReal.coe_le_coe.2 hst)]
  exact measureReal_mono (inter_subset_left.trans inter_subset_left) (by simp [Real.volume_Ioc])

/-- The integral of two constant interval coefficients is their product
times the clipped overlap. -/
theorem integral_intervalCoeff_mul {Ω : Type} (τ : Ω → ℝ≥0∞) (ω : Ω)
    (s t s' t' : ℝ≥0) (c d : ℝ) :
    ∫ u in below τ ω, (Ioc (s:ℝ) (t:ℝ)).indicator (fun _ => c) u *
        (Ioc (s':ℝ) (t':ℝ)).indicator (fun _ => d) u = c*d*restartOverlap τ ω s t s' t' := by
  have he : (fun u => (Ioc (s:ℝ) (t:ℝ)).indicator (fun _ => c) u *
      (Ioc (s':ℝ) (t':ℝ)).indicator (fun _ => d) u) =
        (Ioc (s:ℝ) (t:ℝ)∩Ioc (s':ℝ) (t':ℝ)).indicator (fun _ => c*d) := by
    funext u
    by_cases h : u∈Ioc (s:ℝ) (t:ℝ) <;> by_cases h' : u∈Ioc (s':ℝ) (t':ℝ) <;> simp [h,h']
  rw [he,setIntegral_indicator (measurableSet_Ioc.inter measurableSet_Ioc),integral_const,
    measureReal_def,Measure.restrict_apply_univ,smul_eq_mul,mul_comm,inter_comm (below τ ω),← measureReal_def,← clockA_overlap]
  rfl

end IGBlueprint.Lib.N21_1Pair
