import IGBlueprint.Lib.N80_3FinPts
import IGBlueprint.Lib.N40_4FinAsm
import IGBlueprint.Lib.N22_1FinRsQ

/-!
# Node 80.3: restart of the success probability, and tails of a centred normal variable

`restart_lower`: if with probability `c` the cut grown to the level `u` contains a sure event of probability `ε`, the success probability of
the first cut is at least `ε * c`. This is the first clause of `restarts` with the field law of `grows`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N80_3Fin

open IGBlueprint

variable {p : PairParameters} {I : AnnularCut} {u : ℝ}

theorem restart_lower [IsFiniteMeasure (I.gaussian p)] (hg : I.grows p u (I.unselectedGrowth p u)) (hr : I.restarts p u)
    {ε c : ℝ≥0∞} {S : Set (Fld I.window)}
    (hS : ∀ᵐ h ∂I.gaussian p, h ∈ S → (I.unselectedGrowth p u h).separated ∧ Sure p (I.unselectedGrowth p u h) ε)
    (hc : c ≤ I.gaussian p S) : ε * c ≤ I.successProbability p := by
  have std : StandardBorelSpace (Fld I.window) := LQGMetric.standardBorelSpace_distOn I.window
  obtain ⟨K, hK, hR⟩ := N40_4Fin.cond_and hg.2.2 hr.1
  set P := I.gaussian p
  set F := I.unselectedGrowth p u
  set T := {h | I.crossing (I.experiment p h)} with hT
  set B := toMeasurable P T
  have hB : MeasurableSet B := measurableSet_toMeasurable _ _
  have hm : AEMeasurable (fun ω => K (F ω) B) P :=
    ((Measure.measurable_coe hB).comp_aemeasurable hK.2.2.1).comp_aemeasurable hK.1
  have e1 : I.successProbability p = ∫⁻ ω, K (F ω) B ∂P := by
    have h1 := hK.2.2.2.2 univ B MeasurableSet.univ hB
    simp only [mem_univ, true_and, preimage_univ, Measure.restrict_univ, id] at h1
    rw [← h1]
    exact (measure_toMeasurable T).symm
  have h2 : ∀ᵐ ω ∂P, ω ∈ S → ε ≤ K (F ω) B := by
    filter_upwards [hS, ae_of_ae_map hK.1 hR] with ω h3 ⟨⟨h4, _⟩, h5⟩ hω
    obtain ⟨hs, G, hG, hε, hc⟩ := h3 hω
    have h6 := h5 hs
    rw [← h4.2] at hε hc
    rw [Measure.map_apply_of_aemeasurable h4.1 hG] at hε
    refine hε.trans (measure_mono_ae ?_)
    filter_upwards [h6, ae_of_ae_map h4.1 hc] with h h7 h8 h9
    exact subset_toMeasurable _ _ (h7.2 (h8 h9))
  rw [e1]
  refine le_trans ?_ (mul_meas_ge_le_lintegral₀ hm ε)
  exact mul_le_mul_right (hc.trans (measure_mono_ae h2)) ε

/-- A centred normal law with positive variance comes from a measurable variable on a probability space. -/
theorem prob_of_normal {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ} {m v : ℝ} (h : NormalAt (P.map f) m v)
    (hv : 0 < v) : AEMeasurable f P ∧ IsProbabilityMeasure P := by
  have hf : AEMeasurable f P := by
    by_contra hf
    obtain ⟨h1, -, h3⟩ := h
    by_cases h0 : P = 0
    · subst h0; exact hf aemeasurable_zero_measure
    · rw [Measure.map_of_not_aemeasurable_of_ne_zero hf h0] at h3
      have h4 := congrArg norm (h3 1)
      rw [integral_dirac] at h4
      unfold cis charGaussian at h4
      rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp] at h4
      have h5 := h4.symm
      rw [Real.exp_eq_one_iff] at h5
      simp at h5
      linarith
  refine ⟨hf, ⟨?_⟩⟩
  have := h.1.measure_univ
  rwa [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ, preimage_univ] at this

theorem normal_eq {μ : Measure ℝ} {m v : ℝ} (h : NormalAt μ m v) : μ = gaussianReal m v.toNNReal := by
  have := h.1
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply_real, charFun_gaussianReal]
  have h1 := h.2.2 t
  unfold cis charGaussian at h1
  push_cast at h1
  rw [h1]
  congr 1
  rw [Real.coe_toNNReal _ h.2.1]
  ring

/-- **Tail** of a centred normal variable with variance at most 1. -/
theorem normal_tail {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ} {v : ℝ} (h : NormalAt (P.map f) 0 v)
    (hv : 0 < v) (hv1 : v ≤ 1) {k : ℝ} (hk : 0 < k) : P {ω | k ≤ |f ω|} ≤ ENNReal.ofReal (1 / k ^ 2) := by
  obtain ⟨hf, hP⟩ := prob_of_normal h hv
  have e := normal_eq h
  have h1 : MemLp id 2 (gaussianReal 0 v.toNNReal) := memLp_id_gaussianReal 2
  have h2 : MemLp f 2 P := by
    have := (memLp_map_measure_iff (f := f) (g := id) aestronglyMeasurable_id hf).1 (e ▸ h1)
    simpa using this
  have h3 : P[f] = 0 := by
    have h4 := integral_map hf (f := fun x : ℝ => x) aestronglyMeasurable_id
    rw [e, integral_id_gaussianReal] at h4
    exact h4.symm
  have h5 : Var[f; P] = v := by
    have h6 := variance_map (X := id) (Y := f) (μ := P) aemeasurable_id hf
    rw [e, variance_id_gaussianReal, Real.coe_toNNReal _ hv.le] at h6
    exact h6.symm
  have h7 := meas_ge_le_variance_div_sq h2 hk
  rw [h3, h5] at h7
  simp only [sub_zero] at h7
  exact h7.trans (ENNReal.ofReal_le_ofReal (by gcongr))

end IGBlueprint.Lib.N80_3Fin
