import IGBlueprint.Lib.N21_3Punct
import IGBlueprint.Lib.N21_3Clopen
import QuantumZipper.Proofs.GFF.K3.DisjointUnion

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_3 QuantumZipper QuantumZipper.K3 InteractingSLE InteractingSLE.LocalSets LQGMetric

/-- Removal of a point does not change the dual Dirichlet norm of a
measure carried a positive distance from the point. No bounded-domain
hypothesis is needed. -/
theorem dualNormSq_remove_point {V : Set ℂ} (hV : IsOpen V) (z₀ : ℂ)
    {μ : Measure ℂ} {R : ℝ} (hR : 0 < R) (hμ : ∀ᵐ z∂μ,R ≤ ‖z-z₀‖) :
    dualNormSq V (zeroSpace V) μ=dualNormSq (V \ {z₀}) (zeroSpace (V \ {z₀})) μ := by
  have hV' : IsOpen (V \ {z₀}) := hV.sdiff isClosed_singleton
  apply le_antisymm _ (dualNormSq_zeroSpace_mono hV' sdiff_subset)
  let S := dualNormSq (V \ {z₀}) (zeroSpace (V \ {z₀})) μ
  change dualNormSq V (zeroSpace V) μ ≤ S
  unfold dualNormSq
  refine iSup₂_le fun f hf => ?_
  rw [dirichletEnergyOn_eq_energyC hf.1.2.2]
  set c := ∫ z, f z ∂μ with hc
  by_cases hc0 : c = 0
  · rw [hc0]; simp
  have hR0 : 0 < R := hR
  obtain ⟨B, hB⟩ := hf.1.2.1.exists_bound_of_continuous (hf.1.1.continuous)
  have hB' : ∀ x, |f x| ≤ B := fun x => by simpa [Real.norm_eq_abs] using hB x
  have hEf : 0 < energyC f := by rw [← dirichletEnergyOn_eq_energyC hf.1.2.2];exact hf.2
  -- the cut functions
  set r : ℕ → ℝ := fun n => R * Real.exp (-((n : ℝ) + 1)) / 2 with hr
  have hr0 : ∀ n, 0 < r n := fun n => by positivity
  have h2r : ∀ n, 2 * r n < R := fun n => by
    have : Real.exp (-((n : ℝ) + 1)) < 1 :=
      (Real.exp_lt_exp.2 (show -((n : ℝ) + 1) < 0 by linarith)).trans_eq Real.exp_zero
    simp only [hr]; nlinarith
  have hlog : ∀ n, Real.log (R / (2 * r n)) = (n : ℝ) + 1 := fun n => by
    have : R / (2 * r n) = Real.exp ((n : ℝ) + 1) := by
      simp only [hr]
      rw [show 2 * (R * Real.exp (-((n : ℝ) + 1)) / 2) = R * Real.exp (-((n : ℝ) + 1)) by ring,
        Real.exp_neg]
      field_simp
    rw [this, Real.log_exp]
  set g : ℕ → ℂ → ℝ := fun n x => logCutoff z₀ (r n) R x * f x with hg
  have hgφ : ∀ n, ∫ z, g n z ∂μ = c := fun n => by
    refine integral_congr_ae ?_
    filter_upwards [hμ] with z hz
    have hd : R ≤ ‖z-z₀‖ := hz
    simp only [hg, bubbleCutoff_logCutoff_eq_one z₀ (hr0 n) (h2r n) hd, one_mul]
  have hgmem : ∀ n, g n ∈ zeroSpace (V \ {z₀}) := fun n => by
    refine ⟨(contDiff_logCutoff z₀ (hr0 n) (h2r n)).mul hf.1.1, hf.1.2.1.mul_left, ?_⟩
    intro z hz
    refine ⟨hf.1.2.2 (tsupport_mul_subset_right hz), ?_⟩
    · rintro rfl
      refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hz
      filter_upwards [ball_mem_nhds z (by positivity : 0 < 2 * r n)] with y hy
      rw [mem_ball, dist_eq_norm] at hy
      simp only [hg, bubbleCutoff_logCutoff_eq_zero z (hr0 n) (h2r n) hy.le, zero_mul, Pi.zero_apply]
  have hgpos : ∀ n, 0 < energyC (g n) := fun n => by
    by_contra h
    have hE0 : energyC (g n) = 0 := le_antisymm (not_lt.1 h) (by unfold energyC; positivity)
    have hz := zeroSpace_eq_zero_of_energy_zero hV' (hgmem n).1 (hgmem n).2.1 (hgmem n).2.2 (by
      rw [energy_eq_of_tsupport_subset (hgmem n).2.2]; exact hE0)
    refine hc0 ?_
    rw [← hgφ n]
    refine integral_eq_zero_of_ae (.of_forall fun z => ?_)
    by_cases hzV : z ∈ V \ {z₀}
    · exact hz z hzV
    · exact image_eq_zero_of_notMem_tsupport (fun h => hzV ((hgmem n).2.2 h))
  -- for each `δ`, the bound with `(1 + δ) E(f)`
  have hδbound : ∀ δ : ℝ, 0 < δ → ENNReal.ofReal (c ^ 2 / ((1 + δ) * energyC f)) ≤ S := by
    intro δ hδ
    have hterm : ∀ n : ℕ, ENNReal.ofReal (c ^ 2 / ((1 + δ) * energyC f +
        (1 + δ⁻¹) * (B ^ 2 * logCutoffConst ^ 2 / ((n : ℝ) + 1)))) ≤ S := fun n : ℕ => by
      refine le_trans ?_ (le_iSup₂ (f := fun g (_ : g ∈ {g | g ∈ zeroSpace (V \ {z₀}) ∧
        0 < dirichletEnergyOn (V \ {z₀}) g}) => ENNReal.ofReal ((∫ z, g z ∂μ) ^ 2 / dirichletEnergyOn (V \ {z₀}) g)) (g n)
        ⟨hgmem n, by rw [dirichletEnergyOn_eq_energyC (hgmem n).2.2];exact hgpos n⟩)
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hgφ n,dirichletEnergyOn_eq_energyC (hgmem n).2.2]
      refine div_le_div_of_nonneg_left (sq_nonneg _) (hgpos n) ?_
      have := energyC_mul_logCutoff_le hf.1.1 hf.1.2.1 hB' z₀ (hr0 n) (h2r n) hδ
      rwa [hlog n] at this
    have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (c ^ 2 / ((1 + δ) * energyC f +
        (1 + δ⁻¹) * (B ^ 2 * logCutoffConst ^ 2 / ((n : ℝ) + 1))))) atTop
        (𝓝 (ENNReal.ofReal (c ^ 2 / ((1 + δ) * energyC f)))) := by
      refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
      have h1 : Tendsto (fun n : ℕ => B ^ 2 * logCutoffConst ^ 2 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      have h2 := (tendsto_const_nhds (x := (1 + δ) * energyC f)).add (h1.const_mul (1 + δ⁻¹))
      rw [mul_zero, add_zero] at h2
      exact tendsto_const_nhds.div h2 (by positivity)
    exact le_of_tendsto' hlim hterm
  -- let `δ → 0`
  have hlim : Tendsto (fun δ : ℝ => ENNReal.ofReal (c ^ 2 / ((1 + δ) * energyC f))) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (c ^ 2 / energyC f))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    have h : Tendsto (fun δ : ℝ => (1 + δ) * energyC f) (𝓝[>] 0) (𝓝 ((1 + 0) * energyC f)) :=
      ((continuous_const.add continuous_id).mul continuous_const).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    rw [add_zero, one_mul] at h
    exact tendsto_const_nhds.div h hEf.ne'
  exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun δ hδ => hδbound δ hδ)

end IGBlueprint.Lib.N21_2
