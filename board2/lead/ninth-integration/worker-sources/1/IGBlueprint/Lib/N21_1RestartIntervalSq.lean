import IGBlueprint.Lib.N21_1RestartIntervalSum

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N2_2Ito IGBlueprint.Lib.N2_2Avg

/-- The energy of a finite interval step is the finite sum of its
coefficient pairings against the clipped overlap lengths. -/
theorem restartIntervalStep_sq {Ω ι : Type} [Fintype ι] (τ : Ω → ℝ≥0∞)
    (s t : ι → Ω → ℝ≥0) (c : ι → Ω → ℝ) (ω : Ω) :
    ∫ u in below τ ω,(restartIntervalStep s t c ω u)^2 =
      ∑ i,∑ j,c i ω*c j ω*restartOverlap τ ω (s i ω) (t i ω) (s j ω) (t j ω) := by
  let f (i : ι) := (Ioc (s i ω:ℝ) (t i ω:ℝ)).indicator (fun _ => c i ω)
  have hf (i : ι) : MemLp (f i) 2 volume := by
    apply (memLp_indicator_iff_restrict measurableSet_Ioc).2
    haveI : IsFiniteMeasure (volume.restrict (Ioc (s i ω:ℝ) (t i ω:ℝ))) := ⟨by simp [Measure.restrict_apply_univ,Real.volume_Ioc]⟩
    exact memLp_const _
  have hfi (i j : ι) : Integrable (fun u => f i u*f j u) (volume.restrict (below τ ω)) :=
    ((hf i).integrable_mul (hf j)).integrableOn
  have he (u : ℝ) : restartIntervalStep s t c ω u ^ 2 = ∑ i,∑ j,f i u*f j u := by
    unfold restartIntervalStep
    rw [pow_two,Finset.sum_mul_sum]
  simp_rw [he]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hfi i j]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_finsetSum _ fun j _ => hfi i j]
  apply Finset.sum_congr rfl
  intro j hj
  exact integral_intervalCoeff_mul τ ω (s i ω) (t i ω) (s j ω) (t j ω) (c i ω) (c j ω)

/-- Finite interval energy is a measurable function of the endpoints,
coefficients and lifetime. -/
theorem measurable_restartIntervalStep_energy {Ω ι : Type} [Fintype ι] [MeasurableSpace Ω] {τ : Ω → ℝ≥0∞}
    (hτ : Measurable τ) {s t : ι → Ω → ℝ≥0} {c : ι → Ω → ℝ}
    (hs : ∀ i,Measurable (s i)) (ht : ∀ i,Measurable (t i)) (hc : ∀ i,Measurable (c i)) :
    Measurable fun ω => ∫ u in below τ ω,(restartIntervalStep s t c ω u)^2 := by
  simp_rw [restartIntervalStep_sq]
  apply Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  apply ((hc i).mul (hc j)).mul
  unfold restartOverlap clockA
  have hA {z : Ω → ℝ≥0} (hz : Measurable z) := ((measurable_coe_nnreal_ennreal.comp hz).min hτ).ennreal_toReal
  exact (hA (((hs i).max (hs j)).max ((ht i).min (ht j)))).sub (hA ((hs i).max (hs j)))

/-- Ceiling at the clipped finite grid horizon. -/
def restartRound (n : ℕ) (v : ℝ≥0) : ℝ≥0 :=
  gridT n (restartGridIndex n (min v (gridT n ((n+1)^2))))

theorem measurable_restartRound (n : ℕ) : Measurable (restartRound n) := by
  unfold restartRound restartGridIndex
  exact (measurable_of_countable (gridT n)).comp (Nat.measurable_ceil.comp ((NNReal.continuous_coe.measurable.comp (measurable_id.min measurable_const)).mul_const _))

theorem tendsto_restartRound (v : ℝ≥0) : Tendsto (fun n => restartRound n v) atTop (𝓝 v) := by
  apply (tendsto_restartGrid v).congr'
  have h : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually_ge_atTop (v:ℝ)] with n hn
  have he : v≤gridT n ((n+1)^2) := NNReal.coe_le_coe.1 (by rwa [coe_gridT,grid_sq])
  simp [restartRound,min_eq_left he]

/-- The energy of the rounded coefficients expressed as a finite sum. -/
theorem restartIntervalCoef_energy {Ω ι : Type} [Fintype ι] (τ : Ω → ℝ≥0∞)
    (s t : ι → Ω → ℝ≥0) (c : ι → Ω → ℝ) (hst : ∀ i ω,s i ω≤t i ω) (n : ℕ) (ω : Ω) :
    ∫ u in below τ ω,(stepC n (fun j => restartIntervalCoef s t c n j ω) u)^2 =
      ∑ i,∑ j,c i ω*c j ω*restartOverlap τ ω (restartRound n (s i ω)) (restartRound n (t i ω))
        (restartRound n (s j ω)) (restartRound n (t j ω)) := by
  simp_rw [restartIntervalCoef_step s t c hst n ω]
  exact restartIntervalStep_sq τ _ _ c ω

/-- Pointwise convergence of the finite interval energy, including
unbounded restarting times. -/
theorem tendsto_restartIntervalCoef_energy {Ω ι : Type} [Fintype ι] (τ : Ω → ℝ≥0∞)
    (s t : ι → Ω → ℝ≥0) (c : ι → Ω → ℝ) (hst : ∀ i ω,s i ω≤t i ω) (ω : Ω) :
    Tendsto (fun n => ∫ u in below τ ω,(stepC n (fun j => restartIntervalCoef s t c n j ω) u)^2) atTop
      (𝓝 (∫ u in below τ ω,(restartIntervalStep s t c ω u)^2)) := by
  have hterm (i j : ι) : Tendsto (fun n => c i ω*c j ω*restartOverlap τ ω (restartRound n (s i ω)) (restartRound n (t i ω))
      (restartRound n (s j ω)) (restartRound n (t j ω))) atTop
      (𝓝 (c i ω*c j ω*restartOverlap τ ω (s i ω) (t i ω) (s j ω) (t j ω))) := by
    have hclock : Continuous (fun v : ℝ≥0 => clockA τ v ω) := by
      by_cases h : τ ω=⊤
      · have he : (fun v : ℝ≥0 => clockA τ v ω)=fun v : ℝ≥0 => (v:ℝ) := by funext v; simp [clockA,h]
        rw [he]; exact NNReal.continuous_coe
      · let V := (τ ω).toNNReal
        have hV : (V:ℝ≥0∞)=τ ω := ENNReal.coe_toNNReal h
        have he : (fun v : ℝ≥0 => clockA τ v ω)=fun v : ℝ≥0 => min (v:ℝ) (V:ℝ) := by
          funext v; simp [clockA,← hV,ENNReal.toReal_min]
        rw [he];fun_prop
    have hA := (tendsto_restartRound (s i ω)).max (tendsto_restartRound (s j ω))
    have hB := hA.max ((tendsto_restartRound (t i ω)).min (tendsto_restartRound (t j ω)))
    have hOlim : Tendsto (fun n => restartOverlap τ ω (restartRound n (s i ω)) (restartRound n (t i ω))
        (restartRound n (s j ω)) (restartRound n (t j ω))) atTop (𝓝 (restartOverlap τ ω (s i ω) (t i ω) (s j ω) (t j ω))) := by
      unfold restartOverlap
      exact ((hclock.tendsto _).comp hB).sub ((hclock.tendsto _).comp hA)
    exact hOlim.const_mul _
  have hsum := tendsto_finsetSum (s := (Finset.univ : Finset ι)) (fun i _ =>
    tendsto_finsetSum (s := (Finset.univ : Finset ι)) (fun j _ => hterm i j))
  rw [restartIntervalStep_sq]
  exact hsum.congr (fun n => (restartIntervalCoef_energy τ s t c hst n ω).symm)

/-- Uniform finite interval energy bound after rounding. -/
theorem restartIntervalCoef_energy_bound {Ω ι : Type} [Fintype ι] (τ : Ω → ℝ≥0∞)
    {s t : ι → Ω → ℝ≥0} {c : ι → Ω → ℝ} (hst : ∀ i ω,s i ω≤t i ω) {W C : ℝ} (hW : 0≤W) (hC : 0≤C)
    (hw : ∀ i ω,(t i ω:ℝ)-(s i ω:ℝ)≤W) (hcb : ∀ i ω,|c i ω|≤C) (n : ℕ) (ω : Ω) :
    ‖∫ u in below τ ω,(stepC n (fun j => restartIntervalCoef s t c n j ω) u)^2‖ ≤ (Fintype.card ι:ℝ)^2*C^2*(W+1) := by
  have hO (i j : ι) : 0≤restartOverlap τ ω (restartRound n (s i ω)) (restartRound n (t i ω))
      (restartRound n (s j ω)) (restartRound n (t j ω)) ∧ restartOverlap τ ω (restartRound n (s i ω)) (restartRound n (t i ω))
      (restartRound n (s j ω)) (restartRound n (t j ω))≤W+1 := by
    have hst' : restartRound n (s i ω)≤restartRound n (t i ω) := gridT_mono n (restartGridIndex_mono n (min_le_min_right _ (hst i ω)))
    have h := restartOverlap_bound τ ω (s' := restartRound n (s j ω)) (t' := restartRound n (t j ω)) hst'
    exact ⟨h.1,h.2.trans ((restartGrid_width_le (hst i ω) n).trans (add_le_add (hw i ω) (restartGrid_mesh_le_one n)))⟩
  rw [Real.norm_eq_abs,restartIntervalCoef_energy τ s t c hst]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hterm (i j : ι) : |c i ω*c j ω*restartOverlap τ ω (restartRound n (s i ω)) (restartRound n (t i ω))
      (restartRound n (s j ω)) (restartRound n (t j ω))|≤C^2*(W+1) := by
    rw [abs_mul,abs_mul,abs_of_nonneg (hO i j).1,pow_two]
    exact mul_le_mul (mul_le_mul (hcb i ω) (hcb j ω) (abs_nonneg _) hC) (hO i j).2 (hO i j).1 (mul_nonneg hC hC)
  calc _ ≤ ∑ i : ι,∑ j : ι,C^2*(W+1) := Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hterm i j)
    _ = _ := by simp;ring

/-- The expected finite interval energy converges after rounding all
endpoints, since the widths are uniformly bounded and overlap is continuous. -/
theorem tendsto_restartIntervalStep_energy {Ω ι : Type} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {τ : Ω → ℝ≥0∞} (hτ : Measurable τ)
    {s t : ι → Ω → ℝ≥0} {c : ι → Ω → ℝ}
    (hs : ∀ i,Measurable (s i)) (ht : ∀ i,Measurable (t i)) (hc : ∀ i,Measurable (c i))
    (hst : ∀ i ω,s i ω≤t i ω) {W C : ℝ} (hW : 0≤W) (hC : 0≤C)
    (hw : ∀ i ω,(t i ω:ℝ)-(s i ω:ℝ)≤W) (hcb : ∀ i ω,|c i ω|≤C) :
    Tendsto (fun n => ∫ ω, (∫ u in below τ ω,(stepC n (fun j => restartIntervalCoef s t c n j ω) u)^2) ∂P)
      atTop (𝓝 (∫ ω, (∫ u in below τ ω,(restartIntervalStep s t c ω u)^2) ∂P)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ : Ω => (Fintype.card ι:ℝ)^2*C^2*(W+1))
    (fun n => ?_) (integrable_const _) (fun n => ae_of_all _ (restartIntervalCoef_energy_bound τ hst hW hC hw hcb n))
    (ae_of_all _ (tendsto_restartIntervalCoef_energy τ s t c hst))
  simp_rw [restartIntervalCoef_step s t c hst n]
  exact (measurable_restartIntervalStep_energy hτ (fun i => (measurable_restartRound n).comp (hs i))
    (fun i => (measurable_restartRound n).comp (ht i)) hc).aestronglyMeasurable

end IGBlueprint.Lib.N21_1Pair
