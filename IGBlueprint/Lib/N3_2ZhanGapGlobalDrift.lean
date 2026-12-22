import IGBlueprint.Lib.N3_2ZhanGapOn

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2

theorem intermediateGapDrift_continuousAt {k ρ : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ)
    {z : ℝ × ℝ} (hx : 0<z.1) (hd : 0<z.2) : ContinuousAt (intermediateGapDrift k ρ) z := by
  let ε := min z.1 z.2/2
  have hε : 0<ε := by dsimp [ε]; positivity
  have h1 : ε<z.1 := by dsimp [ε]; linarith [min_le_left z.1 z.2]
  have h2 : ε<z.2 := by dsimp [ε]; linarith [min_le_right z.1 z.2]
  have hN : Icc ε (z.1+1)×ˢIcc ε (z.2+1)∈𝓝 z :=
    prod_mem_nhds (Icc_mem_nhds h1 (lt_add_one _)) (Icc_mem_nhds h2 (lt_add_one _))
  exact ((intermediateGapDrift_contDiffOn hk hk4 hρ hε).continuousOn z
    ⟨⟨h1.le,(lt_add_one _).le⟩,⟨h2.le,(lt_add_one _).le⟩⟩).continuousAt hN

/-- The verified positive global solution fits the finite-gap record
on every real compact horizon, with all its integrals integrable. -/
theorem intermediateGapOn_of_positive {k ρ T : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) (hT : 0≤T)
    {B X D : ℝ → ℝ} (hX : ContinuousOn X (Icc (0:ℝ) T)) (hD : ContinuousOn D (Icc (0:ℝ) T))
    (hp : ∀ t∈Icc (0:ℝ) T,0<X t ∧ 0<D t)
    (heX : ∀ t∈Icc (0:ℝ) T,X t=X 0-Real.sqrt k*B t+∫ s in (0:ℝ)..t,2/X s-intermediateJ k ρ (X s) (X s+D s))
    (heD : ∀ t∈Icc (0:ℝ) T,D t=D 0+∫ s in (0:ℝ)..t,-2*D s/(X s*(X s+D s))) :
    IntermediateGapOn k ρ T B X D := by
  have hC : ContinuousOn (fun t=>intermediateGapDrift k ρ (X t,D t)) (Icc (0:ℝ) T) :=
    fun t ht=>(intermediateGapDrift_continuousAt hk hk4 hρ (hp t ht).1 (hp t ht).2).comp_continuousWithinAt ((hX.prodMk hD) t ht)
  exact ⟨hX,hD,fun t ht=>(hp t ht).1.le,fun t ht=>(hp t ht).2,fun t ht=>(hp t (Ioc_subset_Icc_self ht)).1,
    (continuous_fst.comp_continuousOn hC).intervalIntegrable_of_Icc hT,
    (continuous_snd.comp_continuousOn hC).intervalIntegrable_of_Icc hT,heX,heD⟩

end IGBlueprint.Lib.N3_2
