import IGBlueprint.Lib.N2_2Ito2
import Mathlib.MeasureTheory.Function.Floor

/-! Continuous observations available before a finite stopping time
also have adapted stopped values, including at the stopping time. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito N2_2Avg

private def lowerGrid (n : ℕ) (v : ℝ≥0) : ℕ :=
  ⌊(v : ℝ) * ((n : ℝ) + 1)⌋₊

private theorem lowerGrid_le (n : ℕ) (v : ℝ≥0) : gridT n (lowerGrid n v) ≤ v := by
  rw [← NNReal.coe_le_coe,coe_gridT,grid,mesh,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  exact Nat.floor_le (by positivity)

private theorem lowerGrid_tendsto (v : ℝ≥0) :
    Tendsto (fun n => gridT n (lowerGrid n v)) atTop (𝓝 v) := by
  rw [← NNReal.tendsto_coe]
  have hmesh : Tendsto mesh atTop (𝓝 0) := by
    unfold mesh
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (show Tendsto (fun n => (v : ℝ) - mesh n) atTop (𝓝 (v : ℝ)) by simpa using tendsto_const_nhds.sub hmesh)
      tendsto_const_nhds
  · intro n
    have h := Nat.lt_floor_add_one ((v : ℝ) * ((n : ℝ) + 1))
    have h' := mul_lt_mul_of_pos_right h (mesh_pos n)
    have he : (v : ℝ) * ((n : ℝ) + 1) * mesh n = v := by
      unfold mesh
      field_simp
    rw [he,add_mul] at h'
    dsimp [Function.comp_def]
    rw [grid,lowerGrid]
    linarith
  · exact fun n => NNReal.coe_le_coe.2 (lowerGrid_le n v)

private theorem measurable_indexed_read {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    {g : ℕ → Ω → E} {k : Ω → ℕ} (hg : ∀ i, Measurable (g i)) (hk : Measurable k) :
    Measurable (fun ω => g (k ω) ω) := by
  intro A hA
  have he : {ω | g (k ω) ω ∈ A} = ⋃ i : ℕ, {ω | k ω = i} ∩ (g i ⁻¹' A) := by
    ext ω
    simp only [mem_setOf_eq,mem_iUnion,mem_inter_iff,mem_preimage]
    exact ⟨fun h => ⟨k ω,rfl,h⟩,fun ⟨i,he,h⟩ => he.symm ▸ h⟩
  change MeasurableSet {ω | g (k ω) ω ∈ A}
  rw [he]
  exact MeasurableSet.iUnion fun i => ((measurableSet_singleton i).preimage hk).inter (hg i hA)

set_option maxHeartbeats 400000 in
theorem adapted_stopped_reads {Ω E : Type} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    [NormedAddCommGroup E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0))
    {Y : ℝ≥0 → Ω → E}
    (hY : ∀ t, Measurable[𝓕 t] ({ω | t ≤ σ ω}.indicator (Y t)))
    (hc : ∀ ω, ContinuousOn (fun u => Y u ω) (Icc 0 (σ ω))) :
    Adapted 𝓕 (fun t ω => Y (min t (σ ω)) ω) := by
  intro t
  letI : MeasurableSpace Ω := 𝓕 t
  let z := fun ω => min t (σ ω)
  have hz : Measurable z := by
    have h := ((isStoppingTime_const 𝓕 t).min hσ).measurable_of_le (i := t) (fun ω => min_le_left _ _)
    have h' := h.untopA
    convert h' using 1
    funext ω
    rw [← WithTop.coe_min]
    rfl
  let k := fun n ω => lowerGrid n (z ω)
  have hk (n : ℕ) : Measurable (k n) :=
    Nat.measurable_floor.comp ((NNReal.continuous_coe.measurable.comp hz).mul_const ((n : ℝ)+1))
  let u := fun n i => min t (gridT n i)
  let g (n i : ℕ) : Ω → E := {ω | u n i ≤ σ ω}.indicator (Y (u n i))
  let f (n : ℕ) (ω : Ω) : E := g n (k n ω) ω
  have hm (n : ℕ) : Measurable (f n) :=
    measurable_indexed_read (g := g n) (k := k n)
      (fun i => (hY (u n i)).mono (𝓕.mono (min_le_left _ _)) le_rfl) (hk n)
  have he (n : ℕ) (ω : Ω) : u n (k n ω) = gridT n (k n ω) :=
    min_eq_right ((lowerGrid_le n (z ω)).trans (min_le_left _ _))
  have hf (n : ℕ) (ω : Ω) : f n ω = Y (gridT n (k n ω)) ω := by
    change ({ω' | u n (k n ω) ≤ σ ω'}.indicator (Y (u n (k n ω)))) ω = _
    rw [he,indicator_of_mem]
    exact (lowerGrid_le n (z ω)).trans (min_le_right _ _)
  have hlim (ω : Ω) : Tendsto (fun n => f n ω) atTop (𝓝 (Y (z ω) ω)) := by
    have hq : z ω ∈ Icc 0 (σ ω) := ⟨bot_le,min_le_right _ _⟩
    have htend : Tendsto (fun n => gridT n (k n ω)) atTop (𝓝[Icc 0 (σ ω)] (z ω)) :=
      tendsto_nhdsWithin_iff.2 ⟨lowerGrid_tendsto (z ω),Eventually.of_forall fun n => ⟨bot_le,(lowerGrid_le n (z ω)).trans hq.2⟩⟩
    exact ((hc ω (z ω) hq).tendsto.comp htend).congr' (Eventually.of_forall fun n => (hf n ω).symm)
  have hM : Measurable (fun ω => limUnder atTop (fun n => f n ω)) :=
    (StronglyMeasurable.limUnder (l := atTop) (f := f) fun n => (hm n).stronglyMeasurable).measurable
  have heq : (fun ω => limUnder atTop (fun n => f n ω)) = fun ω => Y (z ω) ω :=
    funext fun ω => (hlim ω).limUnder_eq
  rw [heq] at hM
  exact hM

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.adapted_stopped_reads
