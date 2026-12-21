import InteractingSLE.Spec.Sec2.AddMarksPath

/-! The actual compact image force primitives determine an
integrated local SLE path on the closed image horizon. The
continuation threshold may be reached at its right endpoint. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
open InteractingSLE
namespace IGBlueprint.Lib.N4_1
variable {nL nR : ℕ} {S : ℝ≥0} {W : ℝ → ℝ} {V : ℝ → Fin nL ⊕ Fin nR → ℝ}

set_option maxHeartbeats 500000 in
theorem closed_image_isSLEPathUpTo {q : ℝ} {xL ρL : Fin nL → ℝ} {xR ρR : Fin nR → ℝ}
    {B : ℝ≥0 → ℝ}
    (hW0 : W 0 = 0)
    (hWc : ContinuousOn W (Icc 0 (S:ℝ)))
    (hForce : ∀ i : Fin nL ⊕ Fin nR, IntervalIntegrable (fun u => 2/(V u i-W u)) volume 0 S ∧
      (∀ u∈Icc 0 (S:ℝ), V u i=V 0 i+∫ v in (0:ℝ)..u,2/(V v i-W v)) ∧
      ∀ᵐ u : ℝ, u∈Icc 0 (S:ℝ) → W u≠V u i)
    (hL0 : ∀ i, V 0 (.inl i) = xL i) (hR0 : ∀ i, V 0 (.inr i) = xR i)
    (hdriver : ∀ u ∈ Icc 0 (S:ℝ), W u = W 0 + Real.sqrt q * B u.toNNReal +
      ∫ v in (0 : ℝ)..u, ∑ i, (Sum.elim ρL ρR i) / (W v-V v i))
    (hleft : ∀ u ∈ Icc 0 (S:ℝ), Antitone fun i : Fin nL => V u (.inl i))
    (hleftW : ∀ u ∈ Icc 0 (S:ℝ), ∀ i : Fin nL, V u (.inl i) ≤ W u)
    (hWright : ∀ u ∈ Icc 0 (S:ℝ), ∀ i : Fin nR, W u ≤ V u (.inr i))
    (hright : ∀ u ∈ Icc 0 (S:ℝ), Monotone fun i : Fin nR => V u (.inr i))
    (hthr : ∀ u ∈ Ico 0 (S:ℝ), ¬ ForceWord.ThresholdCondition ρL ρR (W u)
      (fun i => V u (.inl i)) (fun j => V u (.inr j))) :
    Sec2.IsSLEPathUpTo q xL xR ρL ρR (fun t => W t)
      (fun i t => V t (.inl i)) (fun j t => V t (.inr j)) B
      (S : ℝ≥0∞) := by
  have hs : 0≤(S:ℝ) := S.coe_nonneg
  have hmem (t : ℝ≥0) (ht : (t : ℝ≥0∞)<(S:ℝ≥0∞)) : (t:ℝ)∈Icc 0 (S:ℝ) :=
    ⟨t.coe_nonneg,NNReal.coe_le_coe.2 (ENNReal.coe_lt_coe.1 ht).le⟩
  have hVc (i : Fin nL ⊕ Fin nR) : ContinuousOn (fun u => V u i) (Icc 0 (S:ℝ)) := by
    have h := intervalIntegral.continuousOn_primitive_interval' (hForce i).1 left_mem_uIcc
    rw [uIcc_of_le hs] at h
    exact (continuousOn_const.add h).congr fun u hu => (hForce i).2.1 u hu
  have hIV (t : ℝ≥0) (ht : (t : ℝ) ∈ Icc 0 (S:ℝ)) (i : Fin nL ⊕ Fin nR) :
      IntervalIntegrable (fun u : ℝ => (W u.toNNReal-V u.toNNReal i)⁻¹) volume 0 t := by
    have hi := ((hForce i).1.mono_set
      (show uIcc (0 : ℝ) t ⊆ uIcc 0 (S:ℝ) by rw [uIcc_of_le ht.1,uIcc_of_le hs]; exact Icc_subset_Icc_right ht.2)).const_mul (-1/2)
    apply hi.congr
    intro u hu
    dsimp only
    rw [uIoc_of_le ht.1] at hu
    rw [Real.coe_toNNReal _ hu.1.le,← neg_sub (W u) (V u i),div_neg,inv_eq_one_div]
    ring
  have hforce (t : ℝ≥0) (ht : (t : ℝ) ∈ Icc 0 (S:ℝ)) (i : Fin nL ⊕ Fin nR) :
      V t i = V 0 i + ∫ u in (0 : ℝ)..t, 2/(V u.toNNReal i-W u.toNNReal) := by
    rw [(hForce i).2.1 _ ht]
    congr 1
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le ht.1] at hu
    dsimp only
    rw [Real.coe_toNNReal _ hu.1]
  have hInt (t : ℝ≥0) (ht : (t : ℝ) ∈ Icc 0 (S:ℝ)) (i : Fin nL ⊕ Fin nR) :
      IntervalIntegrable (fun u : ℝ => Sum.elim ρL ρR i/(W u.toNNReal-V u.toNNReal i)) volume 0 t := by
    simpa only [div_eq_mul_inv] using (hIV t ht i).const_mul (Sum.elim ρL ρR i)
  have hcollision (i : Fin nL ⊕ Fin nR) :
      volume {u : ℝ | 0 ≤ u ∧ (u.toNNReal : ℝ≥0∞) < (S : ℝ≥0∞) ∧
        W u.toNNReal = V u.toNNReal i} = 0 := by
    refine measure_mono_null (t := {u : ℝ | ¬ (u ∈ Icc 0 (S:ℝ) → W u ≠ V u i)}) ?_ (ae_iff.1 (hForce i).2.2)
    intro u he hu
    have hn : (u.toNNReal : ℝ) = u := Real.coe_toNNReal _ he.1
    have hm := hmem u.toNNReal he.2.1
    rw [hn] at hm
    have heq := he.2.2
    rw [hn] at heq
    exact hu hm heq
  refine ⟨hW0,hL0,hR0,?_,?_,?_,fun ht => hleft _ (hmem _ ht),
    fun ht => hleftW _ (hmem _ ht),fun ht => hWright _ (hmem _ ht),fun ht => hright _ (hmem _ ht),
    fun ht i => hIV _ (hmem _ ht) (.inl i),fun ht i => hIV _ (hmem _ ht) (.inr i),?_,
    fun ht i => (hforce _ (hmem _ ht) (.inl i)).trans (by rw [hL0]),
    fun ht i => (hforce _ (hmem _ ht) (.inr i)).trans (by rw [hR0]),
    fun i => hcollision (.inl i),fun i => hcollision (.inr i),fun ht => hthr _ ⟨(hmem _ ht).1,NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 ht)⟩⟩
  · exact hWc.comp NNReal.continuous_coe.continuousOn (fun t ht => hmem t ht)
  · intro i
    exact (hVc (.inl i)).comp NNReal.continuous_coe.continuousOn (fun t ht => hmem t ht)
  · intro i
    exact (hVc (.inr i)).comp NNReal.continuous_coe.continuousOn (fun t ht => hmem t ht)
  · intro t ht
    have ht' := hmem t ht
    rw [hdriver t ht',hW0,zero_add,Real.toNNReal_coe]
    have he : (∫ v in (0 : ℝ)..t, ∑ i, Sum.elim ρL ρR i/(W v-V v i)) =
        ∫ v in (0 : ℝ)..t, ∑ i, Sum.elim ρL ρR i/(W v.toNNReal-V v.toNNReal i) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le ht'.1] at hu
      dsimp only
      rw [Real.coe_toNNReal _ hu.1]
    rw [he,intervalIntegral.integral_finsetSum (fun i _ => hInt t ht' i),Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr]
    ring

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.closed_image_isSLEPathUpTo
