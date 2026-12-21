import IGBlueprint.Lib.N4_1SlabLaw
import InteractingSLE.Spec.Sec2.AddMarksPath

/-! The image of a stopped shared slab solves the ordinary integrated
force equations up to its image lifetime, including collision times.
This is the local-path interface used by the existing continuation
and uniqueness-in-law theorem. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
open InteractingSLE
namespace IGBlueprint.Lib.N4_1.SharedSlab
variable {nL nR : ℕ} {T : ℝ≥0} (p : SharedSlab (Fin nL ⊕ Fin nR) T)

set_option maxHeartbeats 500000 in
theorem image_isSLEPathUpTo {q : ℝ} {xL ρL : Fin nL → ℝ} {xR ρR : Fin nR → ℝ}
    {B : ℝ≥0 → ℝ}
    (hW0 : p.W 0 = 0)
    (hL0 : ∀ i, p.V 0 (.inl i) = xL i) (hR0 : ∀ i, p.V 0 (.inr i) = xR i)
    (hdriver : ∀ u ∈ Icc 0 (p.s T), p.W u = p.W 0 + Real.sqrt q * B u.toNNReal +
      ∫ v in (0 : ℝ)..u, ∑ i, (Sum.elim ρL ρR i) / (p.W v-p.V v i))
    (hleft : ∀ u ∈ Icc 0 (p.s T), Antitone fun i : Fin nL => p.V u (.inl i))
    (hleftW : ∀ u ∈ Icc 0 (p.s T), ∀ i : Fin nL, p.V u (.inl i) ≤ p.W u)
    (hWright : ∀ u ∈ Icc 0 (p.s T), ∀ i : Fin nR, p.W u ≤ p.V u (.inr i))
    (hright : ∀ u ∈ Icc 0 (p.s T), Monotone fun i : Fin nR => p.V u (.inr i))
    (hthr : ∀ u ∈ Icc 0 (p.s T), ¬ ForceWord.ThresholdCondition ρL ρR (p.W u)
      (fun i => p.V u (.inl i)) (fun j => p.V u (.inr j))) :
    Sec2.IsSLEPathUpTo q xL xR ρL ρR (fun t => p.W t)
      (fun i t => p.V t (.inl i)) (fun j t => p.V t (.inr j)) B
      ((p.s T).toNNReal : ℝ≥0∞) := by
  have hs : 0 ≤ p.s T := (p.clock_mem (right_mem_Icc.2 T.coe_nonneg)).1
  let S := (p.s T).toNNReal
  have hS : (S : ℝ) = p.s T := Real.coe_toNNReal _ hs
  have hmem (t : ℝ≥0) (ht : (t : ℝ≥0∞) < (S : ℝ≥0∞)) :
      (t : ℝ) ∈ Icc 0 (p.s T) := by
    refine ⟨t.coe_nonneg,?_⟩
    rw [← hS]
    exact NNReal.coe_le_coe.2 (ENNReal.coe_lt_coe.1 ht).le
  have hVc (i : Fin nL ⊕ Fin nR) : ContinuousOn (fun u => p.V u i) (Icc 0 (p.s T)) := by
    have h := intervalIntegral.continuousOn_primitive_interval' (p.image_force i).1 left_mem_uIcc
    rw [uIcc_of_le hs] at h
    exact (continuousOn_const.add h).congr fun u hu => (p.image_force i).2.1 u hu
  have hIV (t : ℝ≥0) (ht : (t : ℝ) ∈ Icc 0 (p.s T)) (i : Fin nL ⊕ Fin nR) :
      IntervalIntegrable (fun u : ℝ => (p.W u.toNNReal-p.V u.toNNReal i)⁻¹) volume 0 t := by
    have hi := ((p.image_force i).1.mono_set
      (show uIcc (0 : ℝ) t ⊆ uIcc 0 (p.s T) by rw [uIcc_of_le ht.1,uIcc_of_le hs]; exact Icc_subset_Icc_right ht.2)).const_mul (-1/2)
    apply hi.congr
    intro u hu
    dsimp only
    rw [uIoc_of_le ht.1] at hu
    rw [Real.coe_toNNReal _ hu.1.le,← neg_sub (p.W u) (p.V u i),div_neg,inv_eq_one_div]
    ring
  have hforce (t : ℝ≥0) (ht : (t : ℝ) ∈ Icc 0 (p.s T)) (i : Fin nL ⊕ Fin nR) :
      p.V t i = p.V 0 i + ∫ u in (0 : ℝ)..t, 2/(p.V u.toNNReal i-p.W u.toNNReal) := by
    rw [(p.image_force i).2.1 _ ht]
    congr 1
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le ht.1] at hu
    dsimp only
    rw [Real.coe_toNNReal _ hu.1]
  have hInt (t : ℝ≥0) (ht : (t : ℝ) ∈ Icc 0 (p.s T)) (i : Fin nL ⊕ Fin nR) :
      IntervalIntegrable (fun u : ℝ => Sum.elim ρL ρR i/(p.W u.toNNReal-p.V u.toNNReal i)) volume 0 t := by
    simpa only [div_eq_mul_inv] using (hIV t ht i).const_mul (Sum.elim ρL ρR i)
  have hcollision (i : Fin nL ⊕ Fin nR) :
      volume {u : ℝ | 0 ≤ u ∧ (u.toNNReal : ℝ≥0∞) < (S : ℝ≥0∞) ∧
        p.W u.toNNReal = p.V u.toNNReal i} = 0 := by
    refine measure_mono_null (t := {u : ℝ | ¬ (u ∈ Icc 0 (p.s T) → p.W u ≠ p.V u i)}) ?_ (ae_iff.1 (p.image_force i).2.2)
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
    fun i => hcollision (.inl i),fun i => hcollision (.inr i),fun ht => hthr _ (hmem _ ht)⟩
  · exact p.image_cont.comp NNReal.continuous_coe.continuousOn (fun t ht => hmem t ht)
  · intro i
    exact (hVc (.inl i)).comp NNReal.continuous_coe.continuousOn (fun t ht => hmem t ht)
  · intro i
    exact (hVc (.inr i)).comp NNReal.continuous_coe.continuousOn (fun t ht => hmem t ht)
  · intro t ht
    have ht' := hmem t ht
    rw [hdriver t ht',hW0,zero_add,Real.toNNReal_coe]
    have he : (∫ v in (0 : ℝ)..t, ∑ i, Sum.elim ρL ρR i/(p.W v-p.V v i)) =
        ∫ v in (0 : ℝ)..t, ∑ i, Sum.elim ρL ρR i/(p.W v.toNNReal-p.V v.toNNReal i) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le ht'.1] at hu
      dsimp only
      rw [Real.coe_toNNReal _ hu.1]
    rw [he,intervalIntegral.integral_finsetSum (fun i _ => hInt t ht' i),Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr]
    ring

end IGBlueprint.Lib.N4_1.SharedSlab

#print axioms IGBlueprint.Lib.N4_1.SharedSlab.image_isSLEPathUpTo
