import IGBlueprint.Lib.N29_4MapVariation

set_option autoImplicit false
noncomputable section

open Set Filter Topology Finset MeasureTheory
open scoped NNReal

namespace IGBlueprint.Lib.N29_4

/-- A quantitative total variation bound on a time interval, in the
ordinary real norm rather than extended distance. -/
def PartitionVariationBound {E : Type} [NormedAddCommGroup E]
    (f : ℝ≥0 → E) (T : ℝ≥0) (C : ℝ) : Prop :=
  ∀ (π : ℕ → ℝ≥0) (n : ℕ), Monotone π → π n ≤ T →
    (∑ k ∈ range n, ‖f (π (k+1))-f (π k)‖) ≤ C

namespace PartitionVariationBound

variable {E : Type} [NormedAddCommGroup E] {T : ℝ≥0} {C D : ℝ} {f g : ℝ≥0 → E}

theorem mono (hf : PartitionVariationBound f T C) (h : C ≤ D) : PartitionVariationBound f T D :=
  fun π n hπ ht => (hf π n hπ ht).trans h

theorem of_control {c : ℝ≥0 → ℝ} (h : ∀ s t, s ≤ t → t ≤ T → ‖f t-f s‖ ≤ c t-c s)
    (hm : Monotone c) : PartitionVariationBound f T (c T-c 0) := by
  intro π n hπ ht
  calc
    ∑ k ∈ range n, ‖f (π (k+1))-f (π k)‖ ≤ ∑ k ∈ range n, (c (π (k+1))-c (π k)) :=
      sum_le_sum fun k hk => h _ _ (hπ (Nat.le_succ k)) ((hπ (mem_range.1 hk)).trans ht)
    _ = c (π n)-c (π 0) := sum_range_sub (fun k => c (π k)) n
    _ ≤ c T-c 0 := sub_le_sub (hm ht) (hm zero_le)

theorem const (a : E) : PartitionVariationBound (fun _ => a) T 0 := by
  intro π n hπ ht
  simp

theorem add (hf : PartitionVariationBound f T C) (hg : PartitionVariationBound g T D) :
    PartitionVariationBound (fun t => f t+g t) T (C+D) := by
  intro π n hπ ht
  calc
    (∑ k ∈ range n, ‖f (π (k+1))+g (π (k+1))-(f (π k)+g (π k))‖) ≤
      ∑ k ∈ range n, (‖f (π (k+1))-f (π k)‖+‖g (π (k+1))-g (π k)‖) := by
        apply sum_le_sum
        intro k _
        rw [show f (π (k+1))+g (π (k+1))-(f (π k)+g (π k)) =
          (f (π (k+1))-f (π k))+(g (π (k+1))-g (π k)) by abel]
        exact norm_add_le _ _
    _ ≤ C+D := by rw [sum_add_distrib]; exact add_le_add (hf π n hπ ht) (hg π n hπ ht)

theorem neg (hf : PartitionVariationBound f T C) : PartitionVariationBound (fun t => -f t) T C := by
  intro π n hπ ht
  simpa only [neg_sub_neg, norm_sub_rev] using hf π n hπ ht

theorem sub (hf : PartitionVariationBound f T C) (hg : PartitionVariationBound g T D) :
    PartitionVariationBound (fun t => f t-g t) T (C+D) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem smul [NormedSpace ℝ E] (hf : PartitionVariationBound f T C) (c : ℝ) :
    PartitionVariationBound (fun t => c • f t) T (|c| *C) := by
  intro π n hπ ht
  simp only [←smul_sub,norm_smul,Real.norm_eq_abs,←mul_sum]
  exact mul_le_mul_of_nonneg_left (hf π n hπ ht) (abs_nonneg c)

theorem map {G : Type} [NormedAddCommGroup G] (hf : PartitionVariationBound f T C)
    {g : ℝ≥0 → G} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ s t, s ≤ t → t ≤ T → ‖g t-g s‖ ≤ L*‖f t-f s‖) :
    PartitionVariationBound g T (L*C) := by
  intro π n hπ ht
  calc
    ∑ k ∈ range n, ‖g (π (k+1))-g (π k)‖ ≤ ∑ k ∈ range n, L*‖f (π (k+1))-f (π k)‖ :=
      sum_le_sum fun k hk => h _ _ (hπ (Nat.le_succ k)) ((hπ (mem_range.1 hk)).trans ht)
    _ ≤ _ := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left (hf π n hπ ht) hL

theorem comp_monotone {g : ℝ≥0 → ℝ≥0} (hf : PartitionVariationBound f T C)
    (hg : Monotone g) {T' : ℝ≥0} (h : g T' ≤ T) :
    PartitionVariationBound (f ∘ g) T' C := by
  intro π n hπ ht
  exact hf (g ∘ π) n (hg.comp hπ) ((hg ht).trans h)

theorem sum {ι : Type} (s : Finset ι) {f : ι → ℝ≥0 → E} {C : ι → ℝ}
    (h : ∀ i ∈ s, PartitionVariationBound (f i) T (C i)) :
    PartitionVariationBound (fun t => ∑ i ∈ s, f i t) T (∑ i ∈ s, C i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (T := T) (0:E))
  | @insert i s hi ih =>
    simpa only [sum_insert hi] using (h i (mem_insert_self _ _)).add
      (ih fun j hj => h j (mem_insert_of_mem hj))

end PartitionVariationBound

end IGBlueprint.Lib.N29_4
