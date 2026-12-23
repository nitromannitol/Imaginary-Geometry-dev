import IGBlueprint.Lib.N58_1FinRes
import IGBlueprint.Lib.N49_3FinRun

/-!
# Node 58.1, the step `ClearStep`: the marks of the circular word are missed

The sided sums of the word of each cut stay above `-2` (`Cls`, node 35.2), and the total weight `K - 6` is above `K/2 - 4` since `4 < K`.
So the outermost marks satisfy `Last` and `Front`, and `MissStep` applies at every rational time.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N58_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N35_2Fin IGBlueprint.Lib.N21_1Pair

variable {K ε : ℝ} {a b : CircleWord}

theorem last_of (hK : 4 < K) (hε : 0 < ε) (hb : Cls a ε b) (ht : a.total = K - 6) {i j : b.Idx} (hj : ∀ k, b.gap k ≤ b.gap j)
    (hij : b.gap i < b.gap j) (h1 : b.gap j ≤ 3 * π / 4) : Last K b j := by
  refine ⟨(hb.ord.2 i).1.trans_lt hij, h1, ⟨i, hij⟩, ?_, ?_⟩
  · obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun k => b.gap k < b.gap j) b.gap
      ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩⟩
    have hmj := (Finset.mem_filter.1 hm).2
    refine lt_of_lt_of_le (by linarith) ((hb.low (b.gap m)).trans_eq (Finset.sum_congr rfl fun k _ => if_congr ?_ rfl rfl))
    exact ⟨fun h => h.trans_lt hmj, fun h => hmax k (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)⟩
  · rw [Finset.sum_congr rfl fun k _ => ite_eq_left (hj k)]
    have e : ∑ k, b.ρ k = K - 6 := by rw [← ht, ← hb.sib.total_eq]; rfl
    rw [e]; linarith

theorem front_of (hK : 4 < K) (hε : 0 < ε) (hb : Cls a ε b) (ht : a.total = K - 6) {i j : b.Idx} (hi : ∀ k, b.gap i ≤ b.gap k)
    (hij : b.gap i < b.gap j) (h1 : 5 * π / 4 ≤ b.gap i) : Front K b i := by
  refine ⟨hij.trans_le (hb.ord.2 j).2, h1, ⟨j, hij⟩, ?_, ?_⟩
  · obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun k => b.gap i < b.gap k) b.gap
      ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩⟩
    have hmj := (Finset.mem_filter.1 hm).2
    refine lt_of_lt_of_le (by linarith) ((hb.high (b.gap m)).trans_eq (Finset.sum_congr rfl fun k _ => if_congr ?_ rfl rfl))
    exact ⟨fun h => hmj.trans_le h, fun h => hmin k (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)⟩
  · rw [Finset.sum_congr rfl fun k _ => ite_eq_left (hi k)]
    have e : ∑ k, b.ρ k = K - 6 := by rw [← ht, ← hb.sib.total_eq]; rfl
    rw [e]; linarith

/-- **The marks of the circular word are missed.** -/
theorem clearStep : ClearStep := by
  intro hM K w hK hw u hu
  obtain ⟨hleg, htot, -⟩ := N35_3.circular35 K w hK.1 hw u hu
  obtain ⟨ε, hε, hcl⟩ := exists_cls hleg
  have hK0 : 0 < K := by linarith [hK.1]
  have hc : -2 < (w.circular K u).total := by rw [htot]; linarith [hK.1]
  have hall := ae_all_iff.2 fun m : (w.circular K u).Idx => ae_all_iff.2 fun s : ℚ => ae_all_iff.2 fun n : ℕ =>
    hM K (w.circular K u) hK0 hleg hc m (s : ℝ).toNNReal (1 / ((n : ℝ≥0) + 6)) (N35_4FinSew.len_pos n) (N35_4FinSew.len_le n)
  filter_upwards [hall, ae_good (μ := 0) hK0 hε hcl] with r h hg i j hext s n σ hlt
  have hcut := hg.1.cut σ
  have hi : ∀ k', (r.atCut (w.circular K u) σ).gap (cutLabel r _ σ i) ≤ (r.atCut (w.circular K u) σ).gap k' := fun k' => by
    obtain ⟨k, rfl⟩ := (cutLabel r (w.circular K u) σ).surjective k'
    rw [cutLabel_gap, cutLabel_gap]; exact (hext σ k).1
  have hj : ∀ k', (r.atCut (w.circular K u) σ).gap k' ≤ (r.atCut (w.circular K u) σ).gap (cutLabel r _ σ j) := fun k' => by
    obtain ⟨k, rfl⟩ := (cutLabel r (w.circular K u) σ).surjective k'
    rw [cutLabel_gap, cutLabel_gap]; exact (hext σ k).2
  have hij : (r.atCut (w.circular K u) σ).gap (cutLabel r _ σ i) < (r.atCut (w.circular K u) σ).gap (cutLabel r _ σ j) := by
    rw [cutLabel_gap, cutLabel_gap]; exact hlt
  exact ⟨fun hx => h j s n _ (cutLabel_val r _ σ j) (Or.inl (last_of hK.1 hε hcut htot hj hij (by rw [cutLabel_gap]; exact hx.2))),
    fun hx => h i s n _ (cutLabel_val r _ σ i) (Or.inr (front_of hK.1 hε hcut htot hi hij (by rw [cutLabel_gap]; exact hx.2)))⟩

end IGBlueprint.Lib.N58_1Fin
