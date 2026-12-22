import IGBlueprint.Lib.N60_1FinDefs
import IGBlueprint.Lib.N51_1FinTreDet
import IGBlueprint.Lib.N5_2FinN
import IGBlueprint.Lib.N10_9MsFin

/-!
# Node 60.1: an early visit is screened (`EarlyStep`)

After the visit take a proper beginning `B` of `P`. The component of `u` off `B` has an untouched boundary point, so a rational target `e` is
available together with `u`; the branch to `e` begins with `B` and has visited `x`, so `x` is not on the boundary of this component.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N60_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N1_1 (Lc Lc_part Lc_nonneg)
open IGBlueprint.Lib.N51_1Fin.Tre

theorem rat_dense (x : ℝ) : frontier half ⊆ closure (realPt '' ((fun e : ℚ => (e : ℝ)) '' {e : ℚ | (e : ℝ) ≠ 0 ∧ (e : ℝ) ≠ x})) := by
  have hd : Dense ((fun e : ℚ => (e : ℝ)) '' {e : ℚ | (e : ℝ) ≠ 0 ∧ (e : ℝ) ≠ x}) := by
    have h1 : Dense (range (fun e : ℚ => (e : ℝ)) \ {0, x}) := (Rat.denseRange_cast (𝕜 := ℝ)).diff_finite (toFinite _)
    refine h1.mono ?_
    rintro _ ⟨⟨e, rfl⟩, h⟩
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at h
    exact ⟨e, h, rfl⟩
  have hr : ∀ y : ℝ, realPt y ∈ closure (realPt '' ((fun e : ℚ => (e : ℝ)) '' {e : ℚ | (e : ℝ) ≠ 0 ∧ (e : ℝ) ≠ x})) := fun y =>
    image_closure_subset_closure_image N8_1Fin.continuous_realPt (mem_image_of_mem _ (hd y))
  intro q hq
  rcases N17_2Far.frontier_half_cases hq with rfl | ⟨y, rfl⟩
  · refine closure_minimal ?_ isClosed_closure (N5_2Fin.pole_closure .right)
    rintro _ ⟨y, -, rfl⟩; exact hr y
  · exact hr y

theorem earlyStep : EarlyStep := by
  intro P Q X u x hu hP0 hP hPQ hcol huP hX s hs hxs hcl
  have hL : 0 < Lc P := by
    refine lt_of_le_of_ne (Lc_nonneg P) fun h => ?_
    obtain ⟨_, ⟨a, -, rfl⟩, _, ⟨b, -, rfl⟩, hab⟩ := hP0
    exact hab (N10_9Fin.run_const h.symm a b)
  set t := (s + 1)/2 with ht
  have ht1 : t ∈ Ico (0 : ℝ) 1 := ⟨by rw [ht]; linarith [hs.1], by rw [ht]; linarith [hs.2]⟩
  have hst : s < t := by rw [ht]; linarith [hs.2]
  have ht0 : 0 < t := hs.1.trans_lt hst
  have htI : t ∈ unitInterval := ⟨ht1.1, ht1.2.le⟩
  have hB := strict_part hL ht1
  obtain ⟨huB, hcolB⟩ := hcol _ hB
  have hunB : pt u ∉ (P.part 0 t).trace := (atPoint_sub huB).2
  obtain ⟨_, ⟨_, ⟨e, ⟨he0, hex⟩, rfl⟩, rfl⟩, hav⟩ := exists_free (rat_dense x) (by
    rintro _ ⟨y, -, rfl⟩; exact N9_8.realPt_mem_closure_half y) hu hunB hcolB
  obtain ⟨hagr, hscr⟩ := hX e he0 hex
  obtain ⟨τ, hτ, hτe⟩ := split_prefix hagr (StrongMarkov.prefix_trans hB.1 hPQ) hav
  have hτ0 : 0 < τ := by
    refine lt_of_le_of_ne hτ.1 fun h => ?_
    have h1 := congrArg Lc hτe
    rw [Lc_part _ hτ, Lc_part _ htI, ← h, zero_mul] at h1
    exact absurd h1.symm (mul_pos ht0 hL).ne'
  have hvI : s/t ∈ unitInterval := ⟨div_nonneg hs.1 ht0.le, (div_le_one ht0).2 hst.le⟩
  have h1 : (X e).run (τ * (s/t)) = realPt x := by
    rw [← N1_1.part_run _ hτ hvI, hτe, N1_1.part_run _ htI hvI, mul_div_cancel₀ _ ht0.ne', hxs]
  have h2 := hscr (τ * (s/t)) (unitInterval.mul_mem hτ hvI) τ hτ (mul_lt_of_lt_one_right hτ0 ((div_lt_one ht0).2 hst)) h1
    (by rw [hτe]; exact hav.1) ((P.part 0 t).atPoint u) (by rw [hτe]; exact ⟨pt u, atPoint_sub huB, rfl⟩)
    ((av_iff hu hunB).1 hav).2
  refine h2 (closure_mono (atPoint_anti ?_ u) hcl)
  exact N49_3Fin.trace_prefix hB.1

end IGBlueprint.Lib.N60_1Fin
