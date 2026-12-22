import IGBlueprint.Lib.N21_1PairCopies
import IGBlueprint.Lib.N24_1DiskSurvival
import IGBlueprint.Lib.N21_1PairCodeFiltration
import IGBlueprint.Lib.N21_1PairCodePast
import IGBlueprint.Lib.N21_1PairMarkovGiven
import IGBlueprint.Lib.N21_1DiskRestartFieldFiber
import IGBlueprint.Lib.N21_2GivenCondDistrib
import IGBlueprint.Lib.GivenOutput
import IGBlueprint.Lib.N24_2_Run

/-! 24.2/15. The cut of a clean radial path at any time is a legal word. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N24_2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair

theorem cut_legal {q μ : ℝ} {a : CircleWord} (ha : a.legal) {r : Radial}
    (hr : clean q μ a r) (s : ℝ≥0) : (r.atCut a s).legal := by
  classical
  obtain ⟨-, hlife, -, B, h⟩ := hr
  have hs : (s : ℝ≥0∞) ≤ r.life := by rw [hlife]; exact le_top
  have hord := (h.2 s hs).1
  have hmono : Monotone (fun i : a.Idx => r.gap a i s) :=
    ((ordered_cut_iff a r s).1 hord).1
  have hcomp : ∀ i j : a.Idx, a.gap i ≤ a.gap j → r.gap a i s ≤ r.gap a j s := by
    intro i j hij
    rcases hij.eq_or_lt with heq | hlt
    · exact (radial_same_gap_persist h heq s hs).le
    · exact hmono (le_of_not_ge fun hji => (not_le_of_gt hlt) (ha.1.1 hji))
  refine ⟨hord, fun x _ => ?_⟩
  have hlow : (∑ i : (r.atCut a s).Idx,
        if (r.atCut a s).gap i ≤ x then (r.atCut a s).ρ i else 0)
      = ∑ i : a.Idx, if r.gap a i s ≤ x then a.ρ i else 0 := by
    rw [← Equiv.sum_comp (cutLabel r a s)]
    simp only [cutLabel_gap, cutLabel_ρ]
  have hupp : (∑ i : (r.atCut a s).Idx,
        if x ≤ (r.atCut a s).gap i then (r.atCut a s).ρ i else 0)
      = ∑ i : a.Idx, if x ≤ r.gap a i s then a.ρ i else 0 := by
    rw [← Equiv.sum_comp (cutLabel r a s)]
    simp only [cutLabel_gap, cutLabel_ρ]
  rw [hlow, hupp]
  constructor
  · let S : Finset a.Idx := Finset.univ.filter fun i => r.gap a i s ≤ x
    rcases S.eq_empty_or_nonempty with hS | hS
    · have h0 : (∑ i : a.Idx, if r.gap a i s ≤ x then a.ρ i else 0) = 0 := by
        rw [← Finset.sum_filter]
        change ∑ i ∈ S, a.ρ i = 0
        rw [hS, Finset.sum_empty]
      rw [h0]; norm_num
    · obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image S a.gap hS
      have hjx : r.gap a j s ≤ x := (Finset.mem_filter.1 hj).2
      have hiff : ∀ i : a.Idx, r.gap a i s ≤ x ↔ a.gap i ≤ a.gap j := fun i =>
        ⟨fun hi => hmax i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩),
          fun hi => (hcomp i j hi).trans hjx⟩
      simp only [hiff]
      exact (ha.2 _ (ha.1.2 j)).1
  · let S : Finset a.Idx := Finset.univ.filter fun i => x ≤ r.gap a i s
    rcases S.eq_empty_or_nonempty with hS | hS
    · have h0 : (∑ i : a.Idx, if x ≤ r.gap a i s then a.ρ i else 0) = 0 := by
        rw [← Finset.sum_filter]
        change ∑ i ∈ S, a.ρ i = 0
        rw [hS, Finset.sum_empty]
      rw [h0]; norm_num
    · obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image S a.gap hS
      have hjx : x ≤ r.gap a j s := (Finset.mem_filter.1 hj).2
      have hiff : ∀ i : a.Idx, x ≤ r.gap a i s ↔ a.gap j ≤ a.gap i := fun i =>
        ⟨fun hi => hmin i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩),
          fun hi => hjx.trans (hcomp j i hi)⟩
      simp only [hiff]
      exact (ha.2 _ (ha.1.2 j)).2

end IGBlueprint.Lib.N24_2
