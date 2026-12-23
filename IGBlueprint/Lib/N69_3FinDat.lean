import IGBlueprint.Lib.N69_3FinDefs
import IGBlueprint.Lib.N69_3FinHol
import IGBlueprint.Lib.N69_3FinRdL
import IGBlueprint.Lib.N69_2FinOwn
import IGBlueprint.Lib.N47_3FinFst

/-!
# Node 69.3: the data of a copy, as the programs read them

`dat K a i` is made from the inner word of the data `stp a i` of 69.2. **`dat_word`**: the two have the same word; `dat_permits`: the data permit every plan with
angles in `[-π/2, π/2]` if `stp a i` permits the two extreme walks; `fldO_eq`: the field is the outward field of 69.2.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (tipSteps tipSteps_valid tipPlan)
open IGBlueprint.Lib.N69_2Fin (stp ofV Rdm tip_value cpyN low_rdm)

variable {K : ℝ} {a : Arrival} {i : ℕ}

theorem isOpen_ray' (s : Side) : IsOpen s.ray := isOpen_lt continuous_const (continuous_const.mul continuous_id)

theorem dat_valid (K : ℝ) (a : Arrival) (i : ℕ) : (dat K a i).valid := tipSteps_valid _ _

/-- The values agree off finitely many points. -/
theorem dat_value (hK : 4 < K) (hb : (stp a i).valid) : ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S, (dat K a i).value y = (stp a i).value y := by
  obtain ⟨S, hS, h⟩ := N47_3Fin.outer_inner (K := K) (by linarith) hb
  refine ⟨insert 0 (S ∪ (((stp a i).innerWord K).outerSteps K).changes), (hS.union (Finset.finite_toSet _)).insert 0, fun y hy => ?_⟩
  rw [mem_insert_iff, mem_union, not_or, not_or] at hy
  exact (tip_value hK (N47_2Fin.outerSteps_valid K _) hy.1 hy.2.2).trans (h y hy.2.1)

/-- **The words agree.** -/
theorem dat_word (hK : 4 < K) (hb : (stp a i).valid) (k : ℝ) : (dat K a i).word k 0 0 = (stp a i).word k 0 0 := by
  obtain ⟨S, hS, h⟩ := dat_value hK hb
  exact N63_6Fin.word_congr_ae (dat_valid K a i) hb hS h k

theorem dat_law (hK : 4 < K) (hb : (stp a i).valid) : (dat K a i).law = (stp a i).law := by
  have hk := (N47_2Fin.dual_flowing hK).1
  rw [← N42_1Fin.field_word hk (dat_valid K a i), ← N42_1Fin.field_word hk hb, dat_word hK hb]

/-- **The data permit all plans in the window.** -/
theorem dat_permits (hK : 4 < K) (hb : (stp a i).valid) (hp : (stp a i).permits (dual K) tipPlan) {V : BoundaryPlan} (hV : ∀ j ∈ V, |j.θ| ≤ π / 2) :
    (dat K a i).permits (dual K) V := fun j hj s x hx hxc => by
  have hk := (N47_2Fin.dual_flowing hK).1
  obtain ⟨S, hS, h⟩ := dat_value hK hb
  have h1 : ∀ᶠ y in 𝓝 x, (dat K a i).value y = (dat K a i).value x := dat_valid K a i x hxc
  have h2 : ∀ᶠ y in 𝓝 x, y ∈ s.ray := (isOpen_ray' s).mem_nhds hx
  have hT : (S ∪ ((stp a i).changes : Set ℝ)).Finite := hS.union (Finset.finite_toSet _)
  have h3 : ∀ᶠ y in 𝓝[≠] x, y ∉ S ∪ ((stp a i).changes : Set ℝ) := by
    have h4 : ((S ∪ ((stp a i).changes : Set ℝ)) \ {x})ᶜ ∈ 𝓝 x := (hT.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds h4, self_mem_nhdsWithin] with y h5 h6 h7 using h5 ⟨h7, h6⟩
  obtain ⟨y, h4, h5, h6⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and ((h2.filter_mono nhdsWithin_le_nhds).and h3)).exists
  rw [mem_union, not_or] at h6
  have h7 := hp (foreverTurn s.θ s) (N47_2Fin.side_mem s) s y h5 h6.2
  refine h7.trans_le ?_
  unfold Steps.reading
  rw [← h4, h y h6.1]
  have hl : 0 < lam (dual K) := N62_7Fin.lam_pos (N47_2Fin.dual_flowing hK)
  have hc : 0 ≤ chi (dual K) := (N31_5Fin.chi_pos (N47_2Fin.dual_flowing hK)).le
  have h8 : s.sign * s.θ ≤ s.sign * j.θ := by
    have := abs_le.1 (hV j hj)
    cases s <;> simp only [Side.θ, Side.sign] <;> linarith
  have h9 : s.sign * ((stp a i).value y + s.θ * chi (dual K)) ≤ s.sign * ((stp a i).value y + j.θ * chi (dual K)) := by nlinarith
  have := div_le_div_of_nonneg_right h9 hl.le
  show -1 + s.sign * ((stp a i).value y + s.θ * chi (dual K)) / lam (dual K) ≤ -1 + s.sign * ((stp a i).value y + j.θ * chi (dual K)) / lam (dual K)
  linarith

/-- The field is the outward field. -/
theorem fldO_eq (hk : a.k = dual K) : fldO K a i = ofV a i := by
  unfold fldO
  rw [N69_2Fin.fldV_of, hk]; exact N63_1Fin.out_in K _

end IGBlueprint.Lib.N69_3Fin
