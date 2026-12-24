import IGBlueprint.Lib.N79_1RulStyTrn
import IGBlueprint.Lib.N79_1RulOrdDck
import IGBlueprint.Lib.N29_5Projection

/-!
# Step 1b of 79.1, `StayStep`: the closed gap between two lines

`mem_gap`: a point which is not below the lower line and not above the upper one is in the closure of the open gap, if the two lines have no common arc.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1RulSty

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1RulOrd
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

/-- **The closure of the gap.** -/
theorem mem_gap {x y : Passage} (hx : ProperLine x.pos) (hy : ProperLine y.pos) (Ix : x.I = univ) (Iy : y.I = univ) (hl : x.lower y)
    (hn : ¬ x.sharedAny y) {z : ℂ} (h1 : z ∉ downSet x.pos) (h2 : z ∉ upSet y.pos) : z ∈ closure (upSet x.pos ∩ downSet y.pos) := by
  obtain ⟨hU, -, -, -, -⟩ := hx.sides
  obtain ⟨-, hD, -, hc, -⟩ := hy.sides
  have h0 : ∀ t, y.pos t ∉ downSet x.pos := fun t ht =>
    (N29_5Fin.mem_closure_upSet hx).1 (hl.2.2.2 ⟨t, rfl⟩) ht
  by_cases hr : z ∈ range y.pos
  · obtain ⟨t, rfl⟩ := hr
    have key : ∀ v, v < t → ∃ r ∈ Ioo v t, y.pos r ∈ closure (upSet x.pos ∩ downSet y.pos) := fun v hv => by
      obtain ⟨w, hw1, hw2⟩ := exists_between hv
      by_contra hno
      push Not at hno
      refine hn ?_
      obtain ⟨w', hw3, hw4⟩ := exists_between hw2
      have hall : ∀ r ∈ Icc w w', y.pos r ∈ range x.pos := fun r hr => by
        by_contra h3
        have h4 : y.pos r ∈ upSet x.pos := by
          by_contra h5
          exact h3 (N29_5Fin.mem_range_of_notMem hx h5 (h0 r))
        exact hno r ⟨hw1.trans_le hr.1, hr.2.trans_lt hw4⟩ (hU.inter_closure ⟨h4, (hy.subset_closure_sides ⟨r, rfl⟩).2⟩)
      have hI : ∀ r, r ∈ x.I := fun r => by rw [Ix]; trivial
      have hI' : ∀ r, r ∈ y.I := fun r => by rw [Iy]; trivial
      obtain ⟨p, q, -, -, h2 | h2⟩ := piece_of_range hx hy hw3 hall
      · exact ⟨p, hI p, q, hI q, w, hI' w, w', hI' w', h2.1, hw3.ne, h2.2⟩
      · exact ⟨q, hI q, p, hI p, w', hI' w', w, hI' w, h2.1, hw3.ne', h2.2⟩
    rw [← closure_closure]
    refine mem_closure_iff_nhds.2 fun N hN => ?_
    obtain ⟨v, hv, hvN⟩ := mem_nhdsLE_iff_exists_Ioc_subset.1 (nhdsWithin_le_nhds (hy.cont.continuousAt hN) : y.pos ⁻¹' N ∈ 𝓝[≤] t)
    obtain ⟨r, hr, h3⟩ := key v hv
    exact ⟨_, hvN ⟨hr.1, hr.2.le⟩, h3⟩
  · have h3 : z ∈ downSet y.pos := by
      by_contra h4; exact hr (N29_5Fin.mem_range_of_notMem hy h2 h4)
    rw [inter_comm]
    exact hD.inter_closure ⟨h3, (N29_5Fin.mem_closure_upSet hx).2 h1⟩

theorem far_deck (e : Side) (j : ℤ) (f : ℝ → ℂ) (z : ℂ) : deck (-j) z ∈ far e f ↔ z ∈ far e (deck j ∘ f) := by
  have hf : deck j ∘ f = fun t => f t + ((fullTurn * j : ℝ) : ℂ) * Complex.I := funext fun t => deck_eq j _
  have hz : deck (-j) z + ((fullTurn * j : ℝ) : ℂ) * Complex.I = z := by rw [← deck_eq, deck_deck, neg_add_cancel, deck_zero]
  have hi : Function.Injective fun w : ℂ => w + ((fullTurn * j : ℝ) : ℂ) * Complex.I := add_left_injective _
  rw [hf]
  cases e
  · show _ ∈ downSet _ ↔ _ ∈ downSet _
    rw [N29_5.downSet_translate]
    conv_rhs => rw [← hz]
    exact (hi.mem_set_image).symm
  · show _ ∈ upSet _ ↔ _ ∈ upSet _
    rw [N29_1.upSet_translate]
    conv_rhs => rw [← hz]
    exact (hi.mem_set_image).symm

end IGBlueprint.Lib.N79_1RulSty
