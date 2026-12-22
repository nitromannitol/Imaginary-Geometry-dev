import IGBlueprint.Lib.N7_3
import IGBlueprint.Lib.N7_2Algebra
import IGBlueprint.Lib.N9_3_WallLevels

set_option autoImplicit false

/-! 9.3/36. Every mark of a wall is a jump of any almost everywhere equal function. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3
open IGBlueprint IGBlueprint.Lib

theorem JumpCount {u : Wall} (hu : u.valid) (hd : ∀ i, u.diff i ≠ 0)
    {m : ℕ} {b : Fin m → ℝ} {f : ℝ → ℝ}
    (he : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), u.val r = f r)
    (hc : ∀ r > 0, r ∉ Set.range b → ∀ᶠ t in 𝓝 r, f t = f r) :
    u.steps.length ≤ m := by
  have hmem : ∀ i : u.Idx, u.pos i ∈ Set.range b := by
    intro i
    by_contra hi
    have hf := hc _ (hu.2 i) hi
    have h1 : u.val (u.pos i) = f (u.pos i) := by
      obtain ⟨c, hcr, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
        ((right_const u (u.pos i)).and (hf.filter_mono nhdsWithin_le_nhds))
      obtain ⟨t, ht, hp⟩ := exists_of_ae_pos he (hu.2 i).le hcr
      have h := hsub ht
      exact h.1.symm.trans (hp.trans h.2)
    have h2 : u.prior (u.pos i) = f (u.pos i) := by
      obtain ⟨l, hlr, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1
        ((left_const u (u.pos i)).and (hf.filter_mono nhdsWithin_le_nhds))
      obtain ⟨t, ht, hp⟩ := exists_of_ae_pos he (le_max_right l 0) (max_lt hlr (hu.2 i))
      have h := hsub ⟨(le_max_left l 0).trans_lt ht.1, ht.2⟩
      exact h.1.symm.trans (hp.trans h.2)
    refine hd i ?_
    rw [← N7_2Algebra.Wall.val_sub_prior_pos hu i, h1, h2, sub_self]
  choose g hg using hmem
  have hinj : Function.Injective g := fun i j h =>
    hu.1.injective (by rw [← hg i, ← hg j, h])
  simpa using Fintype.card_le_of_injective g hinj

end IGBlueprint.Lib.N9_3
