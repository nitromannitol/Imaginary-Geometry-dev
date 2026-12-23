import IGBlueprint.S80Clock
import IGBlueprint.Lib.N79_1SndReach

/-! `SepLevels` from node 80.1: at Lebesgue-a.e. level the grown cut is a.s. separated. -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Root79Line2

open IGBlueprint AnnularCut IGBlueprint.Root79Transport MeasureTheory Set

/-- `SepLevels` from the separation clause of node 80.1. -/
theorem sepLevels_of (p : PairParameters)
    (h80 : ∀ I : AnnularCut, Good p I → ∀ᵐ s ∂(volume.restrict (Ioo 0 I.modulus)),
      ∀ᵐ h ∂I.gaussian p, (I.unselectedGrowth p s h).separated) :
    IGBlueprint.Root79Reach.SepLevels p := by
  intro I good a b ha hab hb
  have H := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo ha.le hb.le) (h80 I good)
  have : NeZero (volume.restrict (Ioo a b) : Measure ℝ) :=
    ⟨by rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero, not_le]; exact sub_pos.2 hab⟩
  obtain ⟨s, hs, hm⟩ := (H.and (ae_restrict_mem measurableSet_Ioo)).exists
  exact ⟨s, hm, hs⟩

/-- The same, citing node 80.1. -/
theorem sepLevels_of_n80_1 (p : PairParameters) (hp : p.good) : IGBlueprint.Root79Reach.SepLevels p :=
  sepLevels_of p fun I good =>
    ((n80_1 p hp I.outer good.1.1 good.2.2).2.2 I good.1 good.2.1 rfl).mono fun _ hs => hs.mono fun _ hh => hh.1

end IGBlueprint.Root79Line2

#print axioms IGBlueprint.Root79Line2.sepLevels_of
#print axioms IGBlueprint.Root79Line2.sepLevels_of_n80_1
