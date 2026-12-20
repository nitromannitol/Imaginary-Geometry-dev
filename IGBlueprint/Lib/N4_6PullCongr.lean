import IGBlueprint.Lib.N4_6FieldCompose

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_6FieldRead
open IGBlueprint

/-- The frozen distribution pullback depends only on the map and additive
correction on the open observation window. -/
theorem pullAdd_congr_on {U V : Window} {f g : ℂ → ℂ} {a b : ℂ → ℝ} (h : Fld U)
    (hfg : EqOn f g (points V)) (hab : EqOn a b (points V)) :
    pullAdd V f a h = pullAdd V g b h := by
  have hde := hfg.deriv V.isOpen
  have him := hfg.image_eq
  have hi (φ : Test V) : (∫ z, a z * φ z) = ∫ z, b z * φ z := by
    apply integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ points V
    · rw [hab hz]
    · rw [image_eq_zero_of_notMem_tsupport (fun ht => hz (φ.tsupport_subset ht)),mul_zero,mul_zero]
  unfold pullAdd
  congr 1
  funext k
  apply propext
  constructor
  · intro hk φ
    obtain ⟨ψ,hψ,hj,hv⟩ := hk φ
    refine ⟨ψ,him ▸ hψ,fun z hz => ?_,?_⟩
    · rw [← hfg hz,← hde hz]
      exact hj z hz
    · rwa [← hi]
  · intro hk φ
    obtain ⟨ψ,hψ,hj,hv⟩ := hk φ
    refine ⟨ψ,him.symm ▸ hψ,fun z hz => ?_,?_⟩
    · rw [hfg hz,hde hz]
      exact hj z hz
    · rwa [hi]

end IGBlueprint.Lib.N4_6FieldRead
