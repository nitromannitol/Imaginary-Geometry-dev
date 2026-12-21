import IGBlueprint.Lib.N62_4CapacityMatch

set_option autoImplicit false
noncomputable section
open Set Topology Complex
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N62_4
/-- The same physical transition maps the entire stopped track onto
its counterpart since the finite common capacity reparametrization
is surjective. -/
theorem matched_physical_track {a b : Stage} {T : ℂ→ℂ} {P Q : ℝ≥0} {φ : ℝ≥0→ℝ≥0}
    (hφm : MapsTo φ (Icc 0 P) (Icc 0 Q))
    (hφs : SurjOn φ (Icc 0 P) (Icc 0 Q))
    (he : ∀ t∈Icc 0 P,T (a.η t)=b.η (φ t)) :
    T '' a.track P=b.track Q := by
  ext z
  constructor
  · rintro ⟨w,⟨t,ht,rfl⟩,rfl⟩
    exact ⟨φ t,hφm ht,(he t ht).symm⟩
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨t,ht,rfl⟩ := hφs hu
    exact ⟨a.η t,⟨t,ht,rfl⟩,he t ht⟩

end IGBlueprint.Lib.N62_4
