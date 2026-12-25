import MoT.S11M2YE

/-!
# 11.M2 and 11.Y: equal lengths on the forced slit; the law of the second access of its root
-/

set_option autoImplicit false
noncomputable section

namespace MoT.S11M2

open scoped MeasureTheory ProbabilityTheory Set Filter Topology NNReal ENNReal Real Classical in
/-- **11.M2**: equal lengths for all pairs of points over the same point of the slit, the root and the tip included. -/
theorem equal_slit : ∀ {γ w : ℝ} (hγ : γ ∈ Set.Ioo 0 2) (hw : γ ^ 2 / 2 < w) {Ω : Type} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {S : Ω → IGBlueprint.Stage} {G : Ω → IGBlueprint.HField} {σ : IGBlueprint.Test IGBlueprint.hWin} (hS : MoT.Anc.SlitSample γ w P S G σ),
    ∀ᵐ ω ∂P, ∀ x ∈ Set.Icc (-1 : ℝ) 0, ∀ x' : ℝ, 0 ≤ x' → MoT.Anc.bdry (MoT.Anc.slitMap (S ω)) x = MoT.Anc.bdry (MoT.Anc.slitMap (S ω)) x' →
      qLenOn γ MoT.Sk11.offTwo (MoT.Anc.fieldS γ w σ (S ω) (G ω)) (Set.Icc x 0) = qLenOn γ MoT.Sk11.offTwo (MoT.Anc.fieldS γ w σ (S ω) (G ω)) (Set.Icc 0 x') := equal_slit'

open scoped MeasureTheory ProbabilityTheory Set Filter Topology NNReal ENNReal Real Classical in
/-- **11.Y**: `y` is a random variable, and the law of (field off the bump, `y`) is absolutely continuous with respect to the image of
`P_H(dh) ν_h(du)`. -/
theorem law_access : ∀ {γ w : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω} {S : Ω → IGBlueprint.Stage} {G : Ω → IGBlueprint.HField} {σ : IGBlueprint.Test IGBlueprint.hWin} (hγ : γ ∈ Set.Ioo 0 2) (hw : γ ^ 2 / 2 < w) (hS : MoT.Anc.SlitSample γ w P S G σ) {y : Ω → ℝ}
    (hy : ∀ᵐ ω ∂P, 0 < y ω ∧ MoT.Anc.bdry (MoT.Anc.slitMap (S ω)) (y ω) = 0),
    AEMeasurable y P ∧
    ∀ A : Set (IGBlueprint.Fld MoT.Sk11.offBump × ℝ), MeasurableSet A →
      (∀ᵐ h ∂MoT.Sk11.lawS γ w σ, ∀ᵐ u ∂(qLenOn γ MoT.Sk11.offTwo h).restrict (Set.Ioi 0), (IGBlueprint.restrictField MoT.Sk11.offBump h, u) ∉ A) →
      ∀ᵐ ω ∂P, (IGBlueprint.restrictField MoT.Sk11.offBump (MoT.Anc.fieldS γ w σ (S ω) (G ω)), y ω) ∉ A := law_access'

end MoT.S11M2
