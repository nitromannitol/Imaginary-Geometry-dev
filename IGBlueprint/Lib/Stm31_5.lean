import IGBlueprint.S31BanksData

/-! The statement of node 31.5 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 31.5. -/
abbrev n31_5 : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (hp : IsProbabilityMeasure P) (k θ φ : ℝ) (hk : flowing k)
    (b c : Background) (z w : ℂ) (h : Ω → Fld b.U) (g : Ω → Fld c.U)
    (a f : Ω → Ray)
    (h₁ : ordinarySample P b k z θ h a) (h₂ : ordinarySample P c k w φ g f),
    ∀ᵐ x ∂P,
      let A := Passage.ray b.U z (a x) k θ
      let B := Passage.ray c.U w (f x) k φ
      let V := b.U ⊓ c.U
      let F := restrictField V (h x) - restrictField V (g x)
      A.bankDeltas B F k θ φ ∧
      (F = 0 → differentAngles θ φ → ¬ A.sharedAny B)

end IGBlueprint.Lib.Stm
