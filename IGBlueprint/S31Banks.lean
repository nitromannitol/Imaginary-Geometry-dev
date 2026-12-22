import IGBlueprint.S31BanksData
import IGBlueprint.Lib.N31_5Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

variable {Ω : Type} [MeasurableSpace Ω]

/-- 31.5. Actual representatives are compared on the common open
set. They may be coupled arbitrarily. -/
theorem n31_5 (P : Measure Ω) (hp : IsProbabilityMeasure P) (k θ φ : ℝ) (hk : flowing k)
    (b c : Background) (z w : ℂ) (h : Ω → Fld b.U) (g : Ω → Fld c.U)
    (a f : Ω → Ray)
    (h₁ : ordinarySample P b k z θ h a) (h₂ : ordinarySample P c k w φ g f) :
    ∀ᵐ x ∂P,
      let A := Passage.ray b.U z (a x) k θ
      let B := Passage.ray c.U w (f x) k φ
      let V := b.U ⊓ c.U
      let F := restrictField V (h x) - restrictField V (g x)
      A.bankDeltas B F k θ φ ∧
      (F = 0 → differentAngles θ φ → ¬ A.sharedAny B) := by
  exact Lib.N31_5Fin.n31_5 P hp k θ φ hk b c z w h g a f h₁ h₂

end IGBlueprint
