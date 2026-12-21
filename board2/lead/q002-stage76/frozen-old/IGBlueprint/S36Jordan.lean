import IGBlueprint.JordanOrder
import IGBlueprint.S36Incident

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- Conditional product in contour directions. The chart on the
past runs from infinity to z, so it uses the exchanged ends. -/
def wideBlocks (K : ℝ) :=
  let k := dual K
  let d := crit K
  let f := fun z w e => (Classical.epsilon fun l : Lens =>
    l.atWalls k w e ∧ l.scaled).chartAt z
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray),
    IsProbabilityMeasure P →
    ordinarySample P (.plane (period k)) k z (π/2) h L →
    ordinarySample P (.plane (period k)) k z (-π/2) h R →
    let c := ordinaryContour k ∘ h
    let Z := wallData L R
    (∀ᵐ x ∂P, ∀ e, StripChart (f z (Z x) e)
      (onSphere ((c x).openSide z e)) (pt z) pole) ∧
    Given P Z (fun x => ((c x).side z .right,(c x).side z .left))
      (fun w => (chordIn (f z w .right) K .bare).prod
        (chordIn (f z w .left ∘ exchange) K (.adjacent d d)))

/-- 36.2. The graph has no wall or dense-family input. Its field
is absolute with signed heights −λ',+λ' before the chart change. -/
theorem n36_2 (K : ℝ) (hK : 4 < K) :
    intrinsicPlain K (plainFill K) ∧
    (∀ G, intrinsicPlain K G → G =ᵐ[Word.bare.field K] plainFill K) ∧
    (∀ (U : Window) (x y : Sph) (f : SphereMap), Bornology.IsBounded (points U) →
      StripChart f (onSphere U) x y → physicalFilling K .bare (plainFill K) f U) ∧
    (8 ≤ K → wideBlocks K) := by
  sorry

end IGBlueprint
