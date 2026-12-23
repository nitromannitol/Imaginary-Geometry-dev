import IGBlueprint.S31BanksData
import IGBlueprint.S34CellsData
import IGBlueprint.ContourCells
import IGBlueprint.S32WallsData
import IGBlueprint.Lib.N34_3_NoiseDefs

/-! The sample of the marked form of `bandNoise` (node 34.4), word for word as in
`tasks/34.4/NoiseMarkRoot.lean`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint.Lib.N34_3 (fp rayA)

variable {Ω : Type} [MeasurableSpace Ω]

/-- The sample of the marked form. -/
structure Marked (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) : Prop where
  hk : flowing k
  hp : IsProbabilityMeasure P
  hl : ordinarySample P (.plane (period k)) k z (π/2) h L
  hr : ordinarySample P (.plane (period k)) k z (-π/2) h R
  hc : conicPair (fp k) P ![π/2,3*π/2] H γ
  hae : ∀ᵐ x ∂P, (γ x 0).ground = (L x).ground ∧
    (γ x 0).companion (γ x 1) = ((L x).companion (R x)).addIndex 1 ∧
    (γ x 0).groundField (fp k) (H x) = moveField ⊤ z 0 (wallSection k L h x)
  hg : ∀ᵐ x ∂P, ∀ e, (ordinaryContour k (h x)).onDisks k (wallData L R x) z e

end IGBlueprint.Lib.N34_4
