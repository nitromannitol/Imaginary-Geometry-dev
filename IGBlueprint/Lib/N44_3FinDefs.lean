import IGBlueprint.S44OrderData
import IGBlueprint.Lib.N44_2FinDefs

/-!
# Node 44.3: the statement and the steps

Below it `flipField` and `radialTarget` differ. Here they are `N43_3Fin.flip` and `N33_1Rep.radialTarget`, through the definitions of 44.2.
`Statement` is the statement.

Steps, each of which stands alone:
* `BandStep`: in the band `[0, K/2 - 4]` the first landing is on the right shore, so the arms stay in the half-plane;
* `CrossStep` (deterministic): the two arms together are a crosscut;
* `DiskStep` (deterministic): the side of the opening is a Jordan disc bounded by the arms and the shore between their ends.

Everything else is 44.1, 44.2 (applied to the word and to its complement) and the past of 44.1 at a point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N44_3Fin

export IGBlueprint (betweenArms)

export IGBlueprint.Lib.N44_2Fin (highFill highConclusion)
export IGBlueprint (highProjections)

open IGBlueprint
open IGBlueprint.Lib.N43_3Fin (flip)

/-- The two arms of 43.3 with the mirrored field. -/
def matchingPair (K : ℝ) (w : Word) (z : ℂ) (h : HField) : ArmPair := N43_3Fin.matchingPair flip K w z h

/-- **Node 44.3**. -/
def Statement : Prop :=
  ∀ (K : ℝ) (w : Word) (U : Window) (a b : Sph) (f : SphereMap)
    (_hK : 8 ≤ K) (_hw : w.filling K) (_hn : w.nonneg) (_hb : Bornology.IsBounded (points U))
    (_hf : StripChart f (onSphere U) a b),
    let B := fun j F => highConclusion K j U F ∧ highProjections K j U F ∧
      ∀ z ∈ H, ∀ᵐ h ∂j.field K, betweenArms K j z h
    B w f ∧ B (w.complement K) (f ∘ exchange)

/-! ### The steps -/

/-- **No wrong landing in the band**: both arms stay in the half-plane up to their ends. -/
def BandStep : Prop := N43_3Fin.Statement flip → ∀ (K : ℝ) (w : Word) (v : ℂ), 8 ≤ K → w.filling K → w.nonneg → v ∈ H →
  ∀ᵐ g ∂w.field K, ∀ s : Side, (N44_1Fin.leg K w s v g).openTrace ⊆ half

/-- **The two arms are a crosscut.** -/
def CrossStep : Prop := ∀ (z : SeedList) (a : Side → ℕ → Curve) (m : ℕ), N44_1Fin.Legs z a → (∀ s, (a s m).openTrace ⊆ half) →
  Crosscut half ((a .left m).rev.join (a .right m))

/-- **The side of the opening is a Jordan disc.** -/
def DiskStep : Prop := ∀ (z : SeedList) (a : Side → ℕ → Curve) (m : ℕ), N44_1Fin.Legs z a → (∀ s, (a s m).openTrace ⊆ half) →
  JordanDisk (N44_1Fin.opening (a .left m) (a .right m)) ∧
    frontier (N44_1Fin.opening (a .left m) (a .right m)) =
      (linePiece (value (a .left m).finish).re (value (a .right m).finish).re).trace ∪ (a .left m).trace ∪ (a .right m).trace

structure All : Prop where
  band : BandStep
  cross : CrossStep
  disk : DiskStep

end IGBlueprint.Lib.N44_3Fin
