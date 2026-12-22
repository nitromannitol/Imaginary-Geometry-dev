import IGBlueprint.FusionCells

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def jordanFilling (K : ℝ) (w : Word) (G : HGraph) :=
  FillingGraph K w G ∧
  ∀ (U : Window) (a b : Sph) (f : SphereMap),
    Bornology.IsBounded (points U) → StripChart f (onSphere U) a b →
      physicalFilling K w G f U

def insertsInChord (K : ℝ) (w : Word) (G : HGraph) :=
  jordanFilling K w G ∧
    ∀ z, inHalf z → ∀ᵐ g ∂w.field K, chordInsertions K w g z (G g)

def insertedFill (K : ℝ) (w : Word) := Classical.epsilon (insertsInChord K w)

end IGBlueprint
