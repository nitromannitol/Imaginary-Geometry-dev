import IGBlueprint.S56CircleData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def Radial.essentialPeak (P : Measure Radial) (m : ℕ) :=
  (∀ᵐ a ∂P, a.circleBound m) ∧ 0 < P {a | a.circlePeak m}

def ordinaryCircle (k ρ μ : ℝ) (M : ℕ) :=
  ∀ w v, sidedStart v →
    let P := OneRadial k ρ μ w v
    Radial.essentialPeak P (M-1) ∧
    (∀ j : ℕ, 1 ≤ j → j < M → 0 < P {a | (a.originalLevel j).Nonempty}) ∧
    ∀ᵐ a ∂P, (1 < M → (a.originalLevel 1).Nonempty) ∧
      ∀ j : ℕ, 1 ≤ j → j < M → a.originalDimension k ρ j

def planeLevels (k r : ℝ) (a : PlaneRay) :=
  let M := sourceMax k r
  planeMultiplicity a M ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ M →
      let A := a.path.exactLevel ({0}ᶜ) j
      A.Nonempty ∧ dimH A = ENNReal.ofReal (contactDimension k ((j-1 : ℝ)*r))

def twoPeaks (q ρ w v : ℝ) (m : ℕ) :=
  let P := OneRadial q ρ 0 w v
  Radial.essentialPeak P m ∧ 0 < P {a | a.circlePeak 1}

end IGBlueprint
