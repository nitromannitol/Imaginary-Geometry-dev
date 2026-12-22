import IGBlueprint.S55LevelsData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! In the original circle we distinguish first type by the live
gap at the *first* visit. Levels themselves count all visits. -/

def sidedStart (v : ℝ) := v = fullTurn ∨ v = 0

def Radial.original (a : Radial) := circle \ {cis (a.W 0)}

def Radial.originalLevel (a : Radial) := a.path.exactLevel a.original

def Radial.typeLevel (a : Radial) (forced : Bool) :=
  a.path.exactLevel (a.firstCircle forced)

def Radial.circleBound (a : Radial) (m : ℕ) :=
  ∀ z ∈ a.original, a.path.visits (pt z) ≤ (m : ℕ∞)

def Radial.circlePeak (a : Radial) (m : ℕ) :=
  a.circleBound m ∧ (m = 0 ∨ (a.originalLevel m).Nonempty)

def certainFirst (K ρ : ℝ) (a : Radial) :=
  (avoid K ≤ ρ → a.firstCircle true = ∅) ∧
    (ρ < avoid K → (a.firstCircle true).Nonempty ∧
      dimH (a.firstCircle true) = ENNReal.ofReal (forcedDim K ρ))

def highCircle (K ρ μ : ℝ) :=
  ∀ w v, sidedStart v → ∀ᵐ a ∂OneRadial K ρ μ w v,
    dimH (a.typeLevel false 1) = 1 ∧ (a.typeLevel false 2).Nonempty ∧
    (a.typeLevel false 2).Countable ∧ a.circlePeak 2 ∧
    a.firstCircle true = a.typeLevel true 1 ∧ certainFirst K ρ a

def circleDimension (q ρ : ℝ) (j : ℕ) :=
  1-j*(ρ+2)*(j*(ρ+2)+2-q/2)/q

def Radial.originalDimension (a : Radial) (q ρ : ℝ) (j : ℕ) :=
  (a.originalLevel j).Nonempty →
    dimH (a.originalLevel j) = ENNReal.ofReal (circleDimension q ρ j)

def lowCircle (K ρ μ : ℝ) :=
  let J := bankJ K ρ
  ∀ w v, sidedStart v →
    let P := OneRadial K ρ μ w v
    (∀ᵐ a ∂P,
      a.firstCircle false = a.typeLevel false 1 ∧
      dimH (a.firstCircle false) = ENNReal.ofReal (2-8/K) ∧
      dimH (a.typeLevel true 1) = ENNReal.ofReal (circleDimension K ρ 1) ∧
      a.circleBound (J-1) ∧ ∀ j, 2 ≤ j → j < J →
        a.originalLevel j = a.typeLevel true j ∧ a.originalDimension K ρ j) ∧
    ∀ j, 2 ≤ j → j < J → 0 < P {a | (a.originalLevel j).Nonempty}

def counterAllSpectra (K ρ μ : ℝ) :=
  let r := (ρ+2)*lam K
  counterSpectrum K ρ μ ∧
  (∀ w v, sidedStart v → ∀ᵐ a ∂OneRadial K ρ (-μ) w v,
    certainFirst K ρ a ∧
    (K < 8 → dimH (a.firstCircle false) = ENNReal.ofReal (2-8/K)) ∧
    (8 ≤ K → hasArc (a.firstCircle false)) ∧
    (K < 8 → 2*lam K ≤ r → a.circleBound 1)) ∧
  (8 ≤ K → highCircle K ρ (-μ)) ∧
  (K < 8 → r < 2*lam K → lowCircle K ρ (-μ))

end IGBlueprint
