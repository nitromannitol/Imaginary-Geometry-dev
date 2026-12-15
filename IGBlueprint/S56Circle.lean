import IGBlueprint.S55Levels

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

/-- 56.1. The other initial side follows by reflection and
reversal of the finite drift. -/
theorem n56_1 (K ρ μ : ℝ) (hK : 8 ≤ K) (hr : crit K < ρ) :
    highCircle K ρ μ := by
  sorry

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

/-- 56.4. Simultaneous a.s. upper bound, and a positive chance
for each exact level. These have different quantifiers. -/
theorem n56_4 (K r μ : ℝ) (hK : narrow K)
    (hr : r ∈ Ioo (period (dual K)/2) (2*lam K)) :
    lowCircle K (r/lam K-2) μ := by
  sorry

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

/-- 56.5. Quotient observation is in the signed convention of
Seed.counter. The disk coordinate is obtained by inversion. -/
theorem n56_5 (K α β : ℝ) (hK : 4 < K) (ha : α ≤ -3*chi (dual K)/2) :
    let p := Seed.counter K α β
    p.good ∧ p.r = -fullTurn*(chi (dual K)+α) ∧
    crit K ≤ p.ρ ∧ p.μ = β/Real.sqrt K ∧
    PlaneGraph p ∧ (∃ F, PlaneVersion p F) ∧
    (∀ U m, properData U m → ProperGraph p U m ∧
      ∀ V O, exitWindow V U → exitWindow O U → insideCompactly V O → ExitGraph p m V O U) ∧
    (crit K < p.ρ → counterAllSpectra K p.ρ p.μ) := by
  sorry

end IGBlueprint
