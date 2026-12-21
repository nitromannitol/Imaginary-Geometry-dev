import IGBlueprint.S56Circle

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

/-- 56.6. In the disk use all gaps for the interior maximum.
The probability assertions on the circle concern sided starts. -/
theorem n56_6 (k ρ μ : ℝ) (hk : flowing k) (hr : -2 < ρ) :
    let r := (ρ+2)*lam k
    let M := sourceMax k r
    (∀ᵐ a ∂wpLaw k ρ μ, planeLevels k r a) ∧
    (∀ w, ∀ v ∈ Icc 0 fullTurn, ∀ᵐ a ∂OneRadial k ρ (-μ) w v, diskMultiplicity a M) ∧
    ordinaryCircle k ρ (-μ) M := by
  sorry

/-- 56.7. The event includes the case of no original points. -/
theorem n56_7 (q ρ μ w v : ℝ) (hv : sidedStart v)
    (hq : (flowing q ∧ -2 < ρ) ∨ (narrow q ∧ crit q < ρ)) :
    0 < OneRadial q ρ μ w v {a | a.circleBound 1} := by
  sorry

def twoPeaks (q ρ w v : ℝ) (m : ℕ) :=
  let P := OneRadial q ρ 0 w v
  Radial.essentialPeak P m ∧ 0 < P {a | a.circlePeak 1}

/-- 56.10. Examples for (3.19) and (4.4). -/
theorem n56_10 (w v : ℝ) (hv : sidedStart v) :
    sourceMax 3 (lam 3/2) = 3 ∧ twoPeaks 3 (-3/2) w v 2 ∧
    bankJ 5 (-4/3) = 4 ∧ intrinsicMax 5 = 2 ∧ twoPeaks 5 (-4/3) w v 3 := by
  sorry

end IGBlueprint
