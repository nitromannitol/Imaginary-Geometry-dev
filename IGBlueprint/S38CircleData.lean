import IGBlueprint.S38ChordData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- Use the gap at first contact, irrespective of the initial
semicircle. The passive mark at ρ = 0 is transported as well. -/
def Radial.firstCircle (r : Radial) (forced : Bool) :=
  {z ∈ circle | z ≠ cis (r.W 0) ∧
    ∃ t, r.tip t = z ∧ (∀ s < t, r.tip s ≠ z) ∧
      (forced = true ↔ r.oneGap t = 0 ∨ r.oneGap t = fullTurn)}

def forcedDim (K ρ : ℝ) := 1-(ρ+2)*(ρ+4-K/2)/K

def hasArc (A : Set ℂ) :=
  ∃ x y : ℝ, x < y ∧ y-x < fullTurn ∧ cis '' Icc x y ⊆ A

def diskMultiplicity (r : Radial) (M : ℕ) :=
  r.path.maxVisits (disc \ {pt 0}) M ∧
    ∀ z ∈ unitCircle, z ≠ cpt (r.W 0) → r.path.visits z ≤ (↑(M-1 : ℕ) : ℕ∞)

def planeMultiplicity (a : PlaneRay) (M : ℕ) :=
  a.path.maxVisits (({pt 0,pole} : Region)ᶜ) M

end IGBlueprint
