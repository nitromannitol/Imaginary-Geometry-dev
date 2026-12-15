import IGBlueprint.S38Chord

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

/-- 38.3. A left adjacent force has gap 2π in the disk. -/
theorem n38_3 (K ρ μ w : ℝ) (hK : 4 < K) (hr : crit K < ρ) :
    ∀ᵐ r ∂OneRadial K ρ μ w fullTurn,
      let A := r.firstCircle true
      let B := r.firstCircle false
      (avoid K ≤ ρ → A = ∅) ∧
      (ρ < avoid K → dimH A = ENNReal.ofReal (forcedDim K ρ)) ∧
      (K < 8 → dimH B = ENNReal.ofReal (2-8/K)) ∧
      (8 ≤ K → hasArc B ∧ ∃ z ∈ B, 2 ≤ r.path.visits (pt z)) := by
  sorry

def diskMultiplicity (r : Radial) (M : ℕ) :=
  r.path.maxVisits (disc \ {pt 0}) M ∧
    ∀ z ∈ unitCircle, z ≠ cpt (r.W 0) → r.path.visits z ≤ (↑(M-1 : ℕ) : ℕ∞)

def planeMultiplicity (a : PlaneRay) (M : ℕ) :=
  a.path.maxVisits (({pt 0,pole} : Region)ᶜ) M

/-- 38.6. In reciprocal coordinates the angular drift changes
sign. The initial disk gap includes both endpoints. -/
theorem n38_6 (K ρ μ : ℝ) (M : ℕ) (hK : 4 < K) (hr : crit K < ρ)
    (hm : ∀ᵐ a ∂wpLaw K ρ μ, planeMultiplicity a M) :
    (∀ w, ∀ v ∈ Icc (0 : ℝ) fullTurn,
      ∀ᵐ r ∂OneRadial K ρ (-μ) w v, diskMultiplicity r M) ∧
    ∀ s, ∀ᵐ a ∂wpLaw K ρ μ,
      a.freshTip s ∧ accesses (a.inv s) (pt (a.η s)) = {cpt (a.w s)} := by
  sorry

end IGBlueprint
