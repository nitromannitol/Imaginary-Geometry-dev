import IGBlueprint.S38CircleData
import IGBlueprint.Lib.N39_1Thin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Euclidean condenser capacity and annular crossings. -/

structure RingDomain where
  lo : ℝ
  hi : ℝ
deriving Inhabited

namespace RingDomain

def valid (A : RingDomain) := 0 < A.lo ∧ A.lo < A.hi
def fits (A O : RingDomain) := A.valid ∧ O.valid ∧ O.lo < A.lo ∧ A.hi < O.hi

def atScale (A : RingDomain) (x : ℂ) (r : ℝ) :=
  win {z | ‖z-x‖ ∈ Ioo (r*A.lo) (r*A.hi)}

def base (A : RingDomain) := A.atScale 0 1

def crossed (O : RingDomain) (x : ℂ) (r : ℝ) (K : Set ℂ) :=
  ∀ s ∈ Ioo (r*O.lo) (r*O.hi), ∃ z ∈ K, ‖z-x‖ = s

end RingDomain

def boundedBudget (U : Window) (z : ℂ) (a : ℝ≥0 → ℂ) :=
  Continuous a ∧ a 0 = z ∧ range a ⊆ points U ∧
    ∃ M, ∀ s, capacity U (a '' Icc 0 s) ≤ M

def thinBoundary (U : Window) (z : ℂ) :=
  ∃ F ⊆ frontier (points U), dimH F = 0 ∧
    ∀ a, boundedBudget U z a → ∀ w ∈ frontier (points U), MapClusterPt w atTop a → w ∈ F

def ringEstimate (A O : RingDomain) (C : ℝ) :=
  ∀ (U : Window), IsConnected (points U) → Bornology.IsBounded (points U) →
    ∀ x ∈ frontier (points U), ∀ (K : Set ℂ), IsCompact K → K ⊆ points U →
    ∀ (n : ℕ) (r : Fin n → ℝ), (∀ j, 0 < r j ∧ O.crossed x (r j) K) →
    Pairwise (fun i j => Disjoint (points (O.atScale x (r i))) (points (O.atScale x (r j)))) →
      ∑ j, capacity (O.atScale x (r j))
        ((points U)ᶜ ∩ closure (points (A.atScale x (r j)))) ≤ C * capacity U K

/-- 39.1. Finite subcollections suffice for the sum. Only
disjointness and the fixed annulus ratios enter the inequality. -/
theorem n39_1 :
    (∀ (U : Window), IsConnected (points U) → Bornology.IsBounded (points U) →
      ∀ z ∈ points U, thinBoundary U z) ∧
    ∀ A O : RingDomain, A.fits O → ∃ C : ℝ, 0 < C ∧ ringEstimate A O C := by
  exact ⟨fun U _ _ z _ => Lib.N39_1Thin.thin U z, fun A O h =>
    let ⟨C, hC, hR⟩ := Lib.N39_1.ring_bound h.2.1.1 h.2.2.1 h.1.2 h.2.2.2
    ⟨C, hC, fun U _ _ x _ K hK hKU n r hr hd => hR U x K hK hKU n r hr hd⟩⟩

end IGBlueprint
