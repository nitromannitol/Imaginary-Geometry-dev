import IGBlueprint.S31WindingData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- The directed graph at w, read in a representative of the plane field. -/
def planeGraphAt (k θ : ℝ) (h : PlaneField) (w : ℂ) :=
  let p := Seed.flow k 0 0
  let g := moveField ⊤ w (θ*chi k) h
  (planeVersion p (reduceField p.r g)).path.map (translate w)

variable {Ω : Type} [MeasurableSpace Ω] {U : Window}

def TreeSample.interfaces (a b : TreeSample U Ω) (w : ℕ → ℂ) (k θ : ℝ)
    (x : Ω) (o : ℂ) (s : ℝ) (H₀ : PlaneField) :=
  let B := Metric.ball o s
  let J := a.bankIndex w x - b.bankIndex w x
  ∃ Z ⊆ dyadicSeeds ⊤, Z.Finite ∧ Disjoint Z (closure B) ∧
    let S := ⋃ z ∈ Z, (planeGraphAt k (θ+π) H₀ z).finiteTrace
    (∀ j, w j ∈ B → w j ∉ S) ∧
    ∃ g : ℂ → ℝ, Measurable g ∧ (∃ C, ∀ z ∈ B, |g z| ≤ C) ∧
      Represents (a.field x - b.field x) B g ∧
      ∀ A, IsComp (B \ S) A →
        ∃ c : ℤ, (∀ j, w j ∈ A → J j = c) ∧ ∀ᵐ z ∂volume.restrict A, g z = period k*c

def denseRays (P : Measure Ω) (m : ℂ → ℝ) (k θ : ℝ)
    (z : ℕ → ℂ) (h : Ω → Fld U) (γ : Ω → ℕ → Ray) :=
  properMean U m ∧ denseList U z ∧ SameField (.proper U m) k P z (fun _ => θ) h γ

end IGBlueprint
