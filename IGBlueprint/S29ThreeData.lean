import IGBlueprint.S29ConesData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def RightTraversal (k l r : ℝ) (c : Curve) (ν : Measure Curve) :=
  (∀ᵐ y ∂ν, Pasted c y .right ∧
    ∀ v : Pocket, v.ofChord c → v.side = .left → Disjoint y.finiteTrace (points v.dom)) ∧
  (∀ v : Pocket, v.ofChord c → v.side = .right → HasLawOn ν v.branch (adjLaw k l r)) ∧
  Across ν (fun v => v.ofChord c ∧ v.side = .right) Pocket.branch

def MiddleLaw (p : Seed) (θ : Fin 3 → ℝ) (ac : Ray × Ray) (J : Measure Ray) :=
  let B := fun l : Lens => l.based p (θ 0) ac.1 ∧ l.scaled
  let d₃₂ := (θ 2-θ 1)*p.σ
  let d₂₁ := (θ 1-θ 0)*p.σ
  (∀ l, B l → RightTraversal p.q (d₃₂/lam p.q-2) (d₂₁/lam p.q-2)
      (l.transit p (θ 2) ac.2) (J.map (l.transit p (θ 1)))) ∧
  AcrossLenses J B (fun l => l.transit p (θ 1))

variable {Ω : Type} [MeasurableSpace Ω]

def Lens.physicalError (l : Lens) (c : Curve) (s : Side) :=
  let A := pt '' frontier l.physical
  let y := s.select c c.rev
  let t := y.firstTime A
  y.run t ∈ A ∧ y.run t ≠ expPacked (s.select l.entry l.exit)

end IGBlueprint
