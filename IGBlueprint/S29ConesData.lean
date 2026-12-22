import IGBlueprint.LensFields

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def absoluteBanks (p : Seed) (θ φ : ℝ) (x y : Ray) :=
  let a := sheets p θ x
  let b := sheets p φ y 0
  ∀ l : Lens, l.incident (a 0) (a 1) →
    (∃ j : Lens, j.based p θ x ∧ j.dom = l.dom ∧ j.scaled) ∧
    (∃ j : Lens, j.based p θ x ∧ j.dom = l.dom ∧ j.chart = l.chart) ∧
    (l.calibrated (a 0) (a 1) → l.upright b b.packedLine)

def properLensGraph {U : Window} (p : Seed) (θ φ : ℝ) (h : Fld U) (x y : Ray) :=
  let a := Passage.logLine (around U 0) x p θ
  let b := Passage.logLine (around U 0) y p φ 0
  let w := coneWord p ((φ-θ)*p.σ)
  ∀ l : Lens, l.completeIn U (a 0) (a 1) →
    (∃ j : Lens, j.dom = l.dom ∧ j.completeIn U (a 0) (a 1) ∧
      j.scaled ∧ j.calibrated (a 0) (a 1)) ∧
    (l.scaled → l.calibrated (a 0) (a 1) →
      ∀ s ∈ b.I, packed (b.pos s) = l.entry →
      ∃ t ∈ b.I, s < t ∧ packed (b.pos t) = l.exit ∧
        l.crosses (b.packedTo t) ∧
        l.traversal (b.packedTo t) = graphPath p.q w (l.field p φ h))

end IGBlueprint
