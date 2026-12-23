import IGBlueprint.S48ConcatData
import IGBlueprint.OccupiedStrip

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def conicalPath (K : ℝ) (p : Seed) (h : PlaneField) :=
  if K < 8 then lowStrip K p h else highStrip K p h

def conicalTraceLaw (K : ℝ) (p : Seed) (G : PlaneField → Curve) :=
  HasLawOn (wpField p.r) (fun x : WPField p.r => (G x.rep).map (invert ∘ expPacked))
    (wpTrace K (p.r/lam K-2) (-p.b/Real.sqrt K))

def conicalConclusion (K : ℝ) (p : Seed) :=
  let G := conicalPath K p
  let P := wpField p.r
  let F := sectorField p
  inwardGraph K p G ∧ conicalTraceLaw K p G ∧
  (K < 8 → occupiedLow K p) ∧
  (8 ≤ K → Conditional P (sectorWalls p ∘ F) F (highChordKernel K p)) ∧
  (∃ D : PlaneDictionary, D.dense p rationalAngles) ∧
  (∀ D : PlaneDictionary, D.dense p rationalAngles →
    ∀ᵐ x ∂P,
      let h := x.rep
      let X := G h
      let d := sectorWalls p h
      let b := wallLines p d
      sectorShape K p d ∧ sectorFrontiers p d X ∧
      (∀ A, IsComp X.onLogᶜ A → A ≠ b.1.below → A ≠ b.2.above → Bornology.IsBounded A) ∧
      X.trace = strictRanges D p h ∧ (X.map expPacked).trace = strictPhysical D p h ∧
      b.1.packedLine ≠ b.2.packedLine ∧
      (p.r = period p.q/2 → b.1.packedLine.map expPacked = b.2.packedLine.map expPacked))

end IGBlueprint
