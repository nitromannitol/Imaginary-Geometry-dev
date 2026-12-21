import IGBlueprint.RadialCover

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Physical curves here are in the common outward half-plane.
Changing the temporary target changes the boundary root. The
genuine intervals retain their real coordinates in this plane. -/

def Candidate.outward (d : Candidate) := exchange ∘ d.frame

def Candidate.root (d : Candidate) := (value (d.outward (pt 0))).re

def Candidate.front (d : Candidate) (K : ℝ) (w : Word) (g : HField) (s : Side) :=
  let L := d.slit K w g
  (d.walks K w g s).map (d.outward ∘ L.state.chart)

def Candidate.stem (d : Candidate) (K : ℝ) (w : Word) (g : HField) :=
  (d.slit K w g).state.past.map d.outward

def Candidate.direction (d : Candidate) (z : Sph) : Side :=
  if (value z).re < d.root then .left else .right

def Curve.commonIncoming (A B : Curve) (t v : ℝ) :=
  t ∈ Ioc (0 : ℝ) 1 ∧ v ∈ Ioc (0 : ℝ) 1 ∧
  ∃ a ∈ Ico (0 : ℝ) t, ∃ b ∈ Ico (0 : ℝ) v,
    A.part a t = B.part b v ∧ (A.part a t).openTrace ⊆ half

def sameTail (K : ℝ) (w : Word) (g : HField) (d e : Candidate) (s : Side) :=
  let A := d.front K w g s
  let B := e.front K w g s
  let b := w.outerSteps K
  ∀ t v, A.commonIncoming B t v →
    let z := A.run t
    A.part t 1 = B.part v 1 ∧
    (z = pole → t = 1 ∧ v = 1) ∧
    ∀ y : ℝ, z = realPt y → y ∉ b.changes →
      d.direction z = e.direction z ∧
      (b.moved d.root).reading (dual K) s.θ (d.direction z) (y-d.root) =
        (b.moved e.root).reading (dual K) s.θ (e.direction z) (y-e.root)

/-- 59.1. A countable comparison list, fixed before sampling.
Equality before the next genuine landing includes that landing by
continuity. The complete tails include all threshold intervals. -/
theorem n59_1 (K : ℝ) (w : Word) (L : Set Candidate)
    (hK : 4 < K) (hw : w.branching K)
    (hc : L.Countable) (hl : ∀ d ∈ L, d.valid K w) :
    ∀ᵐ g ∂w.field K, ∀ d ∈ L, d.available K w g →
      ∀ e ∈ L, e.available K w g → ∀ s, sameTail K w g d e s := by
  sorry

end IGBlueprint
