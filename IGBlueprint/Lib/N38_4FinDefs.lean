import IGBlueprint.S17CutData
import IGBlueprint.S23
import IGBlueprint.Lib.N17_2Chart

/-!
# Node 38.4: the steps

`Front c`: on each open shore, a visit of a point comes after a visit of every point nearer to the source.
`Back c`: a visit of a point is followed by a visit of every point farther from the source.
`Once c`: every nonzero rational point has at most one time of visit.

* `FrontStep`, `OnceStep`, `TwiceStep`: facts on the critical chord (15.2, 15.3, 15.1).
* `BackStep`: from `FrontStep` by reversal (17.3).
* `CountStep`: deterministic. The intervals between two visits of a repeated point are pairwise disjoint.
* `n38_4_of`: the assembly.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N38_4Fin

open IGBlueprint IGBlueprint.Lib

def Front (c : Curve) : Prop := ∀ s : Side, ∀ x ∈ s.ray, ∀ y ∈ s.ray, |x| < |y| →
  ∀ t : unitInterval, c.rep t = realPt y → ∃ u ≤ t, c.rep u = realPt x

def Back (c : Curve) : Prop := ∀ s : Side, ∀ x ∈ s.ray, ∀ y ∈ s.ray, |x| < |y| →
  ∀ t : unitInterval, c.rep t = realPt x → ∃ u ≥ t, c.rep u = realPt y

def Once (c : Curve) : Prop := ∀ q : ℚ, (q : ℝ) ≠ 0 → ∀ t u : unitInterval,
  c.rep t = realPt q → c.rep u = realPt q → t = u

/-- **The order of the visits.** -/
def FrontStep : Prop := ∀ K, narrow K → ∀ᵐ c ∂critical K, Front c

/-- **The order of the visits after reversal.** -/
def BackStep : Prop := FrontStep → ∀ K, narrow K → ∀ᵐ c ∂critical K, Back c

/-- **Rational points are visited once.** -/
def OnceStep : Prop := ∀ K, narrow K → ∀ᵐ c ∂critical K, Once c

/-- **There are repeated points on both shores.** -/
def TwiceStep : Prop := ∀ K, narrow K → ∀ᵐ c ∂critical K, ∀ e : Side, (e.physicalRay ∩ c.multiple).Nonempty

/-- **The repeated points are countable.** -/
def CountStep : Prop := ∀ c : Curve, Front c → Back c → Once c → ∀ e : Side, (e.physicalRay ∩ c.multiple).Countable

/-- **The assembly.** -/
theorem n38_4_of (h1 : FrontStep) (h2 : BackStep) (h3 : OnceStep) (h4 : TwiceStep) (h5 : CountStep)
    (K : ℝ) (hK : narrow K) :
    ∀ᵐ c ∂critical K, ∀ e : Side, let B := e.physicalRay ∩ c.multiple
      B.Nonempty ∧ B.Countable := by
  filter_upwards [h1 K hK, h2 h1 K hK, h3 K hK, h4 K hK] with c a1 a2 a3 a4 e
  exact ⟨a4 e, h5 c a1 a2 a3 e⟩

end IGBlueprint.Lib.N38_4Fin
