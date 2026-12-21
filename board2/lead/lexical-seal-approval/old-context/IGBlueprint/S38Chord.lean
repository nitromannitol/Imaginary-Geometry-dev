import IGBlueprint.S17Cut
import IGBlueprint.S36Jordan

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Visit counts always refer to the directed clock, so two visits
through a pinch count separately. Half-plane coordinates separate
all prime ends of the original domain. -/

def Curve.maxVisits (c : Curve) (V : Region) (m : ℕ) :=
  (∀ x ∈ V, c.visits x ≤ m) ∧ ∃ x ∈ V, c.visits x = m

def Curve.repetitions (c : Curve) (A : Region) := A ∩ c.multiple

def Curve.chordCounts (c : Curve) (U : Region) (f : SphereMap) :=
  let S := c.repetitions (frontier U)
  S.Countable ∧ (∀ x ∈ S, c.visits x = 2) ∧
  (∀ e, bank f e ⊆ closure (S ∩ bank f e)) ∧
  c.maxVisits U 3 ∧ {x ∈ U | c.visits x = 3}.Countable

def nullShore (f : SphereMap) (A : Region) :=
  volume {x : ℝ | f (realPt x) ∈ A} = 0

/-- 38.1. First assert a pointwise a.s. statement, then a
simultaneous one for exceptional points. -/
theorem n38_1 (K : ℝ) (w : Word) (hK : 8 ≤ K) (hw : w.filling K) (hl : w.nonneg)
    (U : Region) (x y : Sph) (f : SphereMap) (hf : StripChart f U x y) :
    (∀ z ∈ frontier U, ∀ᵐ c ∂chordIn f K w, c.visits z = 1) ∧
    ∀ᵐ c ∂chordIn f K w, c.chordCounts U f ∧
      x ∉ c.multiple ∧ y ∉ c.multiple := by
  sorry

/-- 38.2. Apply in each fiber. The fixed disk version is the
special case of a constant observation. -/
theorem n38_2 (K : ℝ) (w : Word) (hK : 8 ≤ K) (hw : w.filling K) (hl : w.nonneg)
    {Y : Type} [MeasurableSpace Y] (P : Measure Y) (F : Y → SphereMap)
    (U A : Y → Region) (h : ∀ᵐ z ∂P, (∃ x y, StripChart (F z) (U z) x y) ∧
      A z ⊆ frontier (U z) ∧ nullShore (F z) (A z)) :
    ∀ᵐ z ∂P, ∀ᵐ c ∂chordIn (F z) K w, Disjoint (A z) c.multiple := by
  sorry

/-- 38.4. Both open shores in one sample. -/
theorem n38_4 (K : ℝ) (hK : narrow K) :
    ∀ᵐ c ∂critical K, ∀ e : Side, let B := c.repetitions e.physicalRay
      B.Nonempty ∧ B.Countable := by
  sorry

/-- 38.5. In a general domain take the visits in the uniformizing
half-plane, prior to projecting possibly identified boundary values. -/
theorem n38_5 (K : ℝ) (hK : narrow K) :
    ∀ᵐ c ∂critical K, ∀ z ∈ closure half, c.visits z ≤ 2 := by
  sorry

end IGBlueprint
