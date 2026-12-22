import IGBlueprint.S38ChordData
import IGBlueprint.Lib.N38_1Fin
import IGBlueprint.Lib.N38_2Fin
import IGBlueprint.Lib.N38_4Fin
import IGBlueprint.Lib.N38_5Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 38.1. First assert a pointwise a.s. statement, then a
simultaneous one for exceptional points. -/
theorem n38_1 (K : ℝ) (w : Word) (hK : 8 ≤ K) (hw : w.filling K) (hl : w.nonneg)
    (U : Region) (x y : Sph) (f : SphereMap) (hf : StripChart f U x y) :
    (∀ z ∈ frontier U, ∀ᵐ c ∂chordIn f K w, c.visits z = 1) ∧
    ∀ᵐ c ∂chordIn f K w, c.chordCounts U f ∧
      x ∉ c.multiple ∧ y ∉ c.multiple := by
  exact Lib.N38_1Fin.n38_1 K w hK hw hl U x y f hf

/-- 38.2. Apply in each fiber. The fixed disk version is the
special case of a constant observation. -/
theorem n38_2 (K : ℝ) (w : Word) (hK : 8 ≤ K) (hw : w.filling K) (hl : w.nonneg)
    {Y : Type} [MeasurableSpace Y] (P : Measure Y) (F : Y → SphereMap)
    (U A : Y → Region) (h : ∀ᵐ z ∂P, (∃ x y, StripChart (F z) (U z) x y) ∧
      A z ⊆ frontier (U z) ∧ nullShore (F z) (A z)) :
    ∀ᵐ z ∂P, ∀ᵐ c ∂chordIn (F z) K w, Disjoint (A z) c.multiple := by
  exact Lib.N38_2Fin.n38_2 K w hK hw hl P F U A h

/-- 38.4. Both open shores in one sample. -/
theorem n38_4 (K : ℝ) (hK : narrow K) :
    ∀ᵐ c ∂critical K, ∀ e : Side, let B := c.repetitions e.physicalRay
      B.Nonempty ∧ B.Countable := by
  exact Lib.N38_4Fin.n38_4 K hK

/-- 38.5. In a general domain take the visits in the uniformizing
half-plane, prior to projecting possibly identified boundary values. -/
theorem n38_5 (K : ℝ) (hK : narrow K) :
    ∀ᵐ c ∂critical K, ∀ z ∈ closure half, c.visits z ≤ 2 := by
  exact Lib.N38_5Fin.n38_5 K hK

end IGBlueprint
