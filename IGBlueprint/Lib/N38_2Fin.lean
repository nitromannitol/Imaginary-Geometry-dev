import IGBlueprint.Lib.N38_2FinAsm
import IGBlueprint.Lib.N38_2FinLand
import IGBlueprint.Lib.N38_2FinPull
import IGBlueprint.Lib.N38_2FinPart
import IGBlueprint.Lib.N38_2FinCut
import IGBlueprint.Lib.N38_2FinFree

/-!
# Node 38.2: no doubles on a fixed harmonic-null boundary set
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N38_2Fin

open IGBlueprint IGBlueprint.Lib

/-- **Node 38.2.** -/
theorem n38_2 (K : ℝ) (w : Word) (hK : 8 ≤ K) (hw : w.filling K) (hl : w.nonneg)
    {Y : Type} [MeasurableSpace Y] (P : Measure Y) (F : Y → SphereMap)
    (U A : Y → Region) (h : ∀ᵐ z ∂P, (∃ x y, StripChart (F z) (U z) x y) ∧
      A z ⊆ frontier (U z) ∧ nullShore (F z) (A z)) :
    ∀ᵐ z ∂P, ∀ᵐ c ∂chordIn (F z) K w, Disjoint (A z) c.multiple :=
  n38_2_of landStep pullStep partStep cutOf freeStep K w hK hw hl P F U A h

end IGBlueprint.Lib.N38_2Fin
