import IGBlueprint.Lib.PrintedP4OSPaths
import IGBlueprint.Boundary
import IGBlueprint.GateLines

/-!
# What is used of two boundary lines

Both statements are about contacts anywhere, also on the real line. Nothing is assumed on the two angles.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.PrintedIV

open IGBlueprint.Lib.N30_1Fin IGBlueprint.Lib.N28_4Fin

/-- Two boundary lines of one field have finitely many contact points at which no flattening of the second shows the
first on one side, and the times at which the first follows the second during an interval form an interval. -/
def LinePairFinite : Prop :=
  ∀ (k x y θ φ : ℝ) (b : Steps), flowing k → b.valid →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → HField),
      InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes →
      ∀ X Y : Ω → Curve, BoundaryLine k b x θ P h X → BoundaryLine k b y φ P h Y →
        ∀ᵐ ω ∂P,
          let u := (boundaryPassage k θ (X ω)).pos
          let v := (boundaryPassage k φ (Y ω)).pos
          (∀ J : Set ℝ, J ⊆ Ioo 0 1 → J.OrdConnected →
              {s | s ∈ Ioo (0 : ℝ) 1 ∧ ∃ t ∈ J, Germ u v s t}.OrdConnected) ∧
            {p : ℂ | ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1, u s = p ∧ v t = p ∧
              ¬∃ F : ℂ ≃ₜ ℂ, Flat F v t ∧ NoSwitch (fun r => (F (u r)).im) s}.Finite

end IGBlueprint.PrintedIV
