import IGBlueprint.Lib.PrintedP4OSPaths
import IGBlueprint.Lib.PrintedP4NarrowGap
import IGBlueprint.Boundary
import IGBlueprint.GateLines

/-!
# What is used of two boundary lines

The statement is about contacts anywhere, also on the real line, and only for two lines with a narrow angle gap
(`NarrowGap`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.PrintedIV

open IGBlueprint.Lib.N30_1Fin 

/-- Two boundary lines of one field share finitely many stretches, in either direction, and have finitely many contact
points at which no flattening of the second shows the first on one side.  Only for a narrow angle gap (`NarrowGap`):
above π two such lines may cross infinitely often. -/
def LinePairFinite : Prop :=
  ∀ (k x y θ φ : ℝ) (b : Steps), flowing k → b.valid → NarrowGap x y θ φ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → HField),
      InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes →
      ∀ X Y : Ω → Curve, BoundaryLine k b x θ P h X → BoundaryLine k b y φ P h Y →
        ∀ᵐ ω ∂P,
          let u := (boundaryPassage k θ (X ω)).pos
          let v := (boundaryPassage k φ (Y ω)).pos
          (frontier (interior {s | s ∈ Ioo (0 : ℝ) 1 ∧ u s ∈ v '' Ioo (0 : ℝ) 1})).Finite ∧
            {p : ℂ | ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1, u s = p ∧ v t = p ∧
              ¬∃ F : ℂ ≃ₜ ℂ, Flat F v t ∧ NoSwitch (fun r => (F (u r)).im) s}.Finite

end IGBlueprint.PrintedIV
