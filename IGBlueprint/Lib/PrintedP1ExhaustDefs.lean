import IGBlueprint.Lib.PrintedIV1_1UniqueDefs

/-!
# The whole path up to the boundary: statements

Existence and uniqueness of the coupling of the whole path, and the field given the path at a
stopping time before the boundary.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

open IGBlueprint.Lib.N22_1 (liftRay)

variable {U : Window}

/-- The printed property of the whole path: a family of stopped paths, one for each window of the
exhaustion, each the restriction of the next, each with the printed property. -/
def PrintedMaximal (p : Seed) (m : ℂ → ℝ) (W : ℕ → Window) (J : Measure (MaxPair U)) : Prop :=
  IsProbabilityMeasure J ∧ (∀ᵐ x ∂J, Ray.consistent W x.1) ∧
    ∀ i, PrintedExitPrescription p m (W i) (J.map fun x => (x.1 i, x.2))

/-- Rows 2 and 5: the whole path up to the boundary exists, and its law with the field is unique. -/
def PrintedMaximalStmt : Prop :=
  ∀ (p : Seed), p.good → ∀ (U : Window) (m : ℂ → ℝ), properData U m →
    ∀ W : ℕ → Window, Exhausts U W →
    (∃ J : Measure (MaxPair U), PrintedMaximal p m W J) ∧
    ∀ J J' : Measure (MaxPair U), PrintedMaximal p m W J → PrintedMaximal p m W J' →
      let q := fun x : MaxPair U => ((fun i => (x.1 i).noLift ((x.1 i).exitTime (W i))), x.2)
      AEMeasurable q J ∧ AEMeasurable q J' ∧ J.map q = J'.map q

/-- A stopping time of the whole path which comes before the boundary. -/
def BeforeBoundary (W : ℕ → Window) (J : Measure (MaxPair U)) (σ : Ray → ℝ) : Prop :=
  (∀ i, ∃ τ : PlaneRay → ℝ, RecordStop (J.map fun x => x.1 i) PlaneRay.past τ ∧
      ∀ᵐ x ∂J, τ (x.1 i) = min (σ x.1) ((x.1 i).exitTime (W i))) ∧
    ∀ᵐ x ∂J, ∃ i, σ x.1 < (x.1 i).exitTime (W i)

/-- Rows 3 and 4: at every such time the field is the grounded mean of a lift of the stopped path
plus a zero boundary field off the path. -/
def PrintedStopStmt : Prop :=
  ∀ (p : Seed), p.good → ∀ (U : Window) (m : ℂ → ℝ), properData U m →
    ∀ W : ℕ → Window, Exhausts U W →
    ∀ J : Measure (MaxPair U), PrintedMaximal p m W J →
    ∀ σ : Ray → ℝ, BeforeBoundary W J σ →
    ∃ (F : MaxPair U → ℝ × PlaneRay) (M : MaxPair U → Fld U), AEMeasurable F J ∧
      (∀ᵐ x ∂J, (F x).1 = σ x.1 ∧
        (∀ i, σ x.1 < (x.1 i).exitTime (W i) →
          ∃ n : ℤ, (F x).2 = liftRay ((x.1 i).noLift (σ x.1)) n) ∧
        (F x).2.grounded p m (σ x.1) (M x)) ∧
      GreenGiven J (readSigma J F) Prod.snd M (fun x => points U \ (F x).2.trace (σ x.1))

end IGBlueprint.PrintedIV
