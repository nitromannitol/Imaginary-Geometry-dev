import IGBlueprint.Lib.PrintedP1ExhaustDefs
import IGBlueprint.RayFamilies
import IGBlueprint.SurveyKernels

/-!
# Theorem 1.1 up to the boundary: other starting points, the end of the path, its limit

`PrintedFromStmt`: the path from any point of the domain.
`PrintedEscapeStmt`: at the end time the path leaves every compact set of the domain.
`PrintedUpToStmt`: the field given the path up to any stopping time, the end time included.
`PrintedWholeValuesStmt`: the values of the mean given the whole path, along the path and on the
boundary of the domain.

At the end time the limit points of the path lie on the boundary of the domain or at infinity.
A single limit point is not claimed: `m` is any harmonic function on a general domain.

The lift of the path is observed in the conditioning. The average over the turns, and the
independence of the coupling from the exhaustion, are not stated.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

open IGBlueprint.Lib.N22_1 (liftRay)

variable {U : Window}

/-- The pair seen from `z`: the paths are relative to `z`, the field is translated. -/
def fromPoint (U : Window) (z : ℂ) (x : Ray × Fld U) : MaxPair (around U z) :=
  (x.1, moveField (around U z) z 0 x.2)

/-- The printed property of the whole path started at `z`. -/
def PrintedFrom (p : Seed) (U : Window) (m : ℂ → ℝ) (z : ℂ) (W : ℕ → Window)
    (J : Measure (Ray × Fld U)) : Prop :=
  AEMeasurable (fromPoint U z) J ∧ PrintedMaximal p (fun w => m (w+z)) W (J.map (fromPoint U z))

/-- Existence and uniqueness from any point of a proper domain. -/
def PrintedFromStmt : Prop :=
  ∀ (p : Seed), p.good → ∀ (U : Window) (m : ℂ → ℝ), Greenian U → IsConnected (points U) →
    U ≠ ⊤ → Harmonic (points U) m → ∀ z ∈ points U,
    ∀ W : ℕ → Window, Exhausts (around U z) W →
    (∃ J : Measure (Ray × Fld U), PrintedFrom p U m z W J) ∧
    ∀ J J' : Measure (Ray × Fld U), PrintedFrom p U m z W J → PrintedFrom p U m z W J' →
      let q := fun x : Ray × Fld U => ((fun i => (x.1 i).noLift ((x.1 i).exitTime (W i))), x.2)
      AEMeasurable q J ∧ AEMeasurable q J' ∧ J.map q = J'.map q

/-- After it has left the window `W i` for large `i` the path does not come back to `L`. -/
def PrintedEscapeStmt : Prop :=
  ∀ (p : Seed), p.good → flowing p.q → ∀ (U : Window) (m : ℂ → ℝ), properData U m →
    ∀ W : ℕ → Window, Exhausts U W →
    ∀ J : Measure (MaxPair U), PrintedMaximal p m W J →
    ∀ᵐ x ∂J, ∀ L ⊆ points U, IsCompact L → ∃ i, ∀ j, ∀ s : ℝ,
      (x.1 i).exitTime (W i) < s → s ≤ (x.1 j).exitTime (W j) → (x.1 j).η s ∉ L

/-- A stopping time of the whole path, possibly the end time itself (any value not below it). -/
def UpToBoundary (W : ℕ → Window) (J : Measure (MaxPair U)) (σ : Ray → WithTop ℝ) : Prop :=
  ∀ i, ∃ τ : PlaneRay → ℝ, RecordStop (J.map fun x => x.1 i) PlaneRay.past τ ∧
    ∀ᵐ x ∂J, (τ (x.1 i) : WithTop ℝ) = min (σ x.1) ((x.1 i).exitTime (W i) : WithTop ℝ)

/-- `F x i` is the stop and a lift of the path stopped there, inside `W i`; `Mi i` is the grounded
mean of that lift; `M` is their limit and the mean of the field given all of `F`. -/
def LawUpTo (p : Seed) (m : ℂ → ℝ) (W : ℕ → Window) (J : Measure (MaxPair U))
    (σ : Ray → WithTop ℝ) (F : MaxPair U → ℕ → ℝ × PlaneRay) (Mi : ℕ → MaxPair U → Fld U)
    (M : MaxPair U → Fld U) : Prop :=
  AEMeasurable F J ∧
  (∀ᵐ x ∂J, ∀ i,
    ((F x i).1 : WithTop ℝ) = min (σ x.1) ((x.1 i).exitTime (W i) : WithTop ℝ) ∧
    (∃ n : ℤ, (F x i).2 = liftRay ((x.1 i).noLift (F x i).1) n) ∧
    (F x (i+1)).2.absolute (F x i).1 = (F x i).2 ∧
    (F x i).2.grounded p m (F x i).1 (Mi i x)) ∧
  (∀ φ : Test U, ∀ᵐ x ∂J, Tendsto (fun i => Mi i x φ) atTop (𝓝 (M x φ))) ∧
  GreenGiven J (readSigma J F) Prod.snd M
    (fun x => points U \ ⋃ i, (F x i).2.trace (F x i).1)

/-- The field given the path up to any stopping time, the end time included. -/
def PrintedUpToStmt : Prop :=
  ∀ (p : Seed), p.good → flowing p.q → ∀ (U : Window) (m : ℂ → ℝ), properData U m →
    ∀ W : ℕ → Window, Exhausts U W →
    ∀ J : Measure (MaxPair U), PrintedMaximal p m W J →
    ∀ σ : Ray → WithTop ℝ, UpToBoundary W J σ →
    ∃ (F : MaxPair U → ℕ → ℝ × PlaneRay) (Mi : ℕ → MaxPair U → Fld U) (M : MaxPair U → Fld U),
      LawUpTo p m W J σ F Mi M

/-- Given the whole path, the mean is harmonic off it and has, away from the part of the path after
the exit of `W i` and from the limit points of that part, the values of the grounded mean `Mi i`. -/
def PrintedWholeValuesStmt : Prop :=
  ∀ (p : Seed), p.good → flowing p.q → ∀ (U : Window) (m : ℂ → ℝ), properData U m →
    ∀ W : ℕ → Window, Exhausts U W →
    ∀ J : Measure (MaxPair U), PrintedMaximal p m W J →
    ∀ (F : MaxPair U → ℕ → ℝ × PlaneRay) (Mi : ℕ → MaxPair U → Fld U) (M : MaxPair U → Fld U),
    LawUpTo p m W J (fun _ => ⊤) F Mi M →
    ∀ᵐ x ∂J,
      let A := points U \ ⋃ i, (F x i).2.trace (F x i).1
      HarmonicDist (M x) A ∧
      ∀ i, ∀ χ : ℂ → ℝ, smooth χ → HasCompactSupport χ →
        Disjoint (tsupport χ)
          (closure (⋃ j, (x.1 j).η '' Icc ((x.1 i).exitTime (W i)) ((x.1 j).exitTime (W j)))) →
        dirichletMember (win A) (fun z => χ z * (hvalue (M x) z - hvalue (Mi i x) z))

end IGBlueprint.PrintedIV
