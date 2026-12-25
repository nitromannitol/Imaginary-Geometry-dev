import IGBlueprint.Lib.PrintedP16LimitBase
import IGBlueprint.Lib.PrintedP16ExhaustDefs
import IGBlueprint.Lib.PrintedIV1_1UniqueDefs
import IGBlueprint.Lib.N29_7TerminalGreen

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology QuantumZipper QuantumZipper.K3
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV.Limit

open IGBlueprint.Lib.N22_1 (liftRay)

/-- 4. The same for fields in a Greenian window. -/
def FieldLimitStmt : Prop :=
  ∀ (D : Window), Greenian D → ∀ m : ℂ → ℝ, Harmonic (points D) m →
  ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Fld D), HasLawOn P h (gffLaw D m) →
  ∀ G : ℕ → MeasurableSpace Ω, Monotone G → (∀ n, G n ≤ mΩ) →
  ∀ (M : ℕ → Ω → Fld D) (K : ℕ → Ω → Set ℂ), (∀ᵐ x ∂P, Continua (fun n => K n x)) →
    (∀ n, GreenGiven P (G n) h (M n) (fun x => points D \ K n x)) →
  ∃ N : Ω → Fld D,
    GreenGiven P (⨆ n, G n) h N (fun x => points D \ closure (⋃ n, K n x)) ∧
    ∀ φ : Test D, ∀ᵐ x ∂P, Tendsto (fun n => M n x φ) atTop (𝓝 (N x φ))

/-! ## The counterflow line at the hit time -/

/-- `L j` is the line up to the exit of the window `j` with one choice of lift, the lifts continue
one another, and at each exit the field has the conditional law of `counter_stop`. -/
def Lifted (κ α β : ℝ) (U : Window) (m : ℂ → ℝ) (z : ℂ) (W : ℕ → Window)
    (J : Measure (Ray × Fld U)) (L : ℕ → Ray × Fld U → PlaneRay) : Prop :=
  let s : ℕ → Ray × Fld U → ℝ := fun j x => (x.1 j).exitTime (W j)
  ∀ j,
    (∀ᵐ x ∂J, (∃ n : ℤ, L j x = liftRay ((x.1 j).noLift (s j x)) n) ∧
      L j x = (L (j+1) x).absolute (s j x)) ∧
    AEMeasurable (fun x => (s j x, L j x)) J ∧
    ∃ M : Ray × Fld U → Fld (around U z),
      (∀ᵐ x ∂J, (L j x).grounded (Seed.counter κ α β) (fun w => -m (w + z)) (s j x) (M x) ∧
        CurveValues (L j x) (Seed.counter κ α β) (s j x) (M x)) ∧
      GreenGiven J (readSigma J (fun x => (s j x, L j x)))
        (fun x => moveField (around U z) z 0 x.2) (fun x => -M x)
        (fun x => points (around U z) \ (L j x).trace (s j x))

/-- 5. Such lifts exist. -/
def CounterLiftStmt : Prop :=
  ∀ κ α β : ℝ, 4 < κ → α < chi κ →
  ∀ (U : Window) (m : ℂ → ℝ) (z : ℂ), Greenian U → U ≠ ⊤ → IsConnected (points U) →
    Harmonic (points U) m → z ∈ points U →
  ∀ W : ℕ → Window, Exhausts (around U z) W →
  ∀ J : Measure (Ray × Fld U), PrintedCounter κ α β U m z W J →
  ∃ L : ℕ → Ray × Fld U → PlaneRay, Lifted κ α β U m z W J L

/-- 6. The conditional law given the whole line before the hit time. -/
def HitTimeStmt : Prop :=
  ∀ κ α β : ℝ, 4 < κ → α < chi κ →
  ∀ (U : Window) (m : ℂ → ℝ) (z : ℂ), Greenian U → U ≠ ⊤ → IsConnected (points U) →
    Harmonic (points U) m → z ∈ points U →
  ∀ W : ℕ → Window, Exhausts (around U z) W →
  ∀ J : Measure (Ray × Fld U), PrintedCounter κ α β U m z W J →
  ∀ L : ℕ → Ray × Fld U → PlaneRay, Lifted κ α β U m z W J L →
    let s : ℕ → Ray × Fld U → ℝ := fun j x => (x.1 j).exitTime (W j)
    let A : Ray × Fld U → Set ℂ := fun x =>
      points (around U z) \ closure (⋃ j, (L j x).trace (s j x))
    ∃ N : Ray × Fld U → Fld (around U z),
      GreenGiven J (⨆ j, readSigma J (fun x => (s j x, L j x)))
        (fun x => moveField (around U z) z 0 x.2) (fun x => -N x) A ∧
      ∀ᵐ x ∂J, ∃ g : ℂ → ℝ, Harmonic (A x) g ∧ Represents (N x) (A x) g ∧
        ∀ (j : ℕ), ∀ w ∈ A x,
          Bornology.IsBounded (connectedComponentIn ((L j x).trace (s j x))ᶜ w) →
          connectedComponentIn ((L j x).trace (s j x))ᶜ w ⊆ points (around U z) →
          g w = (L j x).mean (Seed.counter κ α β) (s j x) w

end IGBlueprint.PrintedIV.Limit
