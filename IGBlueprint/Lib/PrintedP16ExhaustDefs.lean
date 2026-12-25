import IGBlueprint.Lib.PrintedP11
import IGBlueprint.Lib.PrintedP1ExhaustDefs
import IGBlueprint.Lib.PrintedP2dDefs

/-!
# Theorem 1.6 in a proper domain, up to the first hit of the boundary: statements

The counterflow line from `z` in `U` is the flow line of the counter seed for the field with the
opposite sign, read in the domain seen from `z`.  As for Theorem 1.1, the line up to the first
hit of the boundary is a family of stopped paths, one for each window of an exhaustion.  Nothing
is said about a limit of the path at the boundary or about the path after it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

open IGBlueprint.Lib.N22_1 (liftRay)

/-- The paths and the field read from `z`, with the sign of the field changed. -/
def counterSeen (U : Window) (z : ℂ) (J : Measure (Ray × Fld U)) :
    Measure (MaxPair (around U z)) :=
  (J.map (flipIn U)).map (seenFromIn U z)

/-- The printed property of the whole counterflow line from `z`, for the exhaustion `W` of the
domain seen from `z`.  The lift of the path is not observed. -/
def PrintedCounter (K α β : ℝ) (U : Window) (m : ℂ → ℝ) (z : ℂ) (W : ℕ → Window)
    (J : Measure (Ray × Fld U)) : Prop :=
  AEMeasurable (flipIn U) J ∧ AEMeasurable (seenFromIn U z) (J.map (flipIn U)) ∧
    PrintedMaximal (Seed.counter K α β) (fun w => -m (w + z)) W (counterSeen U z J)

/-- Existence, with the field of mean `m`, and uniqueness of the law of the field together with
all the stopped paths. -/
def CounterWholeStmt : Prop :=
  ∀ K α β : ℝ, 4 < K → α < chi K →
  ∀ (U : Window) (m : ℂ → ℝ) (z : ℂ), Greenian U → U ≠ ⊤ → IsConnected (points U) →
    Harmonic (points U) m → z ∈ points U →
  ∀ W : ℕ → Window, Exhausts (around U z) W →
    (∃ J : Measure (Ray × Fld U), PrintedCounter K α β U m z W J ∧ GFF J Prod.snd m) ∧
    ∀ J J' : Measure (Ray × Fld U),
      PrintedCounter K α β U m z W J → PrintedCounter K α β U m z W J' →
      let q := fun x : Ray × Fld U => ((fun i => (x.1 i).noLift ((x.1 i).exitTime (W i))), x.2)
      AEMeasurable q J ∧ AEMeasurable q J' ∧ J.map q = J'.map q

/-- The coupling of `counter_domain` is a member of the printed class, so the class which is
unique above is the one for which that theorem has its other clauses. -/
def CounterMemberStmt : Prop :=
  ∀ K α β : ℝ, 4 < K → α < chi K →
  ∀ (U : Window) (m : ℂ → ℝ) (z : ℂ), Greenian U → U ≠ ⊤ → IsConnected (points U) →
    Harmonic (points U) m → z ∈ points U →
  ∀ J : Measure (Ray × Fld U), CounterDomainAt (Seed.counter K α β) U m z J →
    PrintedCounter K α β U m z (exhauster (around U z)) J

/-- The conditional law at every stopping time before the boundary.  Given the time and a lift of
the stopped path, the field read from `z` is the negative of the grounded mean of the seed, plus a
field with zero boundary values off the path.  On the path that mean has the values of the plane
mean of the seed. -/
def CounterStopStmt : Prop :=
  ∀ K α β : ℝ, 4 < K → α < chi K →
  ∀ (U : Window) (m : ℂ → ℝ) (z : ℂ), Greenian U → U ≠ ⊤ → IsConnected (points U) →
    Harmonic (points U) m → z ∈ points U →
  ∀ W : ℕ → Window, Exhausts (around U z) W →
  ∀ J : Measure (Ray × Fld U), PrintedCounter K α β U m z W J →
  ∀ σ : Ray → ℝ, BeforeBoundary W (counterSeen U z J) σ →
  ∃ (F : Ray × Fld U → ℝ × PlaneRay) (M : Ray × Fld U → Fld (around U z)), AEMeasurable F J ∧
    (∀ᵐ x ∂J, (F x).1 = σ x.1 ∧
      (∀ i, σ x.1 < (x.1 i).exitTime (W i) →
        ∃ n : ℤ, (F x).2 = liftRay ((x.1 i).noLift (σ x.1)) n) ∧
      (F x).2.grounded (Seed.counter K α β) (fun w => -m (w + z)) (σ x.1) (M x) ∧
      CurveValues (F x).2 (Seed.counter K α β) (σ x.1) (M x)) ∧
    GreenGiven J (readSigma J F) (fun x => moveField (around U z) z 0 x.2) (fun x => -M x)
      (fun x => points (around U z) \ (F x).2.trace (σ x.1))

end IGBlueprint.PrintedIV
