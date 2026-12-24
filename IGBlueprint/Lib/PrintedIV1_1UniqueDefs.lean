import IGBlueprint.S22
import IGBlueprint.Lib.N22_1RayLift

/-!
# Theorem 1.1 in a proper domain: uniqueness given the path, statements

Imaginary Geometry IV, Theorem 1.1, in a proper domain: the flow line is determined in law by the
property that the conditional law of the field given the path up to a stopping time is that of the
field with the flow line boundary values. That law is read given the path with its lift forgotten, so it
is a mixture of Gaussian laws over the number of full turns.

`PrintedUniqueStmt` and `PrintedMemberStmt` are the two statements. The proof of uniqueness has two
parts, `LiftLawStmt` and `LiftSameStmt`: the number of full turns is a function of the path and the
field, and it does not depend on the time.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

open IGBlueprint.Lib.N22_1 (liftRay)

variable {U : Window}

/-- The conditional law of `h` given `G` is the mixture, with weights `w n`, of the Gaussian laws with
means `M n` and the Green covariance of `A`. -/
def MixtureGreen {Ω : Type} [mΩ : MeasurableSpace Ω] (J : Measure Ω) (G : MeasurableSpace Ω)
    (h : Ω → Fld U) (M : ℤ → Ω → Fld U) (w : ℤ → Ω → ℝ) (A : Ω → Set ℂ) : Prop :=
  letI := mΩ
  (∀ n, AEMeasurable (M n) J ∧ ∀ B : Set (Fld U), MeasurableSet B → Known J G (M n ⁻¹' B)) ∧
  (∀ n, @Measurable _ _ G _ (w n)) ∧
  (∀ᵐ x ∂J, (∀ n, 0 ≤ w n x) ∧ HasSum (fun n => w n x) 1) ∧
  ∀ φ : Test U, condExp G J (fun x => cis (h x φ)) =ᵐ[J]
    fun x => ∑' n, (w n x : ℂ) * charGaussian (M n x φ) (greenCov (A x) φ φ)

/-- The printed property of the coupling up to the exit of `V`: the lift of the path is not observed. -/
def PrintedExitPrescription (p : Seed) (m : ℂ → ℝ) (V : Window) (J : Measure (ExitPair U)) : Prop :=
  GFF J Prod.snd m ∧
  (∀ᵐ x ∂J, let t := x.1.exitTime V
    x.1.stoppedAt V ∧ x.1.admissibleTo t ∧ (p.ρ = 0 → x.1.passiveTo t)) ∧
  ∀ τ : PlaneRay → ℝ, RecordStop (J.map Prod.fst) PlaneRay.past τ →
    (∀ᵐ x ∂J, τ x.1 ≤ x.1.exitTime V) →
    let F := fun x : ExitPair U => (τ x.1, x.1.noLift (τ x.1))
    ∃ (M : ℤ → ExitPair U → Fld U) (w : ℤ → ExitPair U → ℝ),
      (∀ n, ∀ᵐ x ∂J, w n x ≠ 0 →
        (liftRay (x.1.noLift (τ x.1)) n).grounded p m (τ x.1) (M n x)) ∧
      MixtureGreen J (readSigma J F) Prod.snd M w (fun x => points U \ x.1.trace (τ x.1))

/-- The member named by `exitJoint` has the printed property. -/
def PrintedMemberStmt : Prop :=
  ∀ (p : Seed), p.good → ∀ (U : Window) (m : ℂ → ℝ), properData U m → ∀ V : Window, exitWindow V U →
    PrintedExitPrescription p m V (exitJoint p m V U)

/-- Two couplings with the printed property give the same law to the path and the field. -/
def PrintedUniqueStmt : Prop :=
  ∀ (p : Seed), p.good → ∀ (U : Window) (m : ℂ → ℝ), properData U m → ∀ V : Window, exitWindow V U →
    ∀ J J' : Measure (ExitPair U), PrintedExitPrescription p m V J → PrintedExitPrescription p m V J' →
    let q := fun x : ExitPair U => (x.1.noLift (x.1.exitTime V), x.2)
    AEMeasurable q J ∧ AEMeasurable q J' ∧ J.map q = J'.map q

/-! ## The two parts of the proof of uniqueness -/

/-- At the stop `τ`, `N x` full turns added to the normalised lift give a path whose flow line boundary
values describe the law of the field, given that path. -/
def LiftAt (p : Seed) (m : ℂ → ℝ) (J : Measure (ExitPair U)) (τ : PlaneRay → ℝ)
    (N : ExitPair U → ℤ) : Prop :=
  let e := fun x : ExitPair U => liftRay (x.1.noLift (τ x.1)) (N x)
  let F := fun x : ExitPair U => (τ x.1, e x)
  AEMeasurable F J ∧
  ∃ M : ExitPair U → Fld U,
    (∀ᵐ x ∂J, (e x).grounded p m (τ x.1) (M x)) ∧
    GreenGiven J (readSigma J F) Prod.snd M (fun x => points U \ x.1.trace (τ x.1))

/-- First part: at every stop such a number of turns exists. -/
def LiftLawStmt : Prop :=
  ∀ (p : Seed), p.good → ∀ (U : Window) (m : ℂ → ℝ), properData U m → ∀ V : Window, exitWindow V U →
    ∀ J : Measure (ExitPair U), PrintedExitPrescription p m V J →
    ∀ τ : PlaneRay → ℝ, RecordStop (J.map Prod.fst) PlaneRay.past τ →
      (∀ᵐ x ∂J, τ x.1 ≤ x.1.exitTime V) → ∃ N : ExitPair U → ℤ, LiftAt p m J τ N

/-- Second part: the lifted path at a stop is the lifted path at the exit, stopped. -/
def LiftSameStmt : Prop :=
  ∀ (p : Seed), p.good → ∀ (U : Window) (m : ℂ → ℝ), properData U m → ∀ V : Window, exitWindow V U →
    ∀ J : Measure (ExitPair U), PrintedExitPrescription p m V J →
    ∀ τ : PlaneRay → ℝ, RecordStop (J.map Prod.fst) PlaneRay.past τ →
      (∀ᵐ x ∂J, τ x.1 ≤ x.1.exitTime V) →
    ∀ N NT : ExitPair U → ℤ, LiftAt p m J τ N → LiftAt p m J (fun e => e.exitTime V) NT →
      ∀ᵐ x ∂J, liftRay (x.1.noLift (τ x.1)) (N x) =
        (liftRay (x.1.noLift (x.1.exitTime V)) (NT x)).absolute (τ x.1)

end IGBlueprint.PrintedIV
