import IGBlueprint.Lib.N79_1ChartClause
import IGBlueprint.Lib.N40_2CorGen
import IGBlueprint.Lib.N35_2FinCls
import IGBlueprint.Lib.N24_2FinClass
import IGBlueprint.Lib.Koebe
import IGBlueprint.Lib.N21_1Final
import IGBlueprint.Lib.N23_1CoverTip
import IGBlueprint.Lib.RepDisk
import IGBlueprint.Lib.N35_3TurnKernel
import IGBlueprint.Lib.N35_2Legal
import IGBlueprint.Lib.N20_0RecordWord
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N21_2AssemblyRestart
import IGBlueprint.Lib.N24_5Closed
import IGBlueprint.S77OrderedData

/-! 79.1, piece (b): the definitions of the root of `StubEvent` (`StubEventRoot-c1.lean` f76a877d956e) which the
statement of `stub_along` uses, copied word for word. The root itself bundles newer texts of the files S77 to S81,
which cannot be imported together with the modules of the library that this proof needs. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.QLines

open IGBlueprint.Lib.N20_0 (PlaneRecord)
open IGBlueprint.Lib.N79_1ChartClause IGBlueprint.Lib.N79_1FollowedTransfer IGBlueprint.Lib.N79_1RadialRay

def refC (p : PairParameters) : ℝ := π * chi p.q / 2 - p.ρ * lam p.q / 2

/-- the disk field with the argument of the insertion, in the branch at the angle `β` -/
def diskAngular (s β : ℝ) (O : Window) (φ : DiskField) : Fld O :=
  pullAdd O id (fun ζ => s * (β + Complex.arg (ζ * Complex.exp (-(β : ℂ) * Complex.I)))) φ

/-- the seed of the whole-plane ray with the force of the pair and no conic -/
def planeSeed (p : PairParameters) : Seed := ⟨p.q, p.ρ, 0⟩

/-- **Part A (the lift).** The reduced field of the punctured disk, with the word, determines the field itself: the
integer of the reduction is read from the boundary values of the harmonic mean. -/
def LiftRead (p : PairParameters) (L : CircleWord → Measure DiskPair)
    (ℓ : CircleWord × ModField punctured (planeSeed p).r → DiskField) : Prop :=
  Measurable ℓ ∧ ∀ a : CircleWord, a.legal → ∀ᵐ y ∂L a,
    restrictField punctured (ℓ (a, reduceField (planeSeed p).r (restrictField punctured y.2))) =
      restrictField punctured y.2

/-- the force of a good pair is above `-2` -/
theorem neg_two_lt_rho {p : PairParameters} (hp : p.good) : -2 < p.ρ := by
  have hq : 0 < p.q := hp.1.1
  have hr : 0 < p.r := hp.2.1.trans hp.2.2
  have h : p.ρ = p.r / lam p.q - 2 := by
    unfold PairParameters.ρ PairParameters.left PairParameters.right
    ring
  have hl : 0 < lam p.q := by
    unfold lam InteractingSLE.sleLambda
    positivity
  have := div_pos hr hl
  rw [h]; linarith

/-- the past trace of a record -/
def recTrace (z : PlaneRecord) : Set ℂ := insert 0 ((fun s => (z.2.1 s).2.2) '' Iic z.1)

/-- the chart of the outside of the past, read from the record, zero off the punctured disk -/
def recChart (z : PlaneRecord) : ℂ → ℂ := (D \ {0}).indicator (localCoord (exteriorInverse (recTrace z) z.1))

/-- a rational disc of the punctured disk, a scale, and branches of the two logarithms on the disc -/
structure Piece where
  R : ℕ
  c0 : ℂ
  r0 : ℚ
  ℓ1 : ℂ → ℂ
  ℓ2 : ℂ → ℂ

/-- the chart of the piece -/
def Piece.G (P : Piece) (f : ℂ → ℂ) (u : ℂ) : ℂ := f u / (P.R : ℂ)

/-- the disc of the piece -/
def Piece.B (P : Piece) : Set ℂ := Metric.ball P.c0 P.r0

/-- the data of the piece are those of the chart of the record -/
def Piece.Ok (P : Piece) (f : ℂ → ℂ) : Prop :=
  0 < P.R ∧ ratPoint P.c0 ∧ Metric.closedBall P.c0 P.r0 ⊆ D \ {0} ∧ (∀ u ∈ Metric.closedBall P.c0 (P.r0 : ℝ), ‖f u‖ < P.R) ∧
    DifferentiableOn ℂ P.ℓ1 P.B ∧ DifferentiableOn ℂ P.ℓ2 P.B ∧ (∀ u ∈ P.B, Complex.exp (P.ℓ1 u) = u / P.G f u) ∧
    ∀ u ∈ P.B, deriv (P.G f) u = Complex.exp (-(P.ℓ2 u))

/-- the base points in the disk: the preimages of the fixed points `w n` of the plane -/
def diskPts (f : ℂ → ℂ) (w : ℕ → ℂ) (n : ℕ) : ℂ :=
  if w n ∈ f '' (D \ {0}) then Function.invFunOn f (D \ {0}) (w n) else 0

/-- the base points of the plane field in the coordinates of the piece -/
def Piece.pts (P : Piece) (f : ℂ → ℂ) (w : ℕ → ℂ) (n : ℕ) : ℂ :=
  if diskPts f w n ∈ P.B then P.G f (diskPts f w n) else 0

/-- `φ'` is the plane field in the coordinates of the piece: its pull back by the chart is the disk field `φ` -/
def Piece.Rel (P : Piece) (f : ℂ → ℂ) (k s : ℝ) (φ φ' : DiskField) : Prop :=
  ∀ (c : ℂ) (η : ℝ), Metric.ball c η ⊆ P.B → restrictField (win (Metric.ball c η)) φ =
    pullAdd (win (Metric.ball c η)) (P.G f) (fun u => chi k * (P.ℓ2 u).im - s * (P.ℓ1 u).im) φ'

/-- the radial line in the coordinates of the piece -/
def Piece.path (P : Piece) (f : ℂ → ℂ) (r : Radial) (t : ℝ≥0) : ℂ := P.G f (radialTip r.W t)

/-- the argument of the radial line in the coordinates of the piece -/
def Piece.angle (P : Piece) (r : Radial) (t : ℝ≥0) : ℝ :=
  (IGBlueprint.Lib.N23_1.radialCoverTip r.W t).re - (P.ℓ1 (radialTip r.W t)).im

/-- the disk field read from the record and the reduced field -/
def stubField (p : PairParameters) (ℓ : CircleWord × ModField punctured (planeSeed p).r → DiskField)
    (z : PlaneRecord) (ψ : ModField punctured (planeSeed p).r) : DiskField := ℓ (z.2.2, ψ)

/-- **(b)** the radial line of the plane follows the rays of the plane field, on every piece -/
def StubAlong (p : PairParameters) (ℓ : CircleWord × ModField punctured (planeSeed p).r → DiskField)
    (w : ℕ → ℂ) : Prop :=
  ∀ᵐ x ∂entrance (planeSeed p), ∀ P : Piece, P.Ok (recChart (x.1.record p.ρ 1)) → ∀ φ' : DiskField,
    P.Rel (recChart (x.1.record p.ρ 1)) p.q ((x.1.record p.ρ 1).2.2.strength p.q)
      (stubField p ℓ (x.1.record p.ρ 1) (x.1.rechart (planeSeed p) 1 x.2)) φ' →
    ∀ t : ℝ≥0, 0 < t → radialTip (x.1.inward 1).W t ∈ P.B →
      ClauseAlong p.q ((x.1.record p.ρ 1).2.2.strength p.q) (P.G (recChart (x.1.record p.ρ 1)) '' P.B)
        (P.pts (recChart (x.1.record p.ρ 1)) w) (P.path (recChart (x.1.record p.ρ 1)) (x.1.inward 1)) (P.angle (x.1.inward 1)) φ' t

end IGBlueprint.QLines
