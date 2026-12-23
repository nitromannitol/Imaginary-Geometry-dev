import IGBlueprint.S81Ends
import IGBlueprint.S78Annulus
import IGBlueprint.S79Gaussian
import IGBlueprint.S80Clock
import IGBlueprint.S80Entrance
import IGBlueprint.S77Ordered
import IGBlueprint.S77Support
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
import IGBlueprint.Lib.N14_1LocalField
import IGBlueprint.Lib.N27_5PlainSample
import IGBlueprint.Lib.N23_1FinFlow
import IGBlueprint.Lib.N28_4FinAlign
import IGBlueprint.Lib.N28_4FinRay
import IGBlueprint.Lib.N28_4FinWin
import IGBlueprint.Lib.N28_4FinFresh
import IGBlueprint.Lib.N28_2FinCast
import IGBlueprint.Lib.N28_2FinJoint
import IGBlueprint.Lib.N60_1FinRun
import IGBlueprint.Lib.N63_1FinCvd
import IGBlueprint.Lib.N79_1SubarcKit
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N28_4FinTwin
import IGBlueprint.Lib.N28_4FinCanon
import IGBlueprint.Lib.N28_2FinOne
import IGBlueprint.Lib.N28_2Closing
import IGBlueprint.Lib.N28_2Proof
import IGBlueprint.Lib.N29_1Sampling
import IGBlueprint.Lib.N28_4FinNode
import IGBlueprint.Lib.N28_3ReplicaFamily
import IGBlueprint.Lib.N27_5FinAsmB
import IGBlueprint.Lib.N27_5FinMark
import IGBlueprint.Lib.N27_5FinHRDet
import IGBlueprint.Lib.N27_5Closed
import IGBlueprint.Lib.N79_1Angle
import IGBlueprint.Lib.N79_1RayMember
import IGBlueprint.Lib.N28_4FinJoint
import IGBlueprint.Lib.N28_2FinAC

section
/-! 79.1, piece (b): the definitions of the root of `StubEvent` (`StubEventRoot.lean` f76a877d956e) which the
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
  Measurable ℓ ∧ ∀ a : CircleWord, a.legal → ∀ᵐ y ∂ L a,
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
end

section
/-!
# 79.1, piece (b): `stub_along` from three named parts

`PartLine`  : facts on the sample which have no field in them (the chart is injective, it carries the inward
              line to the plane line, the radial driver generates).
`PartField` : near a point of the line, the disk field of the piece with the angular term of the line is the
              regular field of the plane, pulled back by `ζ ↦ R ζ`, plus the angular term and the constant of
              the sheet on which the line is.
`PartFollow`: the plane statement. The line follows rays of angle `0` of every such field.

`stubAlong_of` proves `StubAlong` from the three.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
open LQGMetric InteractingSLE.GFF

namespace IGBlueprint.QLines

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1ChartClause IGBlueprint.Lib.N79_1FollowedTransfer
  IGBlueprint.Lib.N79_1RadialRay IGBlueprint.Lib.N23_1 IGBlueprint.Lib.N23_1Fin RadSew
open IGBlueprint.Lib.N20_0 (PlaneRecord)

noncomputable section

/-- the chart of the record of the sample at capacity time one -/
abbrev sChart (p : PairParameters) (x : PlaneRay × WPField (planeSeed p).r) : ℂ → ℂ :=
  recChart (x.1.record p.ρ 1)

/-- the plane line after capacity time one, divided by `R` -/
def sLine (x : ℝ → ℂ) (R : ℕ) (r : ℝ≥0) : ℂ := x (1 + (r : ℝ)) / (R : ℂ)

/-- **Part 1.** -/
def PartLine (p : PairParameters) : Prop :=
  ∀ᵐ x ∂entrance (planeSeed p), InjOn (sChart p x) (D \ {0}) ∧
    (∀ r : ℝ≥0, 0 < r → radialTip (x.1.inward 1).W r ∈ D \ {0} →
      sChart p x (radialTip (x.1.inward 1).W r) = x.1.η (1 + (r : ℝ))) ∧
    AllGen (x.1.inward 1).W

/-- **Part 2.** -/
def PartField (p : PairParameters) (ℓ : CircleWord × ModField punctured (planeSeed p).r → DiskField) : Prop :=
  ∀ᵐ x ∂entrance (planeSeed p), ∀ P : Piece, P.Ok (sChart p x) → ∀ φ' : DiskField,
    P.Rel (sChart p x) p.q ((x.1.record p.ρ 1).2.2.strength p.q)
      (stubField p ℓ (x.1.record p.ρ 1) (x.1.rechart (planeSeed p) 1 x.2)) φ' →
    ∀ t : ℝ≥0, 0 < t → radialTip (x.1.inward 1).W t ∈ P.B →
      ∃ (a0 : ℂ) (ρ0 : ℝ) (lg : ℂ → ℂ) (m j : ℤ) (ψ : DiskField), 0 < ρ0 ∧
        P.path (sChart p x) (x.1.inward 1) t ∈ Metric.ball a0 ρ0 ∧
        Metric.ball a0 ρ0 ⊆ P.G (sChart p x) '' P.B ∧ Metric.ball a0 ρ0 ⊆ D \ {0} ∧
        DifferentiableOn ℂ lg (Metric.ball ((P.R : ℂ) * a0) (P.R * ρ0)) ∧
        (∀ z ∈ Metric.ball ((P.R : ℂ) * a0) (P.R * ρ0), Complex.exp (lg z) = z) ∧
        (∀ i : ℤ, (x.1.addIndex i).aligned (planeSeed p) x.2.rep →
          (⟨0, lg⟩ : Sheet).marked ⊤ (x.1.addIndex i).sequence (1 + (t : ℝ)) m) ∧
        ∀ (c : ℂ) (ρ : ℝ), Metric.ball c ρ ⊆ Metric.ball a0 ρ0 →
          restrictField (win (Metric.ball c ρ)) ψ =
            pullAdd (win (Metric.ball c ρ)) (fun ζ => (P.R : ℂ) * ζ)
              (fun ζ => -(planeSeed p).A * (lg ((P.R : ℂ) * ζ)).im + m * (planeSeed p).r +
                j * (Seed.flow p.q 0 0).r) x.2.rep ∧
          diskAngular ((x.1.record p.ρ 1).2.2.strength p.q) (P.angle (x.1.inward 1) t)
            (win (Metric.ball c ρ)) φ' = restrictField (win (Metric.ball c ρ)) ψ

/-- the line `γ` follows, near the time `t`, rays of angle `0` of the field `ψ` from the points of `Z` -/
def Follows (k : ℝ) (Ω : Set ℂ) (Z : ℕ → ℂ) (γ : ℝ≥0 → ℂ) (ψ : DiskField) (t : ℝ≥0) : Prop :=
  ∀ N ∈ 𝓝 (γ t), ∀ e : ℝ, 0 < e →
    ∃ (n : ℕ) (c : ℂ) (δ η ε : ℚ) (a b : ℝ), ratPoint c ∧ δ < η ∧ η < ε ∧ Metric.ball c ε ⊆ N ∩ Ω ∧
      Z n ∈ Metric.ball c δ ∧ 0 < a ∧ a < t ∧ (t : ℝ) < b ∧ t - e < a ∧ b < t + e ∧
      (Curve.ofFun fun u => pt (γ (a + (b - a) * u).toNNReal)).subarc
        (ray k 0 0 (win (Metric.ball c δ)) (win (Metric.ball c η)) (win (Metric.ball c ε)) (Z n) ψ)

/-- **Part 3.** -/
def PartFollow (p : PairParameters) (w : ℕ → ℂ) : Prop :=
  ∀ᵐ x ∂entrance (planeSeed p), ∀ R : ℕ, 0 < R →
    ∀ (a0 : ℂ) (ρ0 : ℝ) (lg : ℂ → ℂ) (m j : ℤ) (ψ : DiskField), Metric.ball a0 ρ0 ⊆ D \ {0} →
      DifferentiableOn ℂ lg (Metric.ball ((R : ℂ) * a0) (R * ρ0)) →
      (∀ z ∈ Metric.ball ((R : ℂ) * a0) (R * ρ0), Complex.exp (lg z) = z) →
      ∀ t : ℝ≥0, 0 < t → sLine x.1.η R t ∈ Metric.ball a0 ρ0 →
        (∀ i : ℤ, (x.1.addIndex i).aligned (planeSeed p) x.2.rep →
          (⟨0, lg⟩ : Sheet).marked ⊤ (x.1.addIndex i).sequence (1 + (t : ℝ)) m) →
        (∀ (c : ℂ) (ρ : ℝ), Metric.ball c ρ ⊆ Metric.ball a0 ρ0 →
          restrictField (win (Metric.ball c ρ)) ψ =
            pullAdd (win (Metric.ball c ρ)) (fun ζ => (R : ℂ) * ζ)
              (fun ζ => -(planeSeed p).A * (lg ((R : ℂ) * ζ)).im + m * (planeSeed p).r +
                j * (Seed.flow p.q 0 0).r) x.2.rep) →
        Follows p.q (Metric.ball a0 ρ0) (fun n => w n / (R : ℂ)) (sLine x.1.η R) ψ t

/-- on the half plane of the branch the argument is within `π/2` of the branch angle, hence two near branches agree -/
theorem argAt_eq {β β' : ℝ} {u : ℂ} (h : 0 < (u * Complex.exp (-(β : ℂ) * Complex.I)).re)
    (h' : 0 < (u * Complex.exp (-(β' : ℂ) * Complex.I)).re) (hb : |β - β'| < 1) :
    argAt β u = argAt β' u := by
  have hu : u ≠ 0 := by rintro rfl; simp at h
  have key : ∀ γ : ℝ, 0 < (u * Complex.exp (-(γ : ℂ) * Complex.I)).re →
      |argAt γ u - γ| < π / 2 ∧ (argAt γ u : Real.Angle) = (Complex.arg u : Real.Angle) := by
    intro γ hγ
    have he : u * Complex.exp (-(γ : ℂ) * Complex.I) ≠ 0 := mul_ne_zero hu (Complex.exp_ne_zero _)
    refine ⟨?_, ?_⟩
    · unfold argAt
      rw [add_sub_cancel_left]
      exact Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hγ)
    · unfold argAt
      have h2 : (Complex.arg (Complex.exp (-(γ : ℂ) * Complex.I)) : Real.Angle) = ((-γ : ℝ) : Real.Angle) := by
        rw [show -(γ : ℂ) * Complex.I = ((-γ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.arg_exp_mul_I, Real.Angle.coe_toIocMod]
      rw [Real.Angle.coe_add, Complex.arg_mul_coe_angle hu (Complex.exp_ne_zero _), h2, Real.Angle.coe_neg]
      abel
  obtain ⟨h1, h2⟩ := key β h
  obtain ⟨h3, h4⟩ := key β' h'
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (h2.trans h4.symm)
  have hpi := Real.pi_gt_three
  have hlt : |argAt β u - argAt β' u| < 2 * π := by
    have a1 := abs_lt.1 h1
    have a3 := abs_lt.1 h3
    have a5 := abs_lt.1 hb
    rw [abs_lt]
    constructor <;> linarith [a1.1, a1.2, a3.1, a3.2, a5.1, a5.2]
  rw [hk, abs_mul, abs_of_pos Real.two_pi_pos] at hlt
  have hk0 : |(k : ℝ)| < 1 := by
    by_contra hc
    have h1k : (1 : ℝ) ≤ |(k : ℝ)| := not_lt.1 hc
    nlinarith [Real.two_pi_pos]
  have : k = 0 := by
    have : |k| < 1 := by exact_mod_cast hk0
    exact Int.abs_lt_one_iff.1 this
  subst this
  simp at hk
  linarith

/-- near a point `v` written as a positive multiple of `e^{iθ}` every angle near `θ` has `v`'s disc in its half
plane -/
theorem half_of_near {v ζ : ℂ} {r θ β : ℝ} (hr : 0 < r) (hv : v = r * Complex.exp (θ * Complex.I))
    (hζ : ‖ζ - v‖ < r / 2) (hβ : |β - θ| < 1 / 2) : 0 < (ζ * Complex.exp (-(β : ℂ) * Complex.I)).re := by
  have hu : ‖Complex.exp (-(β : ℂ) * Complex.I)‖ = 1 := by
    rw [show -(β : ℂ) * Complex.I = ((-β : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have h1 : (v * Complex.exp (-(β : ℂ) * Complex.I)).re = r * Real.cos (θ - β) := by
    rw [hv, mul_assoc, ← Complex.exp_add,
      show (θ : ℂ) * Complex.I + -(β : ℂ) * Complex.I = ((θ - β : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have h2 : ‖(ζ - v) * Complex.exp (-(β : ℂ) * Complex.I)‖ < r / 2 := by rwa [norm_mul, hu, mul_one]
  have h3 := (abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt h2)).1
  have h4 : 1 / 2 < Real.cos (θ - β) := by
    have := Real.one_sub_sq_div_two_le_cos (x := θ - β)
    have a := abs_lt.1 hβ
    nlinarith [a.1, a.2]
  have h5 : ζ * Complex.exp (-(β : ℂ) * Complex.I) =
      v * Complex.exp (-(β : ℂ) * Complex.I) + (ζ - v) * Complex.exp (-(β : ℂ) * Complex.I) := by ring
  rw [h5, Complex.add_re, h1]
  nlinarith

/-- a curve only reads its function on the unit interval -/
theorem ofFun_on {f g : ℝ → Sph} (h : ∀ u : ℝ, u ∈ Icc (0 : ℝ) 1 → f u = g u) : Curve.ofFun f = Curve.ofFun g := by
  unfold Curve.ofFun
  congr 2
  funext q
  exact propext (forall_congr' fun u => by rw [h u u.2])

/-- **`stub_along` from the three parts.** -/
theorem stubAlong_of (p : PairParameters) (ℓ : CircleWord × ModField punctured (planeSeed p).r → DiskField)
    (w : ℕ → ℂ) (h1 : PartLine p) (h2 : PartField p ℓ) (h3 : PartFollow p w) : StubAlong p ℓ w := by
  filter_upwards [h1, h2, h3] with x hL hF hP P hok φ' hrel t ht htB
  obtain ⟨hinj, hcar, hA⟩ := hL
  have hok' := hok
  obtain ⟨hR, -, hcl, hlt, hd1, -, hexp, -⟩ := hok
  have hR0 : (P.R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  set f := sChart p x with hf
  set W := (x.1.inward 1).W with hW
  set θ : ℝ≥0 → ℝ := P.angle (x.1.inward 1) with hθ
  set γ : ℝ≥0 → ℂ := P.path f (x.1.inward 1) with hγ
  change ∀ u ∈ P.B, Complex.exp (P.ℓ1 u) = u / P.G f u at hexp
  have hBD : P.B ⊆ D \ {0} := Metric.ball_subset_closedBall.trans hcl
  obtain ⟨a0, ρ0, lg, m, j, ψ, hρ0, hmem, hsub, hD, hlg, hex, hmk, hψ⟩ := hF P hok' φ' hrel t ht htB
  change γ t ∈ Metric.ball a0 ρ0 at hmem
  have htip : Continuous (radialTip W) := by
    have h := hA.tip 0
    have e : shiftW W 0 = W := by
      funext s; simp [shiftW]
    rwa [e] at h
  have hBo : IsOpen P.B := Metric.isOpen_ball
  -- the line and its angle near `t`
  have hnear : ∀ᶠ r in 𝓝 t, radialTip W r ∈ P.B ∧ 0 < r :=
    Filter.Eventually.and (htip.continuousAt.preimage_mem_nhds (hBo.mem_nhds htB)) (Ioi_mem_nhds ht)
  have hline : ∀ r : ℝ≥0, radialTip W r ∈ P.B → 0 < r → γ r = sLine x.1.η P.R r := by
    intro r hr hr0
    change f (radialTip W r) / (P.R : ℂ) = x.1.η (1 + (r : ℝ)) / (P.R : ℂ)
    exact congrArg (fun v : ℂ => v / (P.R : ℂ)) (hcar r hr0 (hBD hr))
  have hpol : ∀ r : ℝ≥0, radialTip W r ∈ P.B →
      ∃ ρ : ℝ, 0 < ρ ∧ γ r = ρ * Complex.exp (θ r * Complex.I) := by
    intro r hr
    have hg : diskGenerated W r := by
      have h := hA.gen 0 r
      have e : shiftW W 0 = W := by
        funext s; simp [shiftW]
      rwa [e] at h
    have hc := radialCoverTip_exp hA.cont hg
    have he := hexp _ hr
    have hu0 : radialTip W r ≠ 0 := fun h => (hBD hr).2 h
    have hG : P.G f (radialTip W r) = radialTip W r * Complex.exp (-(P.ℓ1 (radialTip W r))) := by
      have hG0 : P.G f (radialTip W r) ≠ 0 := by
        intro h0
        rw [h0, div_zero] at he
        exact Complex.exp_ne_zero _ he
      rw [Complex.exp_neg, he]
      field_simp
    refine ⟨Real.exp (-(radialCoverTip W r).im - (P.ℓ1 (radialTip W r)).re), Real.exp_pos _, ?_⟩
    change P.G f (radialTip W r) = _
    rw [hG]
    conv_lhs => arg 1; rw [← hc]
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    change _ = _ + (((radialCoverTip W r).re - (P.ℓ1 (radialTip W r)).im : ℝ) : ℂ) * Complex.I
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
  have hθc : ContinuousAt θ t := by
    have hc : ContinuousAt (fun r => (radialCoverTip W r).re) t :=
      Complex.continuous_re.continuousAt.comp (continuous_coverTip hA).continuousAt
    have hl : ContinuousAt (fun r => (P.ℓ1 (radialTip W r)).im) t :=
      Complex.continuous_im.continuousAt.comp
        (ContinuousAt.comp (g := P.ℓ1) ((hd1.differentiableAt (hBo.mem_nhds htB)).continuousAt)
          htip.continuousAt)
    exact hc.sub hl
  intro N hN e he
  obtain ⟨ρv, hρv, hv⟩ := hpol t htB
  have hN' : N ∩ Metric.ball (γ t) (ρv / 2) ∈ 𝓝 (γ t) :=
    inter_mem hN (Metric.ball_mem_nhds _ (half_pos hρv))
  -- a short time interval on which the tip stays in the disc and the angle stays near `θ t`
  have hθn : ∀ᶠ r in 𝓝 t, dist (θ r) (θ t) < min (e / 2) (1 / 4) :=
    Metric.tendsto_nhds.1 hθc.tendsto _ (lt_min (half_pos he) (by norm_num))
  obtain ⟨d, hd, hball⟩ := Metric.eventually_nhds_iff.1 (hnear.and hθn)
  have hsub' : Metric.ball a0 ρ0 ⊆ D \ {0} := hD
  have hfol := hP P.R hR a0 ρ0 lg m j ψ hD hlg hex t ht (by rw [← hline t htB ht]; exact hmem) hmk
    (fun c ρ h => (hψ c ρ h).1)
  have hN'' : N ∩ Metric.ball (γ t) (ρv / 2) ∈ 𝓝 (sLine x.1.η P.R t) := by
    rw [← hline t htB ht]; exact hN'
  obtain ⟨n, c, δ, η, ε, a, b, hc, hδη, hηε, hcsub, hZ, ha0, hat, htb, hae, hbe, hsa⟩ :=
    hfol _ hN'' (min e (d / 2)) (lt_min he (half_pos hd))
  have hme : min e (d / 2) ≤ e := min_le_left _ _
  have hmd : min e (d / 2) ≤ d / 2 := min_le_right _ _
  -- times in `[a, b]`
  have htime : ∀ s : ℝ, a ≤ s → s ≤ b → dist (s.toNNReal) t < d := by
    intro s has hsb
    have hs0 : 0 ≤ s := ha0.le.trans has
    rw [NNReal.dist_eq, Real.coe_toNNReal s hs0, abs_lt]
    constructor <;> linarith
  have haθ := (hball (htime a le_rfl (hat.trans htb).le)).2
  rw [Real.dist_eq] at haθ
  -- the rational branch angle
  obtain ⟨β, hβ1, hβ2⟩ := exists_rat_btwn (show θ t - min (e / 2) (1 / 4) < θ t + min (e / 2) (1 / 4) by
    have : 0 < min (e / 2) (1 / 4 : ℝ) := lt_min (half_pos he) (by norm_num)
    linarith)
  have hβt : |(β : ℝ) - θ t| < min (e / 2) (1 / 4) := by
    rw [abs_lt]; constructor <;> linarith
  have hmin1 : min (e / 2) (1 / 4 : ℝ) ≤ e / 2 := min_le_left _ _
  have hmin2 : min (e / 2) (1 / 4 : ℝ) ≤ 1 / 4 := min_le_right _ _
  have hβa : |(β : ℝ) - θ a.toNNReal| < e := by
    have := abs_sub_le (β : ℝ) (θ t) (θ a.toNNReal)
    rw [abs_sub_comm (θ t)] at this
    linarith
  have hhalf : ∀ ζ ∈ Metric.ball c ε, ∀ β' : ℝ, |β' - θ t| < 1 / 2 →
      0 < (ζ * Complex.exp (-(β' : ℂ) * Complex.I)).re := by
    intro ζ hζ β' hβ'
    have h := (hcsub hζ).1.2
    rw [Metric.mem_ball, dist_eq_norm] at h
    exact half_of_near hρv hv h hβ'
  have hηsub : Metric.ball c (η : ℝ) ⊆ Metric.ball c ε :=
    Metric.ball_subset_ball (by exact_mod_cast hηε.le)
  have hηΩ : Metric.ball c (η : ℝ) ⊆ Metric.ball a0 ρ0 := hηsub.trans fun ζ h => (hcsub h).2
  -- the ray of `φ'` with the branch `β` is the ray of `ψ` with angle zero
  have hray : ∀ s : ℝ, ray p.q s β (win (Metric.ball c δ)) (win (Metric.ball c η)) (win (Metric.ball c ε))
        (P.pts f w n) φ' = ray p.q s β (win (Metric.ball c δ)) (win (Metric.ball c η)) (win (Metric.ball c ε))
        (P.pts f w n) φ' := fun _ => rfl
  have hpts : P.pts f w n = w n / (P.R : ℂ) := by
    obtain ⟨u, hu, huw⟩ : w n / (P.R : ℂ) ∈ P.G f '' P.B :=
      hsub (hcsub (Metric.ball_subset_ball (by exact_mod_cast (hδη.trans hηε).le) hZ)).2
    have hfu : f u = w n := by
      have : f u / (P.R : ℂ) = w n / (P.R : ℂ) := huw
      exact (div_left_inj' hR0).1 this
    have himg : w n ∈ f '' (D \ {0}) := ⟨u, hBD hu, hfu⟩
    have hinv : diskPts f w n = u := by
      unfold diskPts
      rw [if_pos himg, ← hfu]
      exact hinj.leftInvOn_invFunOn (hBD hu)
    unfold Piece.pts
    rw [hinv, if_pos hu]
    exact huw
  have hcurve : (Curve.ofFun fun u => pt (γ (a + (b - a) * u).toNNReal)) =
      Curve.ofFun fun u => pt (sLine x.1.η P.R (a + (b - a) * u).toNNReal) := by
    refine ofFun_on fun u h01' => ?_
    have h01 : 0 ≤ u ∧ u ≤ 1 := h01'
    have hab : 0 ≤ b - a := by linarith
    have has : a ≤ a + (b - a) * u := le_add_of_nonneg_right (mul_nonneg hab h01.1)
    have hsb : a + (b - a) * u ≤ b := by
      have := mul_le_mul_of_nonneg_left h01.2 hab
      linarith
    have h := (hball (htime _ has hsb)).1
    exact congrArg pt (hline _ h.1 h.2)
  have hrayeq : ray p.q ((x.1.record p.ρ 1).2.2.strength p.q) β (win (Metric.ball c δ)) (win (Metric.ball c η))
        (win (Metric.ball c ε)) (P.pts f w n) φ' =
      ray p.q 0 0 (win (Metric.ball c δ)) (win (Metric.ball c η)) (win (Metric.ball c ε)) (w n / (P.R : ℂ)) ψ := by
    set s := (x.1.record p.ρ 1).2.2.strength p.q with hs
    have hsubD : points (win (Metric.ball c (η : ℝ))) ⊆ points dWin := by
      rw [N79_1.points_disc]
      intro ζ h
      have h' := (hD (hηΩ h)).1
      change ζ ∈ interior D
      have : IsOpen D := by
        have e : D = Metric.ball (0 : ℂ) 1 := by
          ext z; simp [D]
        rw [e]; exact Metric.isOpen_ball
      rwa [this.interior_eq]
    have hfield : pullAdd (win (Metric.ball c (η : ℝ))) id (fun ζ => s * argAt β ζ) φ' =
        pullAdd (win (Metric.ball c (η : ℝ))) id (fun ζ => 0 * argAt 0 ζ) ψ := by
      have hr : pullAdd (win (Metric.ball c (η : ℝ))) id (fun ζ => 0 * argAt 0 ζ) ψ =
          restrictField (win (Metric.ball c (η : ℝ))) ψ := by
        exact N27_5.pullAdd_id_gen (U := dWin) hsubD (fun ζ => 0 * argAt 0 ζ) (fun _ => zero_mul _) ψ
      have hl : diskAngular s (θ t) (win (Metric.ball c (η : ℝ))) φ' =
          pullAdd (win (Metric.ball c (η : ℝ))) id (fun ζ => s * argAt β ζ) φ' := by
        refine N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun ζ h => ?_) φ'
        rw [N79_1.points_disc] at h
        change s * argAt (θ t) ζ = s * argAt β ζ
        have hβh : |(β : ℝ) - θ t| < 1 / 2 := by linarith
        rw [argAt_eq (hhalf ζ (hηsub h) (θ t) (by simp)) (hhalf ζ (hηsub h) β hβh)
          (by rw [abs_sub_comm]; linarith)]
      rw [hr, ← hl]
      exact (hψ c η hηΩ).2
    rw [hpts]
    unfold ray
    rw [hfield]
  refine ⟨n, c, δ, η, ε, β, a, b, hc, hδη, hηε, fun ζ h => ⟨(hcsub h).1.1, hsub (hcsub h).2⟩, ?_, ha0, hat, htb,
    by linarith, by linarith, hβa, fun ζ h => hhalf ζ h β (by linarith), ?_⟩
  · rw [hpts]; exact hZ
  · rw [hcurve, hrayeq]; exact hsa


end

end IGBlueprint.QLines
end

section
/-!
# The rays of the disk field follow the plane line, from two parts

`partFollow_of`: the clause of following from `PartMerge` (at every marked visit the plane line runs for a while along
the exit curve of a short ordinary ray from a seed of the dense family, read in the field on a small disc) and
`PartDisk` (the disk ray of the rescaled field is that exit curve, rescaled).
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal Real Classical
open LQGMetric InteractingSLE.GFF

namespace IGBlueprint.QLines

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1ChartClause IGBlueprint.Lib.N79_1FollowedTransfer
  IGBlueprint.Lib.N79_1RadialRay IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin

noncomputable section

/-- The field of the plane line on a disc, on the sheet `lg` and at the height `m`. -/
def cfield (p : PairParameters) (lg : ℂ → ℂ) (m : ℤ) (h : PlaneField) (B : Window) : Fld B :=
  pullAdd B (fun ζ => ζ) (fun ζ => -(planeSeed p).A * (lg ζ).im + m * (planeSeed p).r) h

/-- The exit curve from the disc `ball c d` of the ordinary ray from `z`, read from the field on `ball c e`. -/
def rd {q : ℝ} (hq : flowing q) (hG : PlaneGraph (sd q)) (z c : ℂ) (d e : ℝ) (f : Fld (win (ball c e))) : Curve :=
  (lg hq hG (around (win (ball c d)) z) (around (win (ball c e)) z)
    (reduceField (sd q).r (moveField (around (win (ball c e)) z) z 0 f))).map (translate z)

/-- At every marked visit the plane line runs along a short ordinary ray from a seed of the family. -/
def PartMerge (p : PairParameters) (w : ℕ → ℂ) (hq : flowing p.q) (hG : PlaneGraph (sd p.q)) : Prop :=
  ∀ᵐ x ∂entrance (planeSeed p), ∀ j0 : ℤ, (x.1.addIndex j0).aligned (planeSeed p) x.2.rep →
    ∀ (c : ℚ × ℚ) (ρ : ℚ) (N m : ℤ), 0 < ρ → (0 : ℂ) ∉ closedBall (ratC c) ρ → ∀ s : ℝ,
      (discSheet 0 (ratC c) N).marked ⊤ (x.1.addIndex j0).sequence s m →
      x.1.η s ∈ ball (ratC c) ((ρ : ℝ) / 4) →
      ∃ (i : ℕ) (d e : ℚ) (r t : ℝ), 0 < d ∧ d < e ∧ e < ρ / 2 ∧ w i ∈ ball (ratC c) (d : ℝ) ∧ r < s ∧ s < t ∧
        (Curve.ofFun fun u => pt (x.1.η (r + (t - r) * u))).subarc
          (rd hq hG (w i) (ratC c) d e (cfield p (discSheet 0 (ratC c) N).log m x.2.rep _))

/-- The disk ray of the rescaled field is the rescaled exit curve of the plane field. -/
def PartDisk (p : PairParameters) (w : ℕ → ℂ) (hq : flowing p.q) (hG : PlaneGraph (sd p.q)) : Prop :=
  ∀ᵐ x ∂entrance (planeSeed p), ∀ R : ℕ, 0 < R → ∀ (c : ℚ × ℚ) (d e ε : ℚ) (i : ℕ), 0 < d → d < e → e < ε →
    w i ∈ ball (ratC c) (d : ℝ) → (0 : ℂ) ∉ closedBall (ratC c) (ε : ℝ) →
    ball (ratC c / (R : ℂ)) ((ε : ℝ) / R) ⊆ D →
    ∀ (lg : ℂ → ℂ) (m j : ℤ) (ψ : DiskField), DifferentiableOn ℂ lg (ball (ratC c) (ε : ℝ)) →
      (∀ z ∈ ball (ratC c) (ε : ℝ), Complex.exp (lg z) = z) →
      restrictField (win (ball (ratC c / (R : ℂ)) ((e : ℝ) / R))) ψ =
        pullAdd (win (ball (ratC c / (R : ℂ)) ((e : ℝ) / R))) (fun ζ => (R : ℂ) * ζ)
          (fun ζ => -(planeSeed p).A * (lg ((R : ℂ) * ζ)).im + m * (planeSeed p).r + j * (Seed.flow p.q 0 0).r)
          x.2.rep →
      ray p.q 0 0 (win (ball (ratC c / (R : ℂ)) ((d : ℝ) / R))) (win (ball (ratC c / (R : ℂ)) ((e : ℝ) / R)))
          (win (ball (ratC c / (R : ℂ)) ((ε : ℝ) / R))) (w i / (R : ℂ)) ψ =
        (rd hq hG (w i) (ratC c) d e (cfield p lg m x.2.rep _)).map (dilation ((R : ℝ)⁻¹))

/-- A logarithm on a disc which misses the origin is one branch of the logarithm of the disc. -/
theorem sheet_of_log {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (h0 : (0 : ℂ) ∉ closedBall c ρ) {f : ℂ → ℂ}
    (hf : ContinuousOn f (ball c ρ)) (hexp : ∀ z ∈ ball c ρ, Complex.exp (f z) = z) :
    ∃ N : ℤ, EqOn f (discSheet 0 c N).log (ball c ρ) := by
  have hcρ : ρ < ‖c‖ := by
    have := mt mem_closedBall'.2 h0
    rw [dist_zero_right] at this
    exact not_le.1 this
  have hc : c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hcρ
    linarith
  have hslit : ∀ z ∈ ball c ρ, z / c ∈ Complex.slitPlane := by
    intro z hz
    refine Or.inl ?_
    have h1 : ‖z / c - 1‖ < 1 := by
      rw [div_sub_one hc, norm_div, div_lt_one (norm_pos_iff.2 hc), ← dist_eq_norm]
      exact (mem_ball.1 hz).trans hcρ
    have h2 := (abs_le.1 (Complex.abs_re_le_norm (z / c - 1))).1
    rw [Complex.sub_re, Complex.one_re] at h2
    linarith
  set g : ℂ → ℂ := fun z => f z - (Complex.log c + Complex.log (z / c)) with hg
  have hgc : ContinuousOn g (ball c ρ) := by
    refine hf.sub (continuousOn_const.add ?_)
    exact (continuousOn_id.div_const c).clog hslit
  have hint : ∀ z ∈ ball c ρ, ∃ n : ℤ, g z = n * (2 * π * Complex.I) := by
    intro z hz
    have hz0 : z ≠ 0 := by
      intro h
      exact Complex.slitPlane_ne_zero (hslit z hz) (by rw [h, zero_div])
    refine Complex.exp_eq_one_iff.1 ?_
    simp only [g]
    rw [Complex.exp_sub, Complex.exp_add, Complex.exp_log hc, Complex.exp_log (div_ne_zero hz0 hc), hexp z hz,
      mul_div_cancel₀ z hc, div_self hz0]
  set k : ℂ → ℝ := fun z => (g z).im / (2 * π) with hk
  have hkc : ContinuousOn k (ball c ρ) := (Complex.continuous_im.comp_continuousOn hgc).div_const _
  have hkint : ∀ z ∈ ball c ρ, ∀ n : ℤ, g z = n * (2 * π * Complex.I) → k z = n := by
    intro z _ n hn
    simp only [k, hn]
    have : ((n : ℂ) * (2 * π * Complex.I)).im = n * (2 * π) := by simp [Complex.mul_im]
    rw [this, mul_div_assoc, div_self (by positivity), mul_one]
  have hmem : c ∈ ball c ρ := mem_ball_self hρ
  obtain ⟨N, hN⟩ := hint c hmem
  have hconst : ∀ z ∈ ball c ρ, k z = N := by
    intro z hz
    obtain ⟨n, hn⟩ := hint z hz
    rw [hkint z hz n hn]
    have key : ∀ a b : ℂ, a ∈ ball c ρ → b ∈ ball c ρ → ∀ n n' : ℤ, k a = n → k b = n' → ¬ n < n' := by
      intro a b ha hb n n' e1 e2 hlt
      have h1 : (n : ℝ) + 1 ≤ n' := by exact_mod_cast hlt
      have h2 : (n : ℝ) + 1 / 2 ∈ Icc (k a) (k b) := by
        rw [e1, e2]
        exact ⟨by linarith, by linarith⟩
      obtain ⟨y, hy, he⟩ := (convex_ball c ρ).isPreconnected.intermediate_value ha hb hkc h2
      obtain ⟨n'', hn''⟩ := hint y hy
      rw [hkint y hy n'' hn''] at he
      have h3 : (2 : ℝ) * n'' = 2 * n + 1 := by linarith
      have h4 : (2 : ℤ) * n'' = 2 * n + 1 := by exact_mod_cast h3
      omega
    have e1 := hkint z hz n hn
    have e2 := hkint c hmem N hN
    rcases lt_trichotomy n N with h | h | h
    · exact absurd h (key z c hz hmem n N e1 e2)
    · exact_mod_cast h
    · exact absurd h (key c z hmem hz N n e2 e1)
  refine ⟨N, fun z hz => ?_⟩
  obtain ⟨n, hn⟩ := hint z hz
  have hnN : n = N := by
    have := (hkint z hz n hn).symm.trans (hconst z hz)
    exact_mod_cast this
  have : f z = Complex.log c + Complex.log (z / c) + N * (2 * π * Complex.I) := by
    rw [← hnN, ← hn]
    simp only [g]
    ring
  rw [this]
  simp only [discSheet, sub_zero, fullTurn]
  push_cast
  ring

/-- Rational points are dense. -/
theorem exists_ratC (z : ℂ) {e : ℝ} (he : 0 < e) : ∃ c : ℚ × ℚ, dist (ratC c) z < e := by
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show z.re - e / 2 < z.re + e / 2 by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show z.im - e / 2 < z.im + e / 2 by linarith)
  refine ⟨(a, b), ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
  have h1 : |(ratC (a, b) - z).re| < e / 2 := by
    rw [Complex.sub_re, abs_lt]
    change -(e / 2) < (a : ℝ) - z.re ∧ (a : ℝ) - z.re < e / 2
    exact ⟨by linarith, by linarith⟩
  have h2 : |(ratC (a, b) - z).im| < e / 2 := by
    rw [Complex.sub_im, abs_lt]
    change -(e / 2) < (b : ℝ) - z.im ∧ (b : ℝ) - z.im < e / 2
    exact ⟨by linarith, by linarith⟩
  linarith

theorem planeSeed_good {p : PairParameters} (hp : p.good) : (planeSeed p).good := by
  have hq : 0 < p.q := hp.1.1
  have hlam : 0 < lam p.q := div_pos Real.pi_pos (Real.sqrt_pos.2 hq)
  refine ⟨hq, ?_⟩
  change -2 < p.left + p.right + 2
  have h1 : -2 < p.left := by
    unfold PairParameters.left
    have : 0 < (p.r - p.d) / lam p.q := div_pos (by linarith [hp.2.2]) hlam
    linarith
  have h2 : -2 < p.right := by
    unfold PairParameters.right
    have : 0 < p.d / lam p.q := div_pos hp.2.1 hlam
    linarith
  linarith

/-- **The disk rays follow the plane line.** -/
theorem partFollow_of (p : PairParameters) (w : ℕ → ℂ) (hp : p.good) (hG : PlaneGraph (sd p.q))
    (h1 : PartMerge p w ⟨hp.1.1, hp.1.2⟩ hG) (h2 : PartDisk p w ⟨hp.1.1, hp.1.2⟩ hG) : PartFollow p w := by
  have hs : (planeSeed p).good := planeSeed_good hp
  filter_upwards [h1, h2, ae_entrance_aligned hs, ae_nice hs hp.1.2] with x x1 x2 ⟨j0, hj0⟩ hn
  intro R hR a0 ρ0 lg m j ψ hball hlg hexp t ht htb hmk hψ N hN e he
  have hmk0 := hmk j0 hj0
  have hR' : (0 : ℝ) < R := Nat.cast_pos.2 hR
  have hRc : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hR.ne'
  set γ0 : ℂ := sLine x.1.η R t with hγ0
  set s : ℝ := 1 + (t : ℝ) with hsdef
  have hηs : x.1.η s = (R : ℂ) * γ0 := by
    change x.1.η s = (R : ℂ) * (x.1.η s / (R : ℂ))
    rw [mul_div_cancel₀ _ hRc]
  -- a small disc about the visit
  obtain ⟨κ, hκ, hκsub⟩ := Metric.mem_nhds_iff.1 (inter_mem hN (isOpen_ball.mem_nhds htb))
  have hRκ : 0 < (R : ℝ) * κ := mul_pos hR' hκ
  obtain ⟨ρ, hρ1, hρ2⟩ := exists_rat_btwn (show (R : ℝ) * κ / 8 < R * κ / 4 by linarith)
  have hρ0 : (0 : ℝ) < ρ := lt_trans (by linarith) hρ1
  have hρq : 0 < ρ := by exact_mod_cast hρ0
  obtain ⟨c, hc⟩ := exists_ratC ((R : ℂ) * γ0) (show (0 : ℝ) < ρ / 8 by linarith)
  have hsub : closedBall (ratC c) ρ ⊆ ball ((R : ℂ) * γ0) (R * κ) := by
    intro y hy
    rw [mem_ball]
    have := dist_triangle y (ratC c) ((R : ℂ) * γ0)
    have := mem_closedBall.1 hy
    linarith
  have hback : ∀ y ∈ closedBall (ratC c) (ρ : ℝ), y / (R : ℂ) ∈ N ∩ ball a0 ρ0 := by
    intro y hy
    refine hκsub ?_
    have h3 := mem_ball.1 (hsub hy)
    rw [mem_ball, dist_eq_norm]
    have e1 : y / (R : ℂ) - γ0 = (y - (R : ℂ) * γ0) / (R : ℂ) := by field_simp
    rw [e1, norm_div, Complex.norm_natCast, div_lt_iff₀ hR', ← dist_eq_norm]
    exact h3.trans_eq (mul_comm _ _)
  have hbig : closedBall (ratC c) (ρ : ℝ) ⊆ ball ((R : ℂ) * a0) (R * ρ0) := by
    intro y hy
    have h3 := mem_ball.1 (hback y hy).2
    rw [dist_eq_norm] at h3
    rw [mem_ball, dist_eq_norm]
    have e1 : y - (R : ℂ) * a0 = (R : ℂ) * (y / (R : ℂ) - a0) := by field_simp
    rw [e1, norm_mul, Complex.norm_natCast]
    exact mul_lt_mul_of_pos_left h3 hR'
  have h0 : (0 : ℂ) ∉ closedBall (ratC c) (ρ : ℝ) := by
    intro h
    have h3 := (hball (hback 0 h).2).2
    exact h3 (by rw [zero_div]; rfl)
  have hηball : x.1.η s ∈ ball (ratC c) ((ρ : ℝ) / 4) := by
    rw [mem_ball, hηs, dist_comm]
    linarith
  -- the branch of the logarithm
  have hlgc : ContinuousOn lg (ball (ratC c) (ρ : ℝ)) :=
    hlg.continuousOn.mono (ball_subset_closedBall.trans hbig)
  obtain ⟨n, hn'⟩ := sheet_of_log hρ0 h0 hlgc fun z hz => hexp z (hbig (ball_subset_closedBall hz))
  have hmk1 : (discSheet 0 (ratC c) n).marked ⊤ (x.1.addIndex j0).sequence s m := by
    have hat : Ray.atPoint ⊤ 0 (x.1.addIndex j0).sequence s = x.1.η s := by
      change N25_6Fin.posAt (around ⊤ 0) (x.1.addIndex j0).sequence s + 0 = x.1.η s
      rw [hn.posAt, add_zero]
    have hm : x.1.η s ∈ ball (ratC c) (ρ : ℝ) := ball_subset_ball (by linarith) hηball
    unfold Sheet.marked at hmk0 ⊢
    change (discSheet 0 (ratC c) n).log (Ray.atPoint ⊤ 0 (x.1.addIndex j0).sequence s) = _
    change lg (Ray.atPoint ⊤ 0 (x.1.addIndex j0).sequence s) = _ at hmk0
    rw [hat] at hmk0 ⊢
    rw [← hn' hm]
    exact hmk0
  obtain ⟨i, d, e', r, t', hd, hde, heρ, hwi, hrs, hst, hfol⟩ := x1 j0 hj0 c ρ n m hρq h0 s hmk1 hηball
  obtain ⟨ε, hε1, hε2⟩ := exists_between heρ
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hde0 : (d : ℝ) < e' := by exact_mod_cast hde
  have hε1' : (e' : ℝ) < ε := by exact_mod_cast hε1
  have hε2' : (ε : ℝ) < ρ / 2 := by
    have := (Rat.cast_lt (K := ℝ)).2 hε2
    simpa using this
  have hεsub : closedBall (ratC c) (ε : ℝ) ⊆ closedBall (ratC c) (ρ : ℝ) := closedBall_subset_closedBall (by linarith)
  -- the discs after rescaling
  have hscale : ∀ (y : ℂ) (a : ℝ), y ∈ ball (ratC c / (R : ℂ)) (a / R) ↔ (R : ℂ) * y ∈ ball (ratC c) a := by
    intro y a
    rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, lt_div_iff₀ hR']
    have e1 : (R : ℂ) * y - ratC c = (R : ℂ) * (y - ratC c / (R : ℂ)) := by field_simp
    rw [e1, norm_mul, Complex.norm_natCast, mul_comm]
  have hεN : ball (ratC c / (R : ℂ)) ((ε : ℝ) / R) ⊆ N ∩ ball a0 ρ0 := by
    intro y hy
    have h3 := hback _ (hεsub (ball_subset_closedBall ((hscale y ε).1 hy)))
    rwa [mul_div_cancel_left₀ _ hRc] at h3
  have hrat : ratPoint (ratC c / (R : ℂ)) := by
    refine ⟨c.1 / R, c.2 / R, ?_⟩
    have e1 : ratC c = (c.1 : ℂ) + (c.2 : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [ratC]
    rw [e1]
    push_cast
    ring
  -- the times
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  set a : ℝ := max ((t : ℝ) - min e t / 2) ((r - 1 + t) / 2) with ha
  set b : ℝ := min ((t : ℝ) + e / 2) ((t' - 1 + t) / 2) with hb
  have hrs' : r - 1 < t := by linarith
  have hst' : (t : ℝ) < t' - 1 := by linarith
  have hat : a < t := max_lt (by have := lt_min he ht0; linarith) (by linarith)
  have htb' : (t : ℝ) < b := lt_min (by linarith) (by linarith)
  have ha0 : 0 < a := lt_of_lt_of_le (by have := min_le_right e (t : ℝ); linarith) (le_max_left _ _)
  have hta : (t : ℝ) - e < a := lt_of_lt_of_le (by have := min_le_left e (t : ℝ); linarith) (le_max_left _ _)
  have hbt : b < t + e := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have har : r - 1 < a := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hbr : b < t' - 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hdisk := x2 R hR c d e' ε i hd hde hε1 hwi (fun h => h0 (hεsub h))
    (hεN.trans fun y hy => (hball hy.2).1) lg m j ψ
    (hlg.mono (ball_subset_closedBall.trans (hεsub.trans hbig)))
    (fun z hz => hexp z (hbig (hεsub (ball_subset_closedBall hz))))
    (hψ (ratC c / (R : ℂ)) ((e' : ℝ) / R)
      (((ball_subset_ball (by gcongr)).trans hεN).trans inter_subset_right))
  have hcf : cfield p lg m x.2.rep (win (ball (ratC c) e')) =
      cfield p (discSheet 0 (ratC c) n).log m x.2.rep (win (ball (ratC c) e')) := by
    refine IGBlueprint.Lib.N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun z hz => ?_) _
    have hz' : z ∈ ball (ratC c) (ρ : ℝ) := ball_subset_ball (by linarith) (interior_subset hz)
    simp only [hn' hz']
  rw [hcf] at hdisk
  refine ⟨i, ratC c / (R : ℂ), d / R, e' / R, ε / R, a, b, hrat, ?_, ?_, ?_, ?_, ha0, hat, htb', hta, hbt, ?_⟩
  · have : (d : ℚ) / R < e' / R := div_lt_div_of_pos_right hde (by exact_mod_cast hR)
    exact this
  · exact div_lt_div_of_pos_right hε1 (by exact_mod_cast hR)
  · push_cast
    exact hεN
  · push_cast
    rw [hscale]
    rwa [mul_div_cancel₀ _ hRc]
  · push_cast
    rw [hdisk]
    have hrt : r < t' := hrs.trans hst
    set F : ℝ → Sph := fun u => pt (x.1.η (r + (t' - r) * u)) with hF
    have hηc : Continuous x.1.η := hn.cont
    have hFc : Continuous F := (OnePoint.continuous_coe.comp hηc).comp (by fun_prop)
    set α : ℝ := (1 + a - r) / (t' - r) with hα
    set β : ℝ := (1 + b - r) / (t' - r) with hβ
    have hα0 : 0 ≤ α := div_nonneg (by linarith) (by linarith)
    have hαβ : α ≤ β := div_le_div_of_nonneg_right (by linarith) (by linarith)
    have hβ1 : β ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have hwin := IGBlueprint.Lib.N79_1SubarcKit.ofFun_window_subarc hFc.continuousOn hα0 hαβ hβ1
    have h3 := IGBlueprint.Lib.N63_1Fin.subarc_trans hwin hfol
    have hdil : Continuous (dilation ((R : ℝ)⁻¹)) :=
      IGBlueprint.Lib.N17_2Rev.continuous_dilation (inv_pos.2 hR')
    have h4 := IGBlueprint.Lib.N60_1Fin.subarc_map h3 hdil.continuousOn
    have hwc : Continuous fun u => F (α + (β - α) * u) := hFc.comp (by fun_prop)
    rw [IGBlueprint.Lib.N5_2.map_ofFun hwc.continuousOn hdil] at h4
    have hcurve : (Curve.ofFun fun u => pt (sLine x.1.η R (a + (b - a) * u).toNNReal)) =
        Curve.ofFun (dilation ((R : ℝ)⁻¹) ∘ fun u => F (α + (β - α) * u)) := by
      refine IGBlueprint.Lib.N5_2.ofFun_congr fun u hu => ?_
      have h5 : 0 ≤ a + (b - a) * u := by
        have := mul_nonneg (sub_nonneg.2 (hat.trans htb').le) hu.1
        linarith
      have e1 : r + (t' - r) * (α + (β - α) * u) = 1 + (a + (b - a) * u) := by
        have : t' - r ≠ 0 := by linarith
        rw [hα, hβ]
        field_simp
        ring
      simp only [Function.comp, F, e1]
      change pt (x.1.η (1 + ((a + (b - a) * u).toNNReal : ℝ)) / (R : ℂ)) = _
      rw [Real.coe_toNNReal _ h5]
      change _ = pt ((((R : ℝ)⁻¹ : ℝ) : ℂ) * x.1.η (1 + (a + (b - a) * u)))
      congr 1
      push_cast
      rw [div_eq_inv_mul]
    rw [hcurve]
    exact h4

end

end IGBlueprint.QLines
end

section
/-!
# The merging at every visit of the plane line

`partMerge_all`: `PartMerge`. For `ρ < q/2 - 2` from the short ordinary helpers of the plane line, and
otherwise, where the line is fresh at every time, from the conical helpers.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal Real Classical
open LQGMetric InteractingSLE.GFF

namespace IGBlueprint.QLines

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N25_1Fin
  IGBlueprint.Lib.N22_1Fin

noncomputable section

/-- The disc with rational data, seen from `w`. -/
abbrev dw (c : ℚ × ℚ) (d : ℚ) (w : ℂ) : Window := around (win (ball (ratC c) (d : ℝ))) w

theorem points_disc_win (c : ℂ) (d : ℝ) : points (win (ball c d)) = ball c d := isOpen_ball.interior_eq

theorem points_dw (c : ℚ × ℚ) (d : ℚ) (w : ℂ) : points (dw c d w) = ball (ratC c - w) (d : ℝ) := by
  ext v
  rw [dw, N25_1Fin.mem_around, points_disc_win, mem_ball, mem_ball, dist_eq_norm, dist_eq_norm,
    show v + w - ratC c = v - (ratC c - w) by ring]

theorem pr_dw {c : ℚ × ℚ} {d e : ℚ} {w : ℂ} (hw : w ∈ ball (ratC c) (d : ℝ)) (hde : (d : ℝ) < e) :
    Pr (dw c d w) (dw c e w) := by
  have hd : (0 : ℝ) < d := pos_of_mem_ball hw
  have he : (0 : ℝ) < e := hd.trans hde
  have hcl : closure (points (dw c d w)) = closedBall (ratC c - w) (d : ℝ) := by
    rw [points_dw, closure_ball _ hd.ne']
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [points_dw, mem_ball, dist_comm, dist_zero_right, ← dist_eq_norm, dist_comm]
    exact mem_ball.1 hw
  · rw [points_dw]
    exact (convex_ball _ _).isConnected (nonempty_ball.2 hd)
  · rw [points_dw]
    exact (convex_ball _ _).isConnected (nonempty_ball.2 he)
  · rw [hcl]
    exact isCompact_closedBall _ _
  · rw [hcl, points_dw]
    exact closedBall_subset_ball hde
  · rw [points_dw, closure_ball _ he.ne']
    exact isCompact_closedBall _ _

theorem inside_dw {c : ℚ × ℚ} {e : ℚ} {w : ℂ} {ρ : ℝ} (he : (0 : ℝ) < e) (heρ : (e : ℝ) < ρ) :
    insideCompactly (dw c e w) (around (ballWin (ratC c) ρ) w) := by
  have hcl : closure (points (dw c e w)) = closedBall (ratC c - w) (e : ℝ) := by
    rw [points_dw, closure_ball _ he.ne']
  refine ⟨by rw [hcl]; exact isCompact_closedBall _ _, fun v hv => ?_⟩
  rw [hcl, mem_closedBall, dist_eq_norm] at hv
  rw [N25_1Fin.mem_around]
  change v + w ∈ points (win (ball (ratC c) ρ))
  rw [points_disc_win, mem_ball, dist_eq_norm, show v + w - ratC c = v - (ratC c - w) by ring]
  exact hv.trans_lt heρ

/-- The helper test: the ray is fine and its exit curves from rational discs are read by the plane maps. -/
def mb {q : ℝ} (hq : flowing q) (hG : PlaneGraph (sd q)) : HelperTest := fun V w _ =>
  {y | IsCompact (closure (points V)) → N25_1Fin.Rg (sd q) (around V w) y.1 ∧ Fine (around V w) y.1 ∧
    ∀ i : (ℚ × ℚ) × ℚ × ℚ, Pr (dw i.1 i.2.1 w) (dw i.1 i.2.2 w) →
      insideCompactly (dw i.1 i.2.2 w) (around V w) →
      lg hq hG (dw i.1 i.2.1 w) (dw i.1 i.2.2 w) (reduceField (sd q).r (restrictField (dw i.1 i.2.2 w) y.2)) =
        (Ray.stop (around V w) (dw i.1 i.2.1 w) y.1).exitPath (dw i.1 i.2.1 w)}

theorem typical_mb {q : ℝ} (hq : flowing q) (hG : PlaneGraph (sd q)) : typicalHelper q (mb hq hG) := by
  intro V w θ hw hV hVc
  by_cases hcpt : IsCompact (closure (points V))
  swap
  · exact ae_of_all _ fun _ h => absurd h hcpt
  have hVt : V ≠ ⊤ := by
    rintro rfl
    rw [show points (⊤ : Window) = univ from rfl, closure_univ] at hcpt
    exact noncompact_univ ℂ hcpt
  set c := θ * chi q with hc
  have hm : Harmonic (points V) (0 : ℂ → ℝ) := fun _ _ => InnerProductSpace.harmonicAt_const 0
  have hU := N30_2Around.properData_around (m := 0) (z := w) c hV hVt hVc hm hw
  have em : (fun u : ℂ => (0 : ℂ → ℝ) (u + w) + c) = fun _ => c := by
    funext u; exact zero_add c
  have E := N25_1Fin.exitLaws_of N22_1Fin.n22_1_of (good hq) hU
  rw [em] at hU E
  have hid : HasLawOn (maximal (sd q) (around V w) fun _ => c)
      (fun y : MaxPair (around V w) => (y.1, y.2)) (maximal (sd q) (around V w) fun _ => c) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have h1 := N25_1Fin.rg_proper E (γ := Prod.fst) (X := Prod.snd) hid
  have h2 : ∀ᵐ y ∂maximal (sd q) (around V w) (fun _ => c), ∀ n,
      (y.1 n).ordinaryTo (Ray.endTime (around V w) y.1 n) := ae_all_iff.2 fun n => by
    have h5 := (N23_1Fin.n23_1 (sd q) (good hq) hq.2).2.1 _ (exhauster (around V w) n) _ hU
      (E.ex.1 n).1
    rw [← (E.max.2.2 n).2] at h5
    exact ae_of_ae_map (E.max.2.2 n).1 h5
  have h3 : ∀ᵐ y ∂maximal (sd q) (around V w) (fun _ => c), ∀ i : (ℚ × ℚ) × ℚ × ℚ,
      Pr (dw i.1 i.2.1 w) (dw i.1 i.2.2 w) → insideCompactly (dw i.1 i.2.2 w) (around V w) →
      lg hq hG (dw i.1 i.2.1 w) (dw i.1 i.2.2 w) (reduceField (sd q).r (restrictField (dw i.1 i.2.2 w) y.2)) =
        (Ray.stop (around V w) (dw i.1 i.2.1 w) y.1).exitPath (dw i.1 i.2.1 w) := by
    rw [ae_all_iff]; intro i
    by_cases h : Pr (dw i.1 i.2.1 w) (dw i.1 i.2.2 w) ∧ insideCompactly (dw i.1 i.2.2 w) (around V w)
    · have hW : exitWindow (dw i.1 i.2.1 w) (around V w) := ⟨h.1.1, h.1.2.1, h.1.2.2.2.1.1,
        h.1.2.2.2.1.2.trans (subset_closure.trans h.2.2)⟩
      have h4 := N25_1Fin.law_stop E (γ := Prod.fst) (X := Prod.snd) hid hW
      have h5 := ae_exit_local hq hG hU h.1 h.2
      rw [← h4.2] at h5
      exact (ae_of_ae_map h4.1 h5).mono fun _ h6 _ _ => h6
    · exact ae_of_all _ fun _ h1 h2 => absurd ⟨h1, h2⟩ h
  show ∀ᵐ y ∂maximal (sd q) (around V w) (fun _ => c), _
  filter_upwards [h1, h2, h3] with y y1 y2 y3 _
  exact ⟨y1, ⟨walks_of_rg y1, y2, y1.ex.2⟩, y3⟩

/-- An arc of an ordinary ray is part of each of its prefixes which contains it. -/
theorem arc_subarc_prefix {e : PlaneRay} (h0 : Tendsto e.η atBot (𝓝 0)) (hc : Continuous e.η) {T u v : ℝ}
    (huv : u < v) (hvT : v ≤ T) :
    (Curve.ofFun fun r => pt (e.η (u + (v - u) * r))).subarc (e.prefixTo T) := by
  set g : ℝ → ℂ := fun t => if t ≤ 0 then 0 else e.η (T + Real.log t) with hg
  have hgc : Continuous g := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    rcases lt_trichotomy t 0 with h | h | h
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [Iio_mem_nhds h] with s hs
      exact (if_pos (le_of_lt hs)).symm
    · subst h
      refine continuousAt_iff_continuous_left_right.2 ⟨?_, ?_⟩
      · exact (continuousWithinAt_const (b := (0 : ℂ))).congr (fun s hs => if_pos hs) (if_pos le_rfl)
      · refine continuousWithinAt_Ioi_iff_Ici.1 ?_
        have h1 : Tendsto (fun s => e.η (T + Real.log s)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
          h0.comp (tendsto_atBot_add_const_left _ T Real.tendsto_log_nhdsGT_zero)
        have h2 : g 0 = 0 := if_pos le_rfl
        rw [ContinuousWithinAt, h2]
        refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (if_neg (not_le.2 hs)).symm
    · have h1 : ContinuousAt (fun s => e.η (T + Real.log s)) t :=
        hc.continuousAt.comp (continuousAt_const.add (Real.continuousAt_log h.ne'))
      refine h1.congr ?_
      filter_upwards [Ioi_mem_nhds h] with s hs
      exact (if_neg (not_le.2 hs)).symm
  have hpre : e.prefixTo T = Curve.ofFun fun t => pt (g t) := by
    unfold PlaneRay.prefixTo
    congr 1
    funext t
    simp only [g, apply_ite pt]
  set a : ℝ := Real.exp (u - T) with ha
  set b : ℝ := Real.exp (v - T) with hb
  have ha0 : 0 < a := Real.exp_pos _
  have hab : a < b := Real.exp_lt_exp.2 (by linarith)
  have hb1 : b ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hF : Continuous fun t => pt (g t) := OnePoint.continuous_coe.comp hgc
  have hwin := IGBlueprint.Lib.N79_1SubarcKit.ofFun_window_subarc hF.continuousOn ha0.le hab.le hb1
  rw [hpre]
  have heq : (Curve.ofFun fun t => pt (g (a + (b - a) * t))) =
      Curve.ofFun fun r => pt (e.η (u + (v - u) * r)) := by
    set G : ℝ → Sph := fun r => pt (e.η (u + (v - u) * r)) with hG
    set φ : ℝ → ℝ := fun t => (T + Real.log (a + (b - a) * t) - u) / (v - u) with hφ
    have hvu : 0 < v - u := sub_pos.2 huv
    have hin : ∀ t ∈ unitInterval, a ≤ a + (b - a) * t ∧ a + (b - a) * t ≤ b := by
      intro t ht
      have h1 := mul_nonneg (sub_pos.2 hab).le ht.1
      have h2 := mul_le_mul_of_nonneg_left ht.2 (sub_pos.2 hab).le
      exact ⟨by linarith, by linarith⟩
    have hpos : ∀ t ∈ unitInterval, 0 < a + (b - a) * t := fun t ht => ha0.trans_le (hin t ht).1
    have hla : Real.log a = u - T := Real.log_exp _
    have hlb : Real.log b = v - T := Real.log_exp _
    have hmap : ∀ t ∈ unitInterval, φ t ∈ unitInterval := by
      intro t ht
      have h1 := Real.log_le_log ha0 (hin t ht).1
      have h2 := Real.log_le_log (hpos t ht) (hin t ht).2
      rw [hla] at h1
      rw [hlb] at h2
      exact ⟨div_nonneg (by linarith) hvu.le, (div_le_one hvu).2 (by linarith)⟩
    have hφc : ContinuousOn φ unitInterval := by
      refine ContinuousOn.div_const (ContinuousOn.sub (continuousOn_const.add ?_) continuousOn_const) _
      exact (by fun_prop : Continuous fun t : ℝ => a + (b - a) * t).continuousOn.log fun t ht => (hpos t ht).ne'
    have hφm : MonotoneOn φ unitInterval := by
      intro s hs t ht hst
      have h1 := mul_le_mul_of_nonneg_left hst (sub_pos.2 hab).le
      have h2 := Real.log_le_log (hpos s hs) (show a + (b - a) * s ≤ a + (b - a) * t by linarith)
      exact div_le_div_of_nonneg_right (by linarith) hvu.le
    have h00 : φ 0 = 0 := by
      simp only [φ, mul_zero, add_zero, hla]
      rw [show T + (u - T) - u = 0 by ring, zero_div]
    have h11 : φ 1 = 1 := by
      simp only [φ, mul_one]
      rw [add_sub_cancel, hlb, show T + (v - T) - u = v - u by ring, div_self hvu.ne']
    have hGc : Continuous G := OnePoint.continuous_coe.comp (hc.comp (by fun_prop))
    have h1 : (Curve.ofFun fun t => pt (g (a + (b - a) * t))) = Curve.ofFun (G ∘ φ) := by
      refine IGBlueprint.Lib.N5_2.ofFun_congr fun t ht => ?_
      have h2 : g (a + (b - a) * t) = e.η (T + Real.log (a + (b - a) * t)) :=
        if_neg (not_le.2 (hpos t ht))
      have h3 : u + (v - u) * φ t = T + Real.log (a + (b - a) * t) := by
        simp only [φ]
        rw [mul_div_cancel₀ _ hvu.ne']
        ring
      simp only [Function.comp, G, h2, h3]
    rw [h1]
    exact IGBlueprint.Lib.N5_2.ofFun_comp hGc.continuousOn hmap hφc hφm h00 h11
  rwa [heq] at hwin

theorem integrable_mul_test {W : Window} {g : ℂ → ℝ} (hg : ContinuousOn g (points W)) (φ : Test W) :
    Integrable (fun z => g z * φ z) := by
  refine (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) ?_).1 ?_
  · exact fun z hz => subset_tsupport _ (right_ne_zero_of_mul hz)
  · exact ((hg.mono φ.tsupport_subset).mul φ.continuous.continuousOn).integrableOn_compact φ.hasCompactSupport

/-- The helper field, moved back, is the field of the plane line near the visit. -/
theorem move_cfield (p : PairParameters) {V O E : Window} (hOV : O ≤ V) (hEO : E ≤ O) (w : ℂ) (l : Sheet)
    (hl : ContinuousOn l.log (points O)) (m : ℤ) (h : PlaneField) (y : Fld (around V w))
    (hf : moveField O (-w) (-((m : ℝ) * (planeSeed p).r)) y = l.field O (planeSeed p) h) :
    moveField (around E w) w 0 (cfield p l.log m h E) = restrictField (around E w) y := by
  have hEV : around E w ≤ around V w := fun v hv =>
    N25_1Fin.mem_around.2 (hOV (hEO (N25_1Fin.mem_around.1 hv)))
  have hmaps : ∀ u ∈ points (around E w), u + w ∈ points E := fun _ => N25_1Fin.mem_around.1
  have hO' : ∀ v ∈ points O, v + -w ∈ points (around V w) := fun v hv => maps_around v (hOV hv)
  refine N25_2.fld_ext fun φ => ?_
  set ψ : Test E := bk w hmaps φ with hψ
  set χ : Test O := InteractingSLE.GFF.testIncl E O ψ with hχ
  have hχψ : ∀ z, χ z = ψ z := fun z => congrFun (InteractingSLE.GFF.coe_testIncl hEO ψ) z
  set g : ℂ → ℝ := fun ζ => -(planeSeed p).A * (l.log ζ).im + m * (planeSeed p).r with hg
  have hins : ContinuousOn (l.insertion (planeSeed p)) (points O) := by
    refine ContinuousOn.sub ?_ ?_
    · exact continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hl)
    · exact continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hl)
  have hgc : ContinuousOn g (points E) :=
    (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn (hl.mono hEO))).add continuousOn_const
  -- the field of the plane line on the disc
  have h1 : cfield p l.log m h E ψ = h (InteractingSLE.GFF.testIncl E ⊤ ψ) + ∫ z, g z * ψ z := by
    have hp : N21_2Fin.IsPush (fun ζ : ℂ => ζ) E ψ (InteractingSLE.GFF.testIncl E ⊤ ψ) := by
      refine ⟨fun z hz => ?_, fun z _ => ?_⟩
      · rw [congrFun (InteractingSLE.GFF.coe_testIncl (U := E) (D := ⊤) le_top ψ) z]
        exact image_eq_zero_of_notMem_tsupport fun h => hz ⟨z, ψ.tsupport_subset h, rfl⟩
      · rw [show deriv (fun ζ : ℂ => ζ) z = 1 from deriv_id z, norm_one, one_pow, mul_one]
        exact congrFun (InteractingSLE.GFF.coe_testIncl (U := E) (D := ⊤) le_top ψ) z
    exact hp.apply (g := g) differentiableOn_id (fun _ _ _ _ h => h) (fun _ _ => show _ ∈ points (⊤ : Window) from trivial) hgc h
  -- the helper field
  have h2 := congrArg (fun T : Fld O => T χ) hf
  have e1 : bk (-w) hO' χ = InteractingSLE.GFF.testIncl (around E w) (around V w) φ := by
    ext v
    rw [bk_apply, sub_neg_eq_add, hχψ, hψ, bk_apply, add_sub_cancel_right]
    exact (congrFun (InteractingSLE.GFF.coe_testIncl hEV φ) v).symm
  have e2 : InteractingSLE.GFF.testIncl O ⊤ χ = InteractingSLE.GFF.testIncl E ⊤ ψ := by
    ext z
    refine (congrFun (InteractingSLE.GFF.coe_testIncl (U := O) (D := ⊤) le_top χ) z).trans ?_
    rw [hχψ]
    exact (congrFun (InteractingSLE.GFF.coe_testIncl (U := E) (D := ⊤) le_top ψ) z).symm
  have e3 : mass χ = mass φ := by
    have : mass χ = mass ψ := by
      unfold mass
      exact integral_congr_ae (ae_of_all _ hχψ)
    rw [this, hψ, mass_bk]
  have e4 : l.field O (planeSeed p) h χ =
      h (InteractingSLE.GFF.testIncl O ⊤ χ) + ∫ z, l.insertion (planeSeed p) z * χ z := by
    change restrictField O h χ + regular O (l.insertion (planeSeed p)) χ = _
    rw [N25_2.restrictField_eq le_top, InteractingSLE.GFF.restrictDist_apply,
      N25_2.regular_apply (hins.locallyIntegrableOn O.isOpen.measurableSet)]
  have e5 : (∫ z, g z * ψ z) = (∫ z, l.insertion (planeSeed p) z * χ z) + (m : ℝ) * (planeSeed p).r * mass φ := by
    have h3 : ∀ z, g z * ψ z = l.insertion (planeSeed p) z * χ z + (m : ℝ) * (planeSeed p).r * ψ z := by
      intro z
      have hb : (planeSeed p).b = 0 := rfl
      simp only [g, Sheet.insertion, hb, hχψ]
      ring
    have h4 : Integrable (fun z => ψ z) := ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport
    rw [integral_congr_ae (ae_of_all _ h3), integral_add (integrable_mul_test hins χ) (h4.const_mul _),
      integral_const_mul]
    have h5 : (∫ z, ψ z) = mass φ := by
      have : mass ψ = mass φ := by rw [hψ, mass_bk]
      exact this
    rw [h5]
  rw [moveField_apply hmaps, zero_mul, add_zero, ← hψ, h1, N25_2.restrictField_eq hEV,
    InteractingSLE.GFF.restrictDist_apply]
  simp only [moveField_apply hO'] at h2
  rw [e1, e3, e4, e2] at h2
  rw [e5]
  linarith

theorem moveField_zero_zero (h : PlaneField) : moveField (⊤ : Window) 0 0 h = h := by
  refine N25_2.fld_ext fun φ => ?_
  rw [moveField_apply (maps_top 0), zero_mul, add_zero]
  congr 1
  ext v
  rw [bk_apply, sub_zero]

/-- One short ordinary helper at a visit gives the merging at that visit. -/
theorem merge_of_helper (p : PairParameters) (w : ℕ → ℂ) (hp : p.good) (hG : PlaneGraph (sd p.q))
    (η : ℝ → ℂ) (S : Ray) (m : ℤ) (hpos : (Passage.fromRay ⊤ 0 S (planeSeed p) 0 m).pos = η) (h : PlaneField)
    (c : ℚ × ℚ) (ρ : ℚ) (N : ℤ) (hρ0 : 0 < ρ) (h0 : (0 : ℂ) ∉ closedBall (ratC c) (ρ : ℝ)) (s : ℝ) (i : ℕ)
    (hhelp : HelperIn (U := (⊤ : Window)) h S (planeSeed p) 0 s m (mb (q := p.q) ⟨hp.1.1, hp.1.2⟩ hG) (ballWin (ratC c) ρ)
      (ballWin (ratC c) ((ρ : ℝ) / 2)) (discSheet 0 (ratC c) N) (w i)) :
    ∃ (d e : ℚ) (r t : ℝ), 0 < d ∧ d < e ∧ e < ρ / 2 ∧ w i ∈ ball (ratC c) (d : ℝ) ∧ r < s ∧ s < t ∧
      (Curve.ofFun fun u => pt (η (r + (t - r) * u))).subarc
        (rd (q := p.q) ⟨hp.1.1, hp.1.2⟩ hG (w i) (ratC c) d e
          (cfield p (discSheet 0 (ratC c) N).log m h (win (ball (ratC c) (e : ℝ))))) := by
  have hq : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have hs : (planeSeed p).good := planeSeed_good hp
  have hk : (planeSeed p).q < 4 := hp.1.2
  obtain ⟨hO, y, hy, hfield, r, t, u, v, hrs, hst, -, hfr, hear, hag⟩ := hhelp
  have hρr : (0 : ℝ) < ρ := by exact_mod_cast hρ0
  have hOp : points (ballWin (ratC c) ((ρ : ℝ) / 2)) = ball (ratC c) ((ρ : ℝ) / 2) := points_disc_win _ _
  have hOV : (ballWin (ratC c) ((ρ : ℝ) / 2)) ≤ (ballWin (ratC c) ρ) := by
    change points (ballWin (ratC c) ((ρ : ℝ) / 2)) ⊆ points (ballWin (ratC c) ρ)
    rw [hOp, show points (ballWin (ratC c) ρ) = ball (ratC c) (ρ : ℝ) from points_disc_win _ _]
    exact ball_subset_ball (by linarith)
  have hVcpt : IsCompact (closure (points (ballWin (ratC c) ρ))) := by
    rw [show points (ballWin (ratC c) ρ) = ball (ratC c) (ρ : ℝ) from points_disc_win _ _, closure_ball _ hρr.ne']
    exact isCompact_closedBall _ _
  obtain ⟨hrg, hfi, hread⟩ := hy hVcpt
  set cr := Passage.ray (ballWin (ratC c) ρ) (w i) y.1 (planeSeed p).q (0 + (m : ℝ) * (planeSeed p).r / (planeSeed p).σ) with hcr
  have hvI : v ∈ cr.I := hfr.2.1 ⟨hfr.1.le, le_rfl⟩
  have hcpos : ∀ q ∈ cr.I, cr.pos q = N25_6Fin.posAt (around (ballWin (ratC c) ρ) (w i)) y.1 q + w i := fun q hq =>
    hfi.pos_eq hq
  -- a smaller disc which holds the seed and the past of the helper
  set K : Set ℂ := insert (w i) (cr.earlier v) with hKdef
  have hKsub : K ⊆ ball (ratC c) ((ρ : ℝ) / 2) := by
    rw [← hOp]
    exact insert_subset hO hear
  have hKc : IsCompact K := by
    refine (Metric.isCompact_of_isClosed_isBounded ?_ (isBounded_ball.subset
      ((subset_insert _ _).trans hKsub))).insert _
    exact isClosed_closure
  obtain ⟨y0, hy0, hmax⟩ := hKc.exists_isMaxOn (insert_nonempty _ _)
    (continuous_id.dist (continuous_const (y := ratC c))).continuousOn
  obtain ⟨d, hd1, hd2⟩ := exists_rat_btwn (show dist y0 (ratC c) < (ρ : ℝ) / 2 from mem_ball.1 (hKsub hy0))
  obtain ⟨e, he1, he2⟩ := exists_rat_btwn hd2
  have hd0 : (0 : ℝ) < d := dist_nonneg.trans_lt hd1
  have he0 : (0 : ℝ) < e := hd0.trans he1
  have hwD : w i ∈ ball (ratC c) (d : ℝ) := mem_ball.2 ((hmax (mem_insert _ _)).trans_lt hd1)
  have hPr : Pr (dw c d (w i)) (dw c e (w i)) := pr_dw hwD he1
  have hEV : insideCompactly (dw c e (w i)) (around (ballWin (ratC c) ρ) (w i)) := inside_dw he0 (by linarith)
  have hDV : insideCompactly (dw c d (w i)) (around (ballWin (ratC c) ρ) (w i)) := inside_dw hd0 (by linarith)
  have h0D : (0 : ℂ) ∈ points (dw c d (w i)) := hPr.1
  -- the exit curve of the helper from the smaller disc
  set e1 := Ray.stop (around (ballWin (ratC c) ρ) (w i)) (dw c d (w i)) y.1 with he1def
  obtain ⟨M, hM⟩ := N25_1Fin.exists_level hrg.ex hDV
  have hadm := hrg.adm_stop h0D hDV
  have hstop : e1 = (y.1 M).exitRay (dw c d (w i)) := hrg.stop_eq h0D hDV (subset_closure.trans hM)
  have hNl := (hrg.adm M).leaves
  have hNout : (y.1 M).η ((y.1 M).exitTime (exhauster (around (ballWin (ratC c) ρ) (w i)) M)) ∉ points (dw c d (w i)) :=
    fun h1 => hNl.1 (hM (subset_closure h1))
  have hNW : Leaves (dw c d (w i)) (y.1 M) :=
    leaves_of h0D (hrg.adm M).tendsto (hrg.adm M).continuous_η ⟨_, hNout⟩
  set T := (y.1 M).exitTime (dw c d (w i)) with hT
  have hTe : T ≤ Ray.endTime (around (ballWin (ratC c) ρ) (w i)) y.1 M := exitTime_le h0D (hrg.adm M).tendsto hNout
  have hT1 : e1.exitTime (dw c d (w i)) = T := by
    rw [hstop]
    exact N22_1Fin.exitTime_congr (SamePast.absolute (y.1 M) _) hNW le_rfl
  have heη : ∀ q ≤ T, e1.η q = N25_6Fin.posAt (around (ballWin (ratC c) ρ) (w i)) y.1 q := fun q hq => by
    rw [(hfi.walks.read (hq.trans hTe)).2, hstop]
    show (y.1 M).η (min T q) = _
    rw [min_eq_right hq]
  have hTI : Iic T ⊆ cr.I := fun q hq => ⟨M, (show q ≤ T from hq).trans hTe⟩
  have hvT : v < T := by
    by_contra hcon
    have h1 : cr.pos T ∈ cr.earlier v := subset_closure ⟨T, ⟨hTI (mem_Iic.2 le_rfl), not_lt.1 hcon⟩, rfl⟩
    have h2 : cr.pos T ∈ ball (ratC c) (d : ℝ) :=
      mem_ball.2 ((hmax (mem_insert_of_mem _ h1)).trans_lt hd1)
    rw [hcpos T (hTI (mem_Iic.2 le_rfl)), (hfi.walks.read hTe).2] at h2
    refine hNW.1 (N25_1Fin.mem_around.2 ?_)
    rw [points_disc_win]
    exact h2
  have hde : d < e := by exact_mod_cast he1
  have heρ : e < ρ / 2 := by
    have : (e : ℝ) < ((ρ / 2 : ℚ) : ℝ) := by push_cast; exact he2
    exact_mod_cast this
  refine ⟨d, e, r, t, by exact_mod_cast hd0, hde, heρ, hwD, hrs, hst, ?_⟩
  -- the field read on the smaller disc is the helper field
  have hEO : win (ball (ratC c) (e : ℝ)) ≤ (ballWin (ratC c) ((ρ : ℝ) / 2)) := by
    change points (win (ball (ratC c) (e : ℝ))) ⊆ points (ballWin (ratC c) ((ρ : ℝ) / 2))
    rw [hOp, points_disc_win]
    exact ball_subset_ball he2.le
  have hOhalf : points (ballWin (ratC c) ((ρ : ℝ) / 2)) ⊆ points (ballWin (ratC c) ρ) := hOV
  have hlc : ContinuousOn (discSheet 0 (ratC c) N).log (points (ballWin (ratC c) ((ρ : ℝ) / 2))) := by
    have hc0 : ratC c ≠ 0 := fun h => h0 (by rw [h]; exact mem_closedBall_self hρr.le)
    have hcρ : (ρ : ℝ) < ‖ratC c‖ := by
      have := mt mem_closedBall'.2 h0
      rw [dist_zero_right] at this
      exact not_le.1 this
    have hslit : ∀ z ∈ points (ballWin (ratC c) ((ρ : ℝ) / 2)), (z - 0) / (ratC c - 0) ∈ Complex.slitPlane := by
      intro z hz
      rw [hOp] at hz
      rw [sub_zero, sub_zero]
      refine Or.inl ?_
      have h1 : ‖z / ratC c - 1‖ < 1 := by
        rw [div_sub_one hc0, norm_div, div_lt_one (norm_pos_iff.2 hc0), ← dist_eq_norm]
        exact (mem_ball.1 hz).trans (by linarith)
      have h2 := (abs_le.1 (Complex.abs_re_le_norm (z / ratC c - 1))).1
      rw [Complex.sub_re, Complex.one_re] at h2
      linarith
    change ContinuousOn (fun z => Complex.log (ratC c - 0) + Complex.log ((z - 0) / (ratC c - 0)) +
      fullTurn * N * Complex.I) (points (ballWin (ratC c) ((ρ : ℝ) / 2)))
    refine (continuousOn_const.add ?_).add continuousOn_const
    exact ((continuousOn_id.sub continuousOn_const).div_const _).clog hslit
  have hfield' : moveField (ballWin (ratC c) ((ρ : ℝ) / 2)) (-(w i)) (-((m : ℝ) * (planeSeed p).r)) y.2 =
      (discSheet 0 (ratC c) N).field (ballWin (ratC c) ((ρ : ℝ) / 2)) (planeSeed p) h := by
    have hσ : (planeSeed p).σ ≠ 0 := σ_ne hs hk
    have e6 : -(0 + (m : ℝ) * (planeSeed p).r / (planeSeed p).σ) * chi (planeSeed p).q =
        -((m : ℝ) * (planeSeed p).r) := by
      change -(0 + (m : ℝ) * (planeSeed p).r / (planeSeed p).σ) * (planeSeed p).σ = _
      rw [zero_add, neg_mul, div_mul_cancel₀ _ hσ]
    rw [← e6]
    exact hfield
  have hmv := move_cfield p hOV hEO (w i) (discSheet 0 (ratC c) N) hlc m h y.2 hfield'
  have hrd : rd hq hG (w i) (ratC c) d e
      (cfield p (discSheet 0 (ratC c) N).log m h (win (ball (ratC c) (e : ℝ)))) =
      (e1.exitPath (dw c d (w i))).map (translate (w i)) := by
    unfold rd
    rw [hmv]
    exact congrArg (fun c' : Curve => c'.map (translate (w i))) (hread (c, d, e) hPr hEV)
  have hec : Continuous e1.η := hadm.continuous_η
  have hpiece : (Curve.ofFun fun z => pt (η (r + (t - r) * z))) =
      (Curve.ofFun fun z => pt (e1.η (u + (v - u) * z))).map (translate (w i)) := by
    have hcont : Continuous fun z => pt (e1.η (u + (v - u) * z)) :=
      OnePoint.continuous_coe.comp (hec.comp (by fun_prop))
    rw [IGBlueprint.Lib.N5_2.map_ofFun hcont.continuousOn (IGBlueprint.Lib.N5_2.continuous_translate _)]
    have h1 := hag.1
    unfold Passage.piece at h1
    rw [hpos] at h1
    refine h1.trans (IGBlueprint.Lib.N5_2.ofFun_congr fun z hz => ?_)
    have h2 : u + (v - u) * z ≤ T := by
      have := mul_le_mul_of_nonneg_left hz.2 (sub_pos.2 hfr.1).le
      linarith
    change pt (cr.pos (u + (v - u) * z)) = pt (e1.η (u + (v - u) * z) + w i)
    rw [hcpos _ (hTI (mem_Iic.2 h2)), heη _ h2]
  rw [hrd, hpiece]
  refine IGBlueprint.Lib.N60_1Fin.subarc_map ?_ (IGBlueprint.Lib.N5_2.continuous_translate _).continuousOn
  exact arc_subarc_prefix hadm.tendsto hec hfr.1 (hvT.le.trans_eq hT1.symm)

/-- At the visits of a time at which the plane line is fresh everywhere there is a short ordinary helper. -/
theorem helper_fresh (p : PairParameters) (w : ℕ → ℂ) (hp : p.good) (hG : PlaneGraph (sd p.q))
    (S : PlaneField → Ray)
    (hS : RaySample (.plane (planeSeed p).r) (planeSeed p) (plaw (planeSeed p)) 0 0 id S)
    (hz : denseList (⊤ : Window) w) (c : ℚ × ℚ) (ρ : ℚ) (N m : ℤ) (hρ0 : 0 < ρ)
    (h0 : (0 : ℂ) ∉ closedBall (ratC c) (ρ : ℝ)) :
    ∀ᵐ h ∂plaw (planeSeed p), ∀ s,
      (∀ t, (Passage.fromRay ⊤ 0 (S h) (planeSeed p) 0 m).fresh t) →
      (discSheet 0 (ratC c) N).marked ⊤ (S h) s m →
      (Passage.fromRay ⊤ 0 (S h) (planeSeed p) 0 m).pos s ∈ ball (ratC c) ((ρ : ℝ) / 4) →
      ∃ n, HelperIn (U := (⊤ : Window)) h (S h) (planeSeed p) 0 s m (mb (q := p.q) ⟨hp.1.1, hp.1.2⟩ hG)
        (ballWin (ratC c) ρ) (ballWin (ratC c) ((ρ : ℝ) / 2)) (discSheet 0 (ratC c) N) (w n) := by
  have hq : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have hs : (planeSeed p).good := planeSeed_good hp
  have hk : (planeSeed p).q < 4 := hp.1.2
  have := isProb_plaw hs
  have hr := N21_2.seed_r_pos hs
  have hρr : (0 : ℝ) < ρ := by exact_mod_cast hρ0
  set V : Window := ballWin (ratC c) ρ with hVd
  set O : Window := ballWin (ratC c) ((ρ : ℝ) / 2) with hOd
  set l : Sheet := discSheet 0 (ratC c) N with hld
  set β : ℝ := 0 + (m : ℝ) * (planeSeed p).r / (planeSeed p).σ with hβ
  obtain ⟨g1, g2, g3⟩ := N28_2Fin.disc_facts (q := ratC c) hρr
  have hOV : insideCompactly O V := N28_2Fin.inside_disc (by linarith)
  have hOV' : O ≤ V := fun v hv => hOV.2 (subset_closure hv)
  have hOne : (points O).Nonempty := (N28_2Fin.disc_facts (q := ratC c) (half_pos hρr)).1.1
  have hVU : V ≤ (⊤ : Window) := le_top
  have hlV : l.over V :=
    N28_2Fin.discSheet_over hρr (fun h => h0 (ball_subset_closedBall h)) N
  obtain ⟨z, hz', hzz⟩ := N28_2Fin.exists_seeds hz hVU g1.1
  have hfit : (Background.plane (planeSeed p).r).fits (planeSeed p) :=
    ⟨Or.inr ⟨rfl, rfl, hr⟩, isConnected_univ, fun _ => rfl⟩
  have hlaw : HasLawOn (plaw (planeSeed p)) (id : PlaneField → Fld (Background.plane (planeSeed p).r).U)
      (Background.plane (planeSeed p).r).law := ⟨aemeasurable_id, Measure.map_id⟩
  have hOS : OnSheet (plaw (planeSeed p)) p.q (Background.plane (planeSeed p).r) (planeSeed p) 0 id S V l :=
    ⟨hs, rfl, hfit, hlaw, hS, hVU, hlV⟩
  have hFA : AEMeasurable (fun h : PlaneField => l.field O (planeSeed p) h) (plaw (planeSeed p)) :=
    ((N25_2.measurable_add_fld _).comp
      (N25_2.measurable_restrictField (U := (⊤ : Window)) (hOV'.trans hVU))).aemeasurable
  have acA := N28_2Fin.field_ac hs hfit hlaw g1 hVU hOne hOV.1 hOV.2 hlV
  obtain ⟨Λ, J, hΛ, -, -, -, j3, j4, κ, hκ, F', hF', k1, k2, k3⟩ :=
    IGBlueprint.Lib.N27_5Fin.exists_cast hq g1 g2 g3 hOV' (z := z) (fun i => hz'.1 (mem_range_self _))
      (fun _ => β) hFA acA
  have hPΛ : IsProbabilityMeasure Λ := hΛ.2.2.1
  have hlawF : Λ.map Prod.fst = gffLaw V 0 := hΛ.2.2.2.1.2.trans (ite_eq_right g2)
  have hR : Measurable fun e : Std V => restrictField O e.1 :=
    (N25_2.measurable_restrictField hOV').comp measurable_fst
  have eR : Λ.map (fun e : Std V => restrictField O e.1) = (gffLaw V 0).map (restrictField O) := by
    rw [← hlawF, Measure.map_map (N25_2.measurable_restrictField hOV') measurable_fst]; rfl
  have hread : ∀ᵐ h ∂plaw (planeSeed p), ∀ᵐ e ∂κ (l.field O (planeSeed p) h),
      restrictField O e.1 = l.field O (planeSeed p) h := by
    have h1 : ∀ᵐ e ∂plaw (planeSeed p) ⊗ₘ κ.comap F' hF',
        restrictField O e.2.1 = l.field O (planeSeed p) e.1 := by
      rw [← k3]; exact j3
    filter_upwards [Measure.ae_ae_of_ae_compProd h1, k2] with h hh hh'
    rw [Kernel.comap_apply, ← hh'] at hh
    exact hh
  have htyp : ∀ᵐ e ∂Λ, ∀ i, (raysOf e i, moveField (around V (z i)) (z i) (β * chi p.q) e.1) ∈
      mb hq hG V (z i) β := by
    refine ae_all_iff.2 fun i => ?_
    obtain ⟨-, -, h1⟩ := hΛ.2.2.2.2.1 i
    have h2 : HasLawOn Λ (fun e : Std V => (raysOf e i, moveField (around V (z i)) (z i) (β * chi p.q) e.1))
        (maximal (sd p.q) (around V (z i)) fun v => (0 : ℂ → ℝ) (v + z i) + β * chi p.q) := by
      have h4 := h1
      dsimp only at h4
      rw [ite_eq_right (show (Background.proper V 0).U ≠ ⊤ from g2)] at h4
      exact h4
    have e0 : (fun v : ℂ => (0 : ℂ → ℝ) (v + z i) + β * chi p.q) = fun _ => β * chi p.q := by
      funext v; exact zero_add _
    rw [e0] at h2
    have h3 := typical_mb hq hG V (z i) β (hz'.1 (mem_range_self _)) g1 g3
    rw [← h2.2] at h3
    exact ae_of_ae_map h2.1 h3
  have hfine := N27_5Fin.ae_fine_all hΛ
  have hall := ae_of_all (plaw (planeSeed p)) fun _ : PlaneField => trivial
  have hallA := N27_5Fin.ae_fiber hFA hR (by rw [eR]; exact acA) k1 (htyp.and hfine)
  have hcon : N27_5Fin.ConicHelp p.q :=
    N27_5Fin.conicHelp_of (N27_5FinHR.heightRead hq) (N27_5Fin.conicPath_of (N27_5Closed.conicPathG hq))
  have hangle : -(0 : ℝ) * (planeSeed p).σ - m * (planeSeed p).r = -β * chi p.q := by
    have hσ : (planeSeed p).σ ≠ 0 := N28_2Fin.σ_ne hs hk
    change _ = -β * (planeSeed p).σ
    rw [hβ, zero_add, neg_mul (((m : ℝ) * (planeSeed p).r) / (planeSeed p).σ), div_mul_cancel₀ _ hσ]
    ring
  have cA := hcon (plaw (planeSeed p)) (Background.plane (planeSeed p).r) (planeSeed p) 0 id S l (ratC c) ρ Λ z
    (fun _ => β) κ inferInstance hρr hOS hΛ hκ k1 (fun i => i) β m (fun _ _ h => h) (fun _ => rfl) hz' hangle
  have hfa := N28_2Fin.ae_fine @N22_1Fin.n22_1_of @N23_1Fin.n23_1 hs hk hfit hS
  filter_upwards [hread, hallA, cA, hfa] with h x1 x2 x3 x4
  intro s hfr hm hpos
  set a := Passage.fromRay (⊤ : Window) 0 (S h) (planeSeed p) 0 m with ha
  obtain ⟨e, y1, ⟨y2, y3⟩, y4⟩ := (x1.and (x2.and x3)).exists
  have pa : N28_2Fin.IsPath a := x4.isPath
  obtain ⟨α, β', hα, hβ', i1, i2⟩ := N27_5Fin.exists_stay (hfr s) isOpen_ball hpos
  have hquarter : ball (ratC c) ((ρ : ℝ) / 4) ⊆ points O := by
    rw [hOd, N28_2Fin.points_ball]; exact ball_subset_ball (by linarith)
  have hmA : ∀ s' ∈ Icc α β', l.marked (⊤ : Window) (S h) s' m := fun s' hs' =>
    x4.marked_persist (p := planeSeed p) (θ := 0) (N28_2Fin.over_mono hOV' hlV) isPreconnected_Icc i1
      (fun r hr => hquarter (i2 ⟨r, hr, rfl⟩)) ⟨hα.le, hβ'.le⟩ hs' hm
  have hHelp := y4 α β' (hα.trans hβ') i1
    (i2.trans (by rw [show ball (ratC c) ((ρ : ℝ) / 2) = points O from (N28_2Fin.points_ball _ _).symm]
                  exact hquarter)) hmA
  set r : ℝ := α + (s - α) / 3 with hr'
  set u : ℝ := α + 2 * (s - α) / 3 with hu'
  set v : ℝ := (s + β') / 2 with hv'
  have hαr : α < r := by rw [hr']; linarith
  have hru : r < u := by rw [hr', hu']; linarith
  have hus : u < s := by rw [hu']; linarith
  have hsv : s < v := by rw [hv']; linarith
  have hvβ : v < β' := by rw [hv']; linarith
  have hsub : Icc r v ⊆ Icc α β' := Icc_subset_Icc hαr.le hvβ.le
  have hfresh : a.freshInterval r v :=
    ⟨hru.trans (hus.trans hsv), hsub.trans i1, fun t _ => hfr t⟩
  have hO : ball (ratC c) ((ρ : ℝ) / 4) ∈ 𝓝 (a.pos r) :=
    isOpen_ball.mem_nhds (i2 ⟨r, hsub ⟨le_rfl, (hru.trans (hus.trans hsv)).le⟩, rfl⟩)
  obtain ⟨i, s1, hs1, σ, T, -, hear, hfc, -⟩ := hHelp r u v hαr hvβ hru (hus.trans hsv) hfresh _ hO
  have hs1s : s1 < s := hs1.2.trans hus
  have hs1v : s1 < v := hs1s.trans hsv
  have pc : N28_2Fin.IsPath (N27_5Fin.psg V z (fun _ => β) p.q (raysOf e) i) := (y3 i).isPath
  set cr := Passage.ray V (z i) (raysOf e i) (planeSeed p).q β with hcr
  have hsub1 : Icc s1 v ⊆ Icc α β' := Icc_subset_Icc (hαr.trans hs1.1).le hvβ.le
  have hfr' : cr.freshInterval (σ s1) (σ v) := hfc
  have h1I : σ s1 ∈ cr.I := hfr'.2.1 ⟨le_rfl, hfr'.1.le⟩
  have h2I : σ v ∈ cr.I := hfr'.2.1 ⟨hfr'.1.le, le_rfl⟩
  have hear1 : cr.earlier (σ s1) ⊆ ball (ratC c) ((ρ : ℝ) / 4) := hear
  have hzO : z i ∈ points O := hquarter (hear1 ((y3 i).seed_mem h1I))
  have hearv : cr.earlier (σ v) ⊆ points O := by
    have pcr : N28_2Fin.IsPath cr := pc
    rw [N27_5FinHR.earlier_split pcr h1I h2I hfr'.1.le]
    refine union_subset (hear1.trans hquarter) ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc hs1v.le T.cont hy
    have h3 : cr.pos (σ x) = a.pos x := T.pos x hx
    rw [h3]
    exact hquarter (i2 ⟨x, hsub1 hx, rfl⟩)
  have hfield : moveField O (-(z i)) (-β * chi p.q) (moveField (around V (z i)) (z i) (β * chi p.q) e.1) =
      l.field O (planeSeed p) h := by
    rw [neg_mul, N28_2Fin.move_back hOV']
    exact y1
  have hag : a.agreesOn cr p.q s1 v (σ s1) (σ v) :=
    N28_2Fin.agreesOn_of_track pa pc hs1v (hsub1.trans i1) T hfr'
  have key : HelperIn (U := (⊤ : Window)) h (S h) (planeSeed p) 0 s m (mb hq hG) V O l (z i) :=
    ⟨hzO, _, y2 i, hfield, s1, v, σ s1, σ v, hs1s, hsv, hsub1.trans i1, hfr', hearv, hag⟩
  obtain ⟨n, hn⟩ := hzz i
  exact ⟨n, hn ▸ key⟩

/-- **The plane line runs along short ordinary rays at every visit**, -/
theorem partMerge_all (p : PairParameters) (w : ℕ → ℂ) (hp : p.good) (hG : PlaneGraph (sd p.q))
    (hw : DenseRange w) : PartMerge p w ⟨hp.1.1, hp.1.2⟩ hG := by
  have hq : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have hs : (planeSeed p).good := planeSeed_good hp
  have hk : (planeSeed p).q < 4 := hp.1.2
  have hFex : ∃ F, PlaneVersion (planeSeed p) F := by
    obtain ⟨α, hα, hpe⟩ := IGBlueprint.Lib.N29_1.seed_eq_flow hs
    have h := (IGBlueprint.Lib.N28_4Fin.n28_3_of (@N27_5Closed.n27_5) (@IGBlueprint.Lib.N28_2Proof.n28_2)
      (planeSeed p).q α (planeSeed p).b ⟨hs.1, hk⟩ hα).2.2.2.1
    rw [← hpe] at h
    exact h
  obtain ⟨F, hF⟩ := hFex
  obtain ⟨S, -, hS, hSeq⟩ := exists_sample hs hF 0 0
  have := isProb_plaw hs
  have hr := N21_2.seed_r_pos hs
  have hlaw : (entrance (planeSeed p)).map (fun x => x.2.rep) = plaw (planeSeed p) := by
    rw [show (fun x : PlanePair (planeSeed p) => x.2.rep) = ModField.rep ∘ Prod.snd from rfl,
      ← Measure.map_map (N21_2.measurable_rep hr) measurable_snd, N22_1Fin.entrance_snd hs, plaw,
      IGBlueprint.Lib.N28_3.plane_background_law hs]
  have hm : AEMeasurable (fun x : PlanePair (planeSeed p) => x.2.rep) (entrance (planeSeed p)) :=
    ((N21_2.measurable_rep hr).comp measurable_snd).aemeasurable
  have hz : denseList (⊤ : Window) w := by
    refine ⟨fun _ _ => trivial, fun z _ => ?_⟩
    exact hw z
  have hPe : Persistence p.q := IGBlueprint.Lib.N28_2Closing.persistence_open hq
    (IGBlueprint.Lib.N28_2Proof.cone_land hq) (IGBlueprint.Lib.N28_2P9.gate_ahead hq)
  have hfit : (Background.plane (planeSeed p).r).fits (planeSeed p) :=
    ⟨Or.inr ⟨rfl, rfl, hr⟩, isConnected_univ, fun _ => rfl⟩
  have key : ∀ᵐ h ∂plaw (planeSeed p), ∀ i : (ℚ × ℚ) × ℚ × ℤ × ℤ, 0 < i.2.1 →
      (0 : ℂ) ∉ closedBall (ratC i.1) (i.2.1 : ℝ) → ∀ s ∈ N25_6Fin.Alive (around ⊤ 0) (S h),
        (avoid p.q ≤ p.ρ → ∀ t, (Passage.fromRay ⊤ 0 (S h) (planeSeed p) 0 i.2.2.2).fresh t) →
        (discSheet 0 (ratC i.1) i.2.2.1).marked ⊤ (S h) s i.2.2.2 →
        (Passage.fromRay ⊤ 0 (S h) (planeSeed p) 0 i.2.2.2).pos s ∈ ball (ratC i.1) ((i.2.1 : ℝ) / 4) →
        ∃ n, HelperIn h (S h) (planeSeed p) 0 s i.2.2.2 (mb hq hG) (ballWin (ratC i.1) i.2.1)
          (ballWin (ratC i.1) ((i.2.1 : ℝ) / 2)) (discSheet 0 (ratC i.1) i.2.2.1) (w n) := by
    rw [ae_all_iff]
    rintro ⟨c, ρ, N, m⟩
    by_cases h : 0 < ρ ∧ (0 : ℂ) ∉ closedBall (ratC c) (ρ : ℝ)
    swap
    · exact ae_of_all _ fun _ h1 h2 => absurd ⟨h1, h2⟩ h
    have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast h.1
    rcases le_or_gt (avoid p.q) p.ρ with hav | hρ
    · filter_upwards [helper_fresh p w hp hG S hS hz c ρ N m h.1 h.2] with f hf _ _ s _ h3 h4 h5
      exact hf s (h3 hav) h4 h5
    have h1 := local_reps @N22_1Fin.n22_1_of @N23_1Fin.n23_1 (@N27_5Closed.n27_5) hs hk hρ hPe
      (N27_5Cnl.conicalHelpers hq) (b := Background.plane (planeSeed p).r) hfit
      (P := plaw (planeSeed p)) (θ := 0) (h := id) (γ := S) ⟨aemeasurable_id, Measure.map_id⟩ hS hz
      (typical_mb hq hG) (q := ratC c) (ρ := (ρ : ℝ)) hρ0 (fun _ _ => trivial)
      (fun h0 => h.2 (ball_subset_closedBall h0)) N m
    exact h1.mono fun _ h2 _ _ s hs' _ => h2 s hs'
  rw [← hlaw] at key hSeq
  have hinj : ∀ᵐ x ∂entrance (planeSeed p), avoid p.q ≤ p.ρ → Function.Injective x.1.η := by
    by_cases hav : avoid p.q ≤ p.ρ
    swap
    · exact ae_of_all _ fun _ h => absurd h hav
    have h1 := N23_1.ae_simple_lift_of_avoid hs hk (show avoid (planeSeed p).q ≤ (planeSeed p).ρ from hav)
    rw [← N24_5.Closed.map_fst_entrance hs] at h1
    exact (ae_of_ae_map measurable_fst.aemeasurable h1).mono fun y hy _ => hy.2.1
  unfold PartMerge
  filter_upwards [ae_of_ae_map hm key, ae_of_ae_map hm hSeq, hF.2, ae_nice hs hk, hinj] with x x1 x2 x3 x4 x5
  intro j0 hj0 c ρ N m hρ0 h0 s hmk hball
  have hSx : S x.2.rep = (x.1.addIndex j0).sequence := by
    have h1 : nf (planeSeed p).r 0 (0 * (planeSeed p).σ) x.2.rep = x.2 := by
      rw [zero_mul]
      change reduceField (planeSeed p).r (moveField ⊤ 0 0 x.2.rep) = x.2
      rw [moveField_zero_zero]
      obtain ⟨φ, hφ⟩ := IGBlueprint.Lib.N21_2Fin.exists_mass_one (V := (⊤ : Window)) ⟨0, trivial⟩
      exact (IGBlueprint.Lib.N21_2.rep_spec_window hr hφ x.2).1
    have h2 := x2 j0
    rw [h1, x3, zero_mul, moveField_zero_zero] at h2
    exact h2 hj0
  have hA : s ∈ N25_6Fin.Alive (around ⊤ 0) (S x.2.rep) := by
    rw [hSx, x4.alive]
    trivial
  have hpos : (Passage.fromRay ⊤ 0 (S x.2.rep) (planeSeed p) 0 m).pos = x.1.η := by
    funext t
    rw [hSx, x4.pos_eq]
    exact add_zero _
  have hfresh : avoid p.q ≤ p.ρ → ∀ t, (Passage.fromRay ⊤ 0 (S x.2.rep) (planeSeed p) 0 m).fresh t := by
    intro hav t
    rw [hSx, x4.fresh_iff]
    refine fr_of_ridge (x4.ridge 0) (x4.ne_seed t) fun r hr he => ?_
    exact hr.ne (x5 hav (add_right_cancel (show _ + (0 : ℂ) = _ + 0 from he)))
  have h1 : ∃ n, HelperIn (U := (⊤ : Window)) x.2.rep (S x.2.rep) (planeSeed p) 0 s m (mb hq hG) (ballWin (ratC c) ρ)
      (ballWin (ratC c) ((ρ : ℝ) / 2)) (discSheet 0 (ratC c) N) (w n) :=
    x1 (c, ρ, N, m) hρ0 h0 s hA hfresh (by rw [hSx]; exact hmk) (by rw [hpos]; exact hball)
  obtain ⟨i, hi⟩ := h1
  exact ⟨i, merge_of_helper p w hp hG x.1.η (S x.2.rep) m hpos x.2.rep c ρ N hρ0 h0 s i hi⟩

end

end IGBlueprint.QLines
end

section
/-!
# The ray of the rescaled field is the rescaled plane line

`partDisk_all`: `PartDisk` for every good set of parameters. The ray of a disc field is read from the field modulo
constants by the map which reads the plane line; this map commutes with dilations; both facts pass to the field of
the plane line on a disc, whose law is absolutely continuous.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal Real Classical
open LQGMetric InteractingSLE.GFF

namespace IGBlueprint.QLines

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1RadialRay IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N79_1Plane IGBlueprint.Lib.N79_1Angle

noncomputable section

/-- Adding a multiple of the period does not change the class of a field. -/
theorem reduce_shift_mul {V : Window} (r : ℝ) (v : Fld V) (j : ℤ) :
    reduceField r (shift v (j * r)) = reduceField r v :=
  (Quot.sound ⟨j, rfl⟩).symm

/-- A pullback respects classes modulo the period. -/
theorem reduce_pull_congr {U V : Window} {r : ℝ} (hr : 0 < r) (hUne : (points U).Nonempty) {φ : ℂ → ℂ} {β : ℂ → ℝ}
    (hd : DifferentiableOn ℂ φ (points V)) (hi : InjOn φ (points V)) (hm : MapsTo φ (points V) (points U))
    (hb : ContinuousOn β (points V)) {f g : Fld U} (h : reduceField r f = reduceField r g) :
    reduceField r (pullAdd V φ β f) = reduceField r (pullAdd V φ β g) := by
  have : Fact (points U).Nonempty := ⟨hUne⟩
  obtain ⟨j, hj⟩ := N21_2Fin.reduce_eq_iff.1 h
  rw [hj, N21_2.pullAdd_shift_window hd hi hm hb, reduce_shift_mul]

/-- The reading of a disc ray depends on the field only modulo constants. -/
theorem read_congr {q : ℝ} (hq : flowing q) (hG : PlaneGraph (sd q)) (c : ℝ) (a z : ℂ) (d e : ℝ)
    (hne : (points (win (ball a e))).Nonempty) {v1 v2 : Fld (win (ball a e))}
    (h : reduceField (sd q).r v1 = reduceField (sd q).r v2) :
    N79_1Angle.read hq hG c a z d e v1 = N79_1Angle.read hq hG c a z d e v2 := by
  have : Fact (points (win (ball a e))).Nonempty := ⟨hne⟩
  obtain ⟨j, hj⟩ := N21_2Fin.reduce_eq_iff.1 h
  have h2 : reduceField (sd q).r (moveField (around (win (ball a e)) z) z c (restrictField (win (ball a e)) v2)) =
      reduceField (sd q).r (moveField (around (win (ball a e)) z) z c (restrictField (win (ball a e)) v1)) := by
    rw [N21_2.restrictField_self, N21_2.restrictField_self, hj]
    have h3 : moveField (around (win (ball a e)) z) z c (shift v1 (j * (sd q).r)) =
        shift (moveField (around (win (ball a e)) z) z c v1) (j * (sd q).r) := by
      unfold moveField
      exact N21_2.pullAdd_shift_window (by fun_prop) (add_left_injective z).injOn (mapsTo_around a z e)
        continuousOn_const v1 _
    rw [h3, reduce_shift_mul]
  unfold N79_1Angle.read
  rw [h2]

/-- A dilated line, stopped on leaving the dilated window, is the dilation of the stopped line. -/
theorem seen_dil {e e2 : PlaneRay} {z z' : ℂ} {R : ℝ} (hR : 0 < R) (he : Nice e)
    (h : ∀ t, (R : ℂ) * pos e2 z' t = pos e z (t + Real.log R)) (hz : (R : ℂ) * z' = z)
    {V V' : Window} (hV : ∀ u, u ∈ points V' ↔ (R : ℂ) * u ∈ points V) (h0 : (0 : ℂ) ∈ points V)
    (hb : Bornology.IsBounded (points V)) :
    seen e2 z' (e2.exitTime V') = (seen e z (e.exitTime V)).map (dilation R⁻¹) := by
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  have hη : ∀ t, e2.η t = ((R⁻¹ : ℝ) : ℂ) * e.η (t + Real.log R) := by
    intro t
    have h1 := h t
    simp only [pos] at h1
    rw [mul_add, hz] at h1
    rw [Complex.ofReal_inv, eq_inv_mul_iff_mul_eq₀ hRc]
    exact add_right_cancel h1
  have hridge := he.ridge 0
  have hpos : pos e 0 = e.η := funext fun t => add_zero _
  have hbot : Tendsto e.η atBot (𝓝 0) := hpos ▸ hridge.bot
  have htop : Tendsto e.η atTop (Bornology.cobounded ℂ) := hpos ▸ hridge.top
  have hcont : Continuous e.η := hpos ▸ hridge.cont
  set S : Set ℝ := {s | e.η s ∉ points V} with hS
  have hne : S.Nonempty := by
    have h1 : ∀ᶠ t in atTop, e.η t ∈ (points V)ᶜ := htop.eventually hb
    exact h1.exists
  have hbdd : BddBelow S := by
    have h1 : ∀ᶠ t in atBot, e.η t ∈ points V := hbot.eventually (V.isOpen.mem_nhds h0)
    obtain ⟨a, ha⟩ := eventually_atBot.1 h1
    refine ⟨a, fun s hs => ?_⟩
    by_contra hlt
    exact hs (ha s (not_le.1 hlt).le)
  have hexit : e2.exitTime V' = e.exitTime V - Real.log R := by
    have h1 : {s | e2.η s ∉ points V'} = OrderIso.subRight (Real.log R) '' S := by
      ext s
      have h2 : e2.η s ∈ points V' ↔ e.η (s + Real.log R) ∈ points V := by
        rw [hV, hη, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hR.ne', Complex.ofReal_one, one_mul]
      constructor
      · intro hs
        exact ⟨s + Real.log R, fun h3 => hs (h2.2 h3), by simp⟩
      · rintro ⟨t, ht, rfl⟩ h3
        apply ht
        have h4 := h2.1 h3
        simpa using h4
    unfold PlaneRay.exitTime
    rw [h1, ← (OrderIso.subRight (Real.log R)).map_csInf' hne hbdd]
    rfl
  set G : ℝ → ℂ := fun t => if t ≤ 0 then 0 else e.η (e.exitTime V + Real.log t) with hGd
  have hG : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro t
    rcases lt_trichotomy t 0 with ht | ht | ht
    · have : G =ᶠ[𝓝 t] fun _ => (0 : ℂ) := by
        filter_upwards [Iio_mem_nhds ht] with s hs
        simp only [hGd, if_pos (le_of_lt (mem_Iio.1 hs))]
      exact continuousAt_const.congr this.symm
    · subst ht
      have h0' : G 0 = 0 := by simp only [hGd, if_pos le_rfl]
      rw [ContinuousAt, h0', ← nhdsLE_sup_nhdsGT (0 : ℝ), tendsto_sup]
      constructor
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp only [hGd, if_pos (mem_Iic.1 hs)]
      · have h1 : Tendsto (fun s : ℝ => e.exitTime V + Real.log s) (𝓝[>] 0) atBot :=
          tendsto_atBot_add_const_left _ _ Real.tendsto_log_nhdsGT_zero
        refine (hbot.comp h1).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp only [hGd, if_neg (not_le.2 (mem_Ioi.1 hs)), Function.comp_apply]
    · have : G =ᶠ[𝓝 t] fun s => e.η (e.exitTime V + Real.log s) := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        simp only [hGd, if_neg (not_le.2 (mem_Ioi.1 hs))]
      refine ContinuousAt.congr ?_ this.symm
      exact hcont.continuousAt.comp (continuousAt_const.add (Real.continuousAt_log ht.ne'))
  have hptc : Continuous (fun w : ℂ => pt w) := OnePoint.continuous_coe
  have h1 : e.prefixTo (e.exitTime V) = Curve.ofFun (fun t => pt (G t)) := by
    unfold PlaneRay.prefixTo
    congr 1
    funext t
    simp only [hGd]
    split_ifs <;> rfl
  have h2 : e2.prefixTo (e2.exitTime V') = Curve.ofFun (fun t => pt (((R⁻¹ : ℝ) : ℂ) * G t)) := by
    unfold PlaneRay.prefixTo
    congr 1
    funext t
    simp only [hGd]
    split_ifs
    · rw [mul_zero]
    · rw [hη, hexit]
      congr 3
      ring
  have hc1 : Continuous (fun t => pt (G t)) := hptc.comp hG
  have hc2 : Continuous (fun t => pt (((R⁻¹ : ℝ) : ℂ) * G t)) := hptc.comp (continuous_const.mul hG)
  unfold seen
  rw [h1, h2, N5_2.map_ofFun hc2.continuousOn (N5_2.continuous_translate z'),
    N5_2.map_ofFun hc1.continuousOn (N5_2.continuous_translate z),
    N5_2.map_ofFun ((N5_2.continuous_translate z).comp hc1).continuousOn
      (N17_2Rev.continuous_dilation (inv_pos.2 hR))]
  congr 1
  funext t
  show pt (((R⁻¹ : ℝ) : ℂ) * G t + z') = pt (((R⁻¹ : ℝ) : ℂ) * (G t + z))
  congr 1
  rw [mul_add, ← hz, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hR.ne', Complex.ofReal_one, one_mul]

/-- The reading of the plane line commutes with dilations. -/
theorem ae_read_dil {q : ℝ} (hq : flowing q) (hG : PlaneGraph (sd q)) {F : WPField (sd q).r → PlaneRay}
    (hF : PlaneVersion (sd q) F) {R : ℝ} (hR : 0 < R) (c z : ℂ) (d e : ℝ) (hz : z ∈ ball c d) (hde : d < e) :
    ∀ᵐ h ∂plaw (sd q),
      N79_1Angle.read hq hG 0 (c / R) (z / R) (d / R) (e / R)
          (pullAdd (win (ball (c / R) (e / R))) (fun ζ => (R : ℂ) * ζ) (fun _ => 0)
            (code (sd q).r (win (ball c e)) h)) =
        (N79_1Angle.read hq hG 0 c z d e (code (sd q).r (win (ball c e)) h)).map (dilation R⁻¹) := by
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  have hr := r_pos hq
  have hd : 0 < d := pos_of_mem_ball hz
  have hmem : ∀ (w x : ℂ) (s : ℝ), w ∈ ball (x / R) (s / R) ↔ (R : ℂ) * w ∈ ball x s := by
    intro w x s
    rw [mem_ball_iff_norm, mem_ball_iff_norm, show (R : ℂ) * w - x = (R : ℂ) * (w - x / R) by field_simp,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, lt_div_iff₀' hR]
  have hz' : z / (R : ℂ) ∈ ball (c / R) (d / R) := by
    rw [hmem, mul_div_cancel₀ _ hRc]; exact hz
  have hXne : (points (win (ball c e))).Nonempty := by
    rw [N79_1.points_disc]; exact ⟨z, ball_subset_ball hde.le hz⟩
  have hYne : (points (win (ball (c / R) (e / R)))).Nonempty := by
    rw [N79_1.points_disc]; exact ⟨z / R, ball_subset_ball (by gcongr) hz'⟩
  have h1 := ae_read_plane hq hG hF 0 0 (zero_mul _) hz hde (X := win (ball c e)) hXne le_rfl
  have h2 := ae_read_plane hq hG hF 0 0 (zero_mul _) hz' (show d / R < e / R by gcongr)
    (X := win (ball (c / R) (e / R))) hYne le_rfl
  have h2' := (dilP_law hq (Real.log R)).quasiMeasurePreserving.ae h2
  have h3 := ln_dil hq hF 0 (Real.log R) (z / R)
  have h4 := ae_ray hq hF 0 z
  filter_upwards [h1, h2', h3, h4] with h g1 g2 g3 g4
  have hexp : (Real.exp (Real.log R) : ℂ) = R := by rw [Real.exp_log hR]
  have hzz : (R : ℂ) * (z / R) = z := mul_div_cancel₀ _ hRc
  have hφd : DifferentiableOn ℂ (fun ζ => (R : ℂ) * ζ) (points (win (ball (c / R) (e / R)))) := by fun_prop
  have hφi : InjOn (fun ζ => (R : ℂ) * ζ) (points (win (ball (c / R) (e / R)))) :=
    (mul_right_injective₀ hRc).injOn
  have hrel : reduceField (sd q).r (pullAdd (win (ball (c / R) (e / R))) (fun ζ => (R : ℂ) * ζ) (fun _ => 0)
        (code (sd q).r (win (ball c e)) h)) =
      reduceField (sd q).r (code (sd q).r (win (ball (c / R) (e / R))) (dilP q (Real.log R) h)) := by
    have hm : MapsTo (fun ζ => (R : ℂ) * ζ) (points (win (ball (c / R) (e / R)))) (points (win (ball c e))) := by
      intro w hw
      rw [N79_1.points_disc] at hw ⊢
      exact (hmem w c e).1 hw
    have htop : (points (⊤ : Window)).Nonempty := ⟨0, trivial⟩
    have : Fact (points (⊤ : Window)).Nonempty := ⟨htop⟩
    have : Fact (points (win (ball c e))).Nonempty := ⟨hXne⟩
    have : Fact (points (win (ball (c / R) (e / R)))).Nonempty := ⟨hYne⟩
    obtain ⟨φ, hφ⟩ : ∃ φ : Test (⊤ : Window), mass φ = 1 := N21_2Fin.exists_mass_one htop
    have eL : reduceField (sd q).r (pullAdd (win (ball (c / R) (e / R))) (fun ζ => (R : ℂ) * ζ) (fun _ => 0)
          (code (sd q).r (win (ball c e)) h)) =
        reduceField (sd q).r (pullAdd (win (ball (c / R) (e / R))) (fun ζ => (R : ℂ) * ζ) (fun _ => 0) h) := by
      exact (reduce_pull_congr hr hXne hφd hφi hm continuousOn_const (f := code (sd q).r (win (ball c e)) h)
        (g := restrictField (win (ball c e)) h) (N21_2Fin.reduce_rep hr _)).trans
        (congrArg _ (N27_3.pullAdd_zero_restrict hm le_top hφd hφi h))
    have eR : reduceField (sd q).r (code (sd q).r (win (ball (c / R) (e / R))) (dilP q (Real.log R) h)) =
        reduceField (sd q).r (pullAdd (win (ball (c / R) (e / R))) (fun ζ => (R : ℂ) * ζ) (fun _ => 0) h) := by
      have e0 : reduceField (sd q).r (code (sd q).r (win (ball (c / R) (e / R))) (dilP q (Real.log R) h)) =
          reduceField (sd q).r (restrictField (win (ball (c / R) (e / R))) (dilP q (Real.log R) h)) :=
        N21_2Fin.reduce_rep hr _
      have e1 : reduceField (sd q).r (restrictField (win (ball (c / R) (e / R))) (dilP q (Real.log R) h)) =
          (dil q (Real.log R) (reduceField (sd q).r h)).part (win (ball (c / R) (e / R))) := rfl
      have e2 : dil q (Real.log R) (reduceField (sd q).r h) =
          reduceField (sd q).r (pullAdd ⊤ (fun ζ => (R : ℂ) * ζ) (fun _ => 0) (reduceField (sd q).r h).rep) := by
        have hb : (fun _ : ℂ => -(sd q).b * Real.log R) = fun _ => 0 := by
          funext _
          show -(0 : ℝ) * Real.log R = 0
          rw [neg_zero, zero_mul]
        unfold dil ModField.inChart
        rw [hexp, hb]
      rw [e0, e1, e2, N21_2.part_reduce hr le_top hφ,
        N21_2.restrictField_pullAdd (U := ⊤) (V := ⊤) le_top (by fun_prop) (mul_right_injective₀ hRc).injOn
          (fun _ _ => show _ ∈ points (⊤ : Window) from trivial) continuousOn_const]
      refine reduce_pull_congr hr htop hφd hφi (fun _ _ => show _ ∈ points (⊤ : Window) from trivial)
        continuousOn_const ?_
      exact (N21_2.rep_spec_window hr hφ _).1
    rw [eL, eR]
  rw [read_congr hq hG 0 _ _ _ _ hYne hrel, g2, g1]
  refine seen_dil hR g4 (fun t => ?_) hzz (fun u => ?_) ?_ ?_
  · have := g3 t
    rwa [hexp, hzz] at this
  · rw [N79_1.around_disc, N79_1.around_disc, N79_1.points_disc, N79_1.points_disc, ← sub_div]
    exact hmem u (c - z) d
  · rw [N79_1.around_disc, N79_1.points_disc, mem_ball_iff_norm, zero_sub, norm_neg, norm_sub_rev]
    exact mem_ball_iff_norm.1 hz
  · rw [N79_1.around_disc, N79_1.points_disc]
    exact isBounded_ball

/-- The branch of the force at the origin is harmonic. -/
theorem harmonic_branch {S : Set ℂ} (hS : IsOpen S) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F S) (a b : ℝ) :
    Harmonic S (fun ζ => -a * (F ζ).im + b) := by
  intro x hx
  have ha : AnalyticAt ℂ F x := hF.analyticAt (hS.mem_nhds hx)
  have h1 := (ha.harmonicAt_im.const_smul (c := -a)).add (InnerProductSpace.harmonicAt_const b)
  exact h1

/-- A pullback sees the field only on a window which holds the image. -/
theorem pull_restrict {U V Y : Window} (hV : V ≤ U) {φ : ℂ → ℂ} {β : ℂ → ℝ}
    (hd : DifferentiableOn ℂ φ (points Y)) (hi : InjOn φ (points Y)) (hm : MapsTo φ (points Y) (points V))
    (hb : ContinuousOn β (points Y)) (h : Fld U) : pullAdd Y φ β (restrictField V h) = pullAdd Y φ β h := by
  rw [← N21_2.pullAdd_id_restrict hV]
  exact (N4_6FieldCompose.pullAdd_comp (U := U) (V := V) (W := Y) (f := id) (a := fun _ => 0) (g := φ) (b := β)
    differentiableOn_id (injOn_id _) (fun _ hv => hV hv) continuousOn_const hd hi hm hb h).trans
    (N21_2Fin.pullAdd_congr_window h (fun _ _ => rfl) (fun _ _ => zero_add _))

/-- Adding a constant to a field is shifting it. -/
theorem pull_const_shift {U : Window} (c : ℝ) (h : Fld U) :
    pullAdd U (fun z => z) (fun _ => c) h = shift h c := by
  obtain ⟨P, h1, h2, -, h4⟩ := N4_6FieldCompose.pullAdd_rule (U := U) (V := U) (f := fun z => z) (b := fun _ => c)
    differentiable_id.differentiableOn (injOn_id _) (mapsTo_id _) continuousOn_const
  refine N25_2.fld_ext fun φ => ?_
  have e : P φ = φ := by
    ext z
    by_cases hz : z ∈ points U
    · have := h4 φ z hz
      simpa using this
    · rw [image_eq_zero_of_notMem_tsupport fun ht => hz (φ.tsupport_subset ht),
        image_eq_zero_of_notMem_tsupport fun ht => hz ((P φ).tsupport_subset ht)]
  rw [h2, e, N25_2Pin.shift_apply, integral_const_mul]; rfl

/-- A bounded window admits the zero-boundary field. -/
theorem zb_of_subset_ball {V : Window} {ρ : ℝ} (hρ : 0 < ρ) (h : points V ⊆ ball (0 : ℂ) ρ) : ZBAdmissible V := by
  refine N22_1.zbAdmissible_of_disjoint_ball (c := ((ρ + 2 : ℝ) : ℂ)) one_pos (disjoint_left.2 fun y hy h5 => ?_)
  have h6 := h hy
  rw [mem_ball_zero_iff] at h6
  rw [mem_ball, dist_eq_norm] at h5
  have h8 := norm_sub_norm_le ((ρ + 2 : ℝ) : ℂ) y
  rw [norm_sub_rev ((ρ + 2 : ℝ) : ℂ), Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h8
  linarith

/-- The disk ray of the rescaled field is the rescaled exit curve of the plane field, for one branch and one choice of
all the integers. -/
theorem ae_disk_one (p : PairParameters) (hp : p.good) (hq : flowing p.q) (hG : PlaneGraph (sd p.q)) (w : ℂ)
    {R : ℝ} (hR : 0 < R) (c : ℂ) (d e ε : ℝ) (hde : d < e) (heε : e < ε) (hw : w ∈ ball c d)
    (hD : ball (c / R) (ε / R) ⊆ D) (L : ℂ → ℂ) (hL : DifferentiableOn ℂ L (ball c ε)) (s : ℝ) (j : ℤ) :
    ∀ᵐ x ∂entrance (planeSeed p), ∀ ψ : DiskField,
      restrictField (win (ball (c / R) (e / R))) ψ =
        pullAdd (win (ball (c / R) (e / R))) (fun ζ => (R : ℂ) * ζ)
          (fun ζ => -(planeSeed p).A * (L ((R : ℂ) * ζ)).im + s + j * (sd p.q).r) x.2.rep →
      N79_1RadialRay.ray p.q 0 0 (win (ball (c / R) (d / R))) (win (ball (c / R) (e / R))) (win (ball (c / R) (ε / R))) (w / R) ψ =
        (rd hq hG w c d e (pullAdd (win (ball c e)) (fun ζ => ζ)
          (fun ζ => -(planeSeed p).A * (L ζ).im + s) x.2.rep)).map (dilation R⁻¹) := by
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  have hr := r_pos hq
  have hs : (planeSeed p).good := planeSeed_good hp
  have hrp : 0 < (planeSeed p).r := N21_2.seed_r_pos hs
  have : IsProbabilityMeasure (entrance (planeSeed p)) := N24_5.Closed.isProb_entrance hs
  have hd : 0 < d := pos_of_mem_ball hw
  have he : 0 < e := hd.trans hde
  obtain ⟨f, hef, hfε⟩ := exists_between heε
  obtain ⟨g, hfg, hgε⟩ := exists_between hfε
  have hf : 0 < f := he.trans hef
  have hg : 0 < g := hf.trans hfg
  have hFex : ∃ F, PlaneVersion (sd p.q) F :=
    ⟨_, ((N28_4Fin.n28_3_of (@N27_5Closed.n27_5) (@N28_2Proof.n28_2)
      p.q 0 0 ⟨hq.1, hq.2⟩ (N79_1.flow_zero hq)).2.2.2.1).choose_spec⟩
  obtain ⟨F, hF⟩ := hFex
  set β : ℂ → ℝ := fun ζ => -(planeSeed p).A * (L ζ).im + s with hβd
  have hβh : Harmonic (ball c ε) β := harmonic_branch isOpen_ball hL _ _
  have hβc : ContinuousOn β (ball c ε) := N25_2.continuousOn_of_harmonic hβh
  have hmem : ∀ (v x : ℂ) (u : ℝ), v ∈ ball (x / R) (u / R) ↔ (R : ℂ) * v ∈ ball x u := by
    intro v x u
    rw [mem_ball_iff_norm, mem_ball_iff_norm, show (R : ℂ) * v - x = (R : ℂ) * (v - x / R) by field_simp,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, lt_div_iff₀' hR]
  have hz' : w / (R : ℂ) ∈ ball (c / R) (d / R) := by
    rw [hmem, mul_div_cancel₀ _ hRc]; exact hw
  set X : Window := win (ball c e) with hXd
  set Y : Window := win (ball (c / R) (e / R)) with hYd
  have hpX : points X = ball c e := N79_1.points_disc _ _
  have hpY : points Y = ball (c / R) (e / R) := N79_1.points_disc _ _
  have hXne : (points X).Nonempty := by rw [hpX]; exact ⟨w, ball_subset_ball hde.le hw⟩
  have hYne : (points Y).Nonempty := by rw [hpY]; exact ⟨w / R, ball_subset_ball (by gcongr) hz'⟩
  have htop : (points (⊤ : Window)).Nonempty := ⟨0, trivial⟩
  have hXε : points X ⊆ ball c ε := by rw [hpX]; exact ball_subset_ball heε.le
  have hφd : DifferentiableOn ℂ (fun ζ => (R : ℂ) * ζ) (points Y) := by fun_prop
  have hφi : InjOn (fun ζ => (R : ℂ) * ζ) (points Y) := (mul_right_injective₀ hRc).injOn
  have hφm : MapsTo (fun ζ => (R : ℂ) * ζ) (points Y) (points X) := by
    intro v hv
    rw [hpY] at hv
    rw [hpX]
    exact (hmem v c e).1 hv
  set βR : ℂ → ℝ := fun ζ => -(planeSeed p).A * (L ((R : ℂ) * ζ)).im + s + j * (sd p.q).r with hβRd
  have hLR : DifferentiableOn ℂ (fun ζ => L ((R : ℂ) * ζ)) (ball (c / R) (ε / R)) :=
    hL.comp (by fun_prop) fun v hv => (hmem v c ε).1 hv
  have hβRh : Harmonic (ball (c / R) (ε / R)) βR := by
    have h := harmonic_branch isOpen_ball hLR (planeSeed p).A (s + j * (sd p.q).r)
    have e1 : βR = fun ζ => -(planeSeed p).A * (L ((R : ℂ) * ζ)).im + (s + j * (sd p.q).r) := by
      funext ζ; rw [hβRd]; ring
    rw [e1]; exact h
  have hYε : points Y ⊆ ball (c / R) (ε / R) := by rw [hpY]; exact ball_subset_ball (by gcongr)
  have hβRc : ContinuousOn βR (points Y) := (N25_2.continuousOn_of_harmonic hβRh).mono hYε
  -- the large zero-boundary window
  set ρ : ℝ := ‖c‖ + ε + ‖c / R‖ + ε / R + 1 with hρ
  have hε : 0 < ε := he.trans heε
  have hρ0 : 0 < ρ := by positivity
  set W : Window := win (ball (0 : ℂ) ρ) with hWd
  have hpW : points W = ball (0 : ℂ) ρ := N79_1.points_disc _ _
  have h0W : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ0
  have hWpr : properData W (fun _ => 0) := N79_1.disc_properData h0W
  have hW : ZBAdmissible W := hWpr.1.2
  have hsubW : ∀ (x : ℂ) (u : ℝ), ‖x‖ + u < ρ → closedBall x u ⊆ ball (0 : ℂ) ρ := by
    intro x u h v hv
    rw [mem_closedBall, dist_eq_norm] at hv
    rw [mem_ball_zero_iff]
    have := norm_le_norm_add_norm_sub' v x
    linarith
  have hεR : 0 ≤ ε / R := by positivity
  have hρ1 : ‖c‖ + g < ρ := by
    have := norm_nonneg (c / R)
    linarith
  have hρ2 : ‖c / R‖ + ε / R < ρ := by
    have := norm_nonneg c
    linarith
  have hmW : Harmonic (points W) (0 : ℂ → ℝ) := fun _ _ => InnerProductSpace.harmonicAt_const 0
  -- a plane field seen in a bounded window is absolutely continuous for the zero-boundary field
  have hlaw : ∀ {Z : Type} [MeasurableSpace Z] (V : Window), (points V).Nonempty → IsCompact (closure (points V)) →
      closure (points V) ⊆ points W → ∀ G : Fld V → Z, Measurable G →
      (entrance (planeSeed p)).map (fun x => G (restrictField V x.2.rep)) ≪
        (gffLaw W 0).map (fun h => G (restrictField V h)) := by
    intro Z _ V hVne hVc hVW G hGm
    have hVW' : V ≤ W := fun v hv => hVW (subset_closure hv)
    have hac := plane_ac (V := V) (W := W) hrp (show Greenian W from ⟨⟨0, by rw [hpW]; exact h0W⟩, hW⟩) hVne hVc hVW
    have hR1 : Measurable (restrictField (U := W) V) := N25_2.measurable_restrictField hVW'
    have hR2 : Measurable (restrictField (U := ⊤) V) := N25_2.measurable_restrictField le_top
    have hrep : Measurable (ModField.rep (U := ⊤) (r := (planeSeed p).r)) := N21_2.measurable_rep hrp
    have e1 : (entrance (planeSeed p)).map (fun x => G (restrictField V x.2.rep)) =
        (((wpField (planeSeed p).r).map ModField.rep).map (restrictField V)).map G := by
      rw [← N24_5.Closed.map_snd_entrance hs, Measure.map_map hrep measurable_snd,
        Measure.map_map hR2 (hrep.comp measurable_snd), Measure.map_map hGm (hR2.comp (hrep.comp measurable_snd))]
      rfl
    have e2 : (gffLaw W 0).map (fun h => G (restrictField V h)) = ((gffLaw W 0).map (restrictField V)).map G := by
      rw [Measure.map_map hGm hR1]
      rfl
    rw [e1, e2]
    exact hac.map hGm
  -- windows between the two discs
  set Xf : Window := win (ball c f) with hXfd
  set Xg : Window := win (ball c g) with hXgd
  have hpXf : points Xf = ball c f := N79_1.points_disc _ _
  have hpXg : points Xg = ball c g := N79_1.points_disc _ _
  have hXXf : insideCompactly X Xf := N79_1.disc_compactly _ he hef
  have hXfXg : insideCompactly Xf Xg := N79_1.disc_compactly _ hf hfg
  have hXle : X ≤ Xg := fun v hv => hXfXg.2 (subset_closure (hXXf.2 (subset_closure hv)))
  have hXgε : points Xg ⊆ ball c ε := by rw [hpXg]; exact ball_subset_ball hgε.le
  -- the field of the plane line has an absolutely continuous class
  set T : PlaneRay × WPField (planeSeed p).r → Fld X := fun x => pullAdd X (fun ζ => ζ) β x.2.rep with hTd
  have hrep : Measurable (ModField.rep (U := ⊤) (r := (planeSeed p).r)) := N21_2.measurable_rep hrp
  have hXmp : Measurable (pullAdd (U := (⊤ : Window)) X (fun ζ => ζ) β) :=
    measurable_pull hXXf differentiableOn_id (injOn_id _) (fun _ _ => show _ ∈ points (⊤ : Window) from trivial)
      (hβc.mono hXε)
  have hTm : Measurable T := hXmp.comp (hrep.comp measurable_snd)
  have hred : Measurable fun x => reduceField (sd p.q).r (restrictField X (T x)) := by
    simp only [N21_2.restrictField_self]
    exact (N21_2Fin.measurable_reduce _).comp hTm
  have hac : (entrance (planeSeed p)).map (fun x => reduceField (sd p.q).r (restrictField X (T x))) ≪
      (wpField (sd p.q).r).map fun f => f.part X := by
    have hXg' : points Xg ⊆ points W := by
      rw [hpXg, hpW]
      exact ball_subset_closedBall.trans (hsubW c g hρ1)
    have hGm : Measurable fun v : Fld Xg => reduceField (sd p.q).r (pullAdd X (fun ζ => ζ) β v) :=
      (N21_2Fin.measurable_reduce _).comp (measurable_pull hXXf differentiableOn_id (injOn_id _)
        (fun v hv => hXfXg.2 (subset_closure hv)) (hβc.mono hXε))
    have hres : ∀ {U : Window}, Xg ≤ U → ∀ h : Fld U,
        pullAdd X (fun ζ => ζ) β (restrictField Xg h) = pullAdd X (fun ζ => ζ) β h := fun hU h =>
      pull_restrict hU differentiableOn_id (injOn_id _) (fun _ hv => hXle hv) (hβc.mono hXε) h
    have hVc : IsCompact (closure (points Xg)) := by
      rw [hpXg, closure_ball c hg.ne']; exact isCompact_closedBall _ _
    have hVW : closure (points Xg) ⊆ points W := by
      rw [hpXg, hpW, closure_ball c hg.ne']; exact hsubW c g hρ1
    have h1 := hlaw Xg (by rw [hpXg]; exact nonempty_ball.2 hg) hVc hVW
      (fun v => reduceField (sd p.q).r (pullAdd X (fun ζ => ζ) β v)) hGm
    have h2 := (red_ac (r := (sd p.q).r) (sd p.q) (good hq) rfl (N := W) (B := Xg) (X := X) (X'' := Xf)
      (m := 0) (β := β) (φ := fun ζ => ζ) hW (zb_of_subset_ball hρ0 (hpW ▸ hXg')) hmW hXXf hXfXg
      hXne differentiableOn_id (injOn_id _) (fun v hv => hXg' hv) (fun v hv => hβh v (hXgε hv))).2
    have e1 : (fun x => reduceField (sd p.q).r (restrictField X (T x))) =
        fun x => reduceField (sd p.q).r (pullAdd X (fun ζ => ζ) β (restrictField Xg x.2.rep)) := by
      funext x
      rw [N21_2.restrictField_self, hres le_top]
    have e2 : (gffLaw W 0).map (fun h => reduceField (sd p.q).r (pullAdd X (fun ζ => ζ) β (restrictField Xg h))) =
        (gffLaw W 0).map fun h => reduceField (sd p.q).r (restrictField X (pullAdd Xg (fun ζ => ζ) β h)) := by
      congr 1
      funext h
      rw [hres (fun v hv => hXg' hv), N21_2.restrictField_pullAdd (U := W) (V := Xg) (W := X) (f := fun ζ => ζ)
        (b := β) hXle differentiableOn_id (injOn_id _) (fun v hv => hXg' hv) (hβc.mono hXgε)]
    rw [e1]
    exact h1.trans (e2 ▸ h2)
  -- the reading of the plane line commutes with the dilation, for this field
  have hplane := ae_read_dil hq hG hF hR c w d e hw hde
  have htrans := ae_transfer (r := (sd p.q).r) hr (B := X) (X := X) hXne (P := entrance (planeSeed p)) (T := T)
    hred.aemeasurable (p := sd p.q) (good hq) rfl hac
    (Q := fun v => N79_1Angle.read hq hG 0 (c / R) (w / R) (d / R) (e / R)
          (pullAdd Y (fun ζ => (R : ℂ) * ζ) (fun _ => 0) v) =
        (N79_1Angle.read hq hG 0 c w d e v).map (dilation R⁻¹)) hplane
  -- the reading of the disk ray, for this field
  set Ts : PlaneRay × WPField (planeSeed p).r → Fld Y :=
    fun x => pullAdd Y (fun ζ => (R : ℂ) * ζ) βR x.2.rep with hTsd
  set V' : Window := win (ball (c / R) (d / R)) with hV'd
  set U' : Window := win (ball (c / R) (ε / R)) with hU'd
  have hde' : d / R < e / R := by gcongr
  have heε' : e / R < ε / R := by gcongr
  have hex : ∃ F0, Reads p.q V' Y U' (w / R) F0 := by
    obtain ⟨F0, hF0m, -, hF0⟩ := N79_1.ray_member_of_planeGraph p.q hq hG (c / R) (w / R) hz' hde' heε'
    exact ⟨F0, hF0m, hF0⟩
  have hReads : Reads p.q V' Y U' (w / R) (Classical.epsilon (Reads p.q V' Y U' (w / R))) :=
    Classical.epsilon_spec hex
  have hreads := ae_reads hq hG hz' hde' heε' hReads
  set M : PlaneRay × WPField (planeSeed p).r → Fld (around Y (w / R)) :=
    fun x => moveField (around Y (w / R)) (w / R) 0 (Ts x) with hMd
  have he' : 0 < e / R := by positivity
  have hg' : e / R < g / R := by gcongr; exact hef.trans hfg
  have hg'0 : 0 < g / R := he'.trans hg'
  set Yg : Window := win (ball (c / R) (g / R)) with hYgd
  have hpYg : points Yg = ball (c / R) (g / R) := N79_1.points_disc _ _
  have hYYg : insideCompactly Y Yg := N79_1.disc_compactly _ he' hg'
  have hYgε : points Yg ⊆ ball (c / R) (ε / R) := by rw [hpYg]; exact ball_subset_ball (by gcongr)
  have hXgW : points Xg ⊆ points W := by
    rw [hpXg, hpW]
    exact ball_subset_closedBall.trans (hsubW c g hρ1)
  have hYgX : MapsTo (fun ζ => (R : ℂ) * ζ) (points Yg) (points Xg) := by
    intro v hv
    rw [hpYg] at hv
    rw [hpXg]
    exact (hmem v c g).1 hv
  have hYX : MapsTo (fun ζ => (R : ℂ) * ζ) (points Y) (points Xg) := fun v hv => hYgX (hYYg.2 (subset_closure hv))
  have hmv : Measurable (moveField (U := Y) (around Y (w / R)) (w / R) 0) :=
    N28_2Fin.measurable_moveField (mapsTo_around _ _ _)
  have hMm : Measurable M :=
    hmv.comp ((measurable_pull (N := ⊤) hYYg (by fun_prop) (mul_right_injective₀ hRc).injOn
      (fun _ _ => show _ ∈ points (⊤ : Window) from trivial) hβRc).comp (hrep.comp measurable_snd))
  have hMac : (entrance (planeSeed p)).map M ≪ dataLaw p.q V' Y U' (w / R) := by
    have hGm : Measurable fun v : Fld Xg =>
        moveField (around Y (w / R)) (w / R) 0 (pullAdd Y (fun ζ => (R : ℂ) * ζ) βR v) :=
      hmv.comp (measurable_pull hYYg (by fun_prop) (mul_right_injective₀ hRc).injOn hYgX hβRc)
    have hVc : IsCompact (closure (points Xg)) := by
      rw [hpXg, closure_ball c hg.ne']; exact isCompact_closedBall _ _
    have hVW : closure (points Xg) ⊆ points W := by
      rw [hpXg, hpW, closure_ball c hg.ne']; exact hsubW c g hρ1
    have h1 := hlaw Xg (by rw [hpXg]; exact nonempty_ball.2 hg) hVc hVW
      (fun v => moveField (around Y (w / R)) (w / R) 0 (pullAdd Y (fun ζ => (R : ℂ) * ζ) βR v)) hGm
    have hres : ∀ {U : Window}, Xg ≤ U → ∀ h : Fld U,
        pullAdd Y (fun ζ => (R : ℂ) * ζ) βR (restrictField Xg h) = pullAdd Y (fun ζ => (R : ℂ) * ζ) βR h :=
      fun hU h => pull_restrict hU (by fun_prop) (mul_right_injective₀ hRc).injOn hYX hβRc h
    have h0 := (moved_ac (q := p.q) hq (a := c / R) (z := w / R) (d := d / R) (e := e / R) (ε := ε / R) 0 (N := W)
      hW (m := 0) (β := βR) (φ := fun ζ => (R : ℂ) * ζ) hmW hz' hde' heε' (by fun_prop)
      (mul_right_injective₀ hRc).injOn (fun v hv => by
        rw [hpW]
        exact ball_subset_closedBall.trans (hsubW c ε (by
          have := norm_nonneg (c / R)
          linarith)) ((hmem v c ε).1 hv)) hβRh).2
    have e1 : M = fun x => moveField (around Y (w / R)) (w / R) 0
        (pullAdd Y (fun ζ => (R : ℂ) * ζ) βR (restrictField Xg x.2.rep)) := by
      funext x
      rw [hres le_top]
    have e2 : (fun h : Fld W => moveField (around Y (w / R)) (w / R) 0
          (pullAdd Y (fun ζ => (R : ℂ) * ζ) βR (restrictField Xg h))) =
        fun h => moveField (around Y (w / R)) (w / R) 0 (pullAdd Y (fun ζ => (R : ℂ) * ζ) βR h) := by
      funext h
      rw [hres (fun v hv => hXgW hv)]
    rw [e1]
    exact h1.trans (e2 ▸ h0)
  have hdisk := ae_of_ae_map hMm.aemeasurable (hMac.ae_le hreads)
  filter_upwards [htrans, hdisk] with x h1 h2 ψ hψ
  have hψ' : restrictField Y ψ = Ts x := hψ
  have hray : N79_1RadialRay.ray p.q 0 0 V' Y U' (w / R) ψ = N79_1Angle.read hq hG 0 (c / R) (w / R) (d / R) (e / R) (Ts x) := by
    have hYD : Y ≤ dWin := by
      intro v hv
      change v ∈ points (win (ball (0 : ℂ) 1))
      rw [N79_1.points_disc]
      have hv' : v ∈ points Y := hv
      rw [hpY] at hv'
      exact hD (ball_subset_ball heε'.le hv')
    have h3 : pullAdd Y id (fun ζ => 0 * argAt 0 ζ) ψ = Ts x := by
      rw [← hψ', ← N21_2.pullAdd_id_restrict hYD]
      exact N21_2Fin.pullAdd_congr_window ψ (fun _ _ => rfl) (fun _ _ => zero_mul _)
    unfold N79_1RadialRay.ray N79_1Angle.read
    rw [h3, N21_2.restrictField_self]
    change (Classical.epsilon (Reads p.q V' Y U' (w / R)) (M x)).map _ = _
    rw [h2]
  have hrd : rd hq hG w c d e (T x) = N79_1Angle.read hq hG 0 c w d e (T x) := by
    unfold rd N79_1Angle.read
    rw [N21_2.restrictField_self]
  have : Fact (points X).Nonempty := ⟨hXne⟩
  have h4 : reduceField (sd p.q).r (code (sd p.q).r X (T x)) = reduceField (sd p.q).r (T x) := by
    have e1 := N21_2Fin.reduce_rep (V := X) hr (reduceField (sd p.q).r (restrictField X (T x)))
    rw [N21_2.restrictField_self] at e1
    unfold code
    rw [N21_2.restrictField_self]
    exact e1
  have h5 : reduceField (sd p.q).r (Ts x) =
      reduceField (sd p.q).r (pullAdd Y (fun ζ => (R : ℂ) * ζ) (fun _ => 0) (code (sd p.q).r X (T x))) := by
    have h6 : reduceField (sd p.q).r (pullAdd Y (fun ζ => (R : ℂ) * ζ) (fun _ => 0) (code (sd p.q).r X (T x))) =
        reduceField (sd p.q).r (pullAdd Y (fun ζ => (R : ℂ) * ζ) (fun _ => 0) (T x)) :=
      reduce_pull_congr hr hXne hφd hφi hφm continuousOn_const h4
    have h7 : pullAdd Y (fun ζ => (R : ℂ) * ζ) (fun _ => 0) (T x) =
        pullAdd Y (fun ζ => (R : ℂ) * ζ) (fun ζ => β ((R : ℂ) * ζ)) x.2.rep := by
      exact N4_6FieldCompose.pullAdd_comp (U := ⊤) (V := X) (W := Y) (f := fun ζ => ζ) (a := β)
        (g := fun ζ => (R : ℂ) * ζ) (b := fun _ => 0) differentiableOn_id (injOn_id _)
        (fun _ _ => show _ ∈ points (⊤ : Window) from trivial) (hβc.mono hXε) hφd hφi hφm continuousOn_const
        x.2.rep |>.trans (N21_2Fin.pullAdd_congr_window x.2.rep (fun _ _ => rfl) (fun _ _ => add_zero _))
    have h8 : Ts x = shift (pullAdd Y (fun ζ => (R : ℂ) * ζ) (fun ζ => β ((R : ℂ) * ζ)) x.2.rep)
        (j * (sd p.q).r) := by
      rw [← pull_const_shift]
      exact (N4_6FieldCompose.pullAdd_comp (U := ⊤) (V := Y) (W := Y) (f := fun ζ => (R : ℂ) * ζ)
        (a := fun ζ => β ((R : ℂ) * ζ)) (g := fun ζ => ζ) (b := fun _ => j * (sd p.q).r) hφd hφi
        (fun _ _ => show _ ∈ points (⊤ : Window) from trivial) (hβc.comp (by fun_prop) fun v hv => hXε (hφm hv))
        differentiableOn_id (injOn_id _) (mapsTo_id _) continuousOn_const x.2.rep).symm
    rw [h6, h7, h8, reduce_shift_mul]
  have h9 : N79_1Angle.read hq hG 0 c w d e (code (sd p.q).r X (T x)) = N79_1Angle.read hq hG 0 c w d e (T x) :=
    read_congr hq hG 0 _ _ _ _ hXne h4
  rw [hray, hrd, read_congr hq hG 0 _ _ _ _ hYne h5, h1, h9]

/-- **The disk ray of the rescaled field is the rescaled exit curve of the plane field.** -/
theorem partDisk_all (p : PairParameters) (w : ℕ → ℂ) (hp : p.good) (hG : PlaneGraph (sd p.q)) :
    PartDisk p w ⟨hp.1.1, hp.1.2⟩ hG := by
  have hq : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  let Lc : ℚ × ℚ → ℚ → ℂ → ℂ := fun c ε => Classical.epsilon fun L =>
    DifferentiableOn ℂ L (ball (ratC c) (ε : ℝ)) ∧ ∀ z ∈ ball (ratC c) (ε : ℝ), Complex.exp (L z) = z
  have key : ∀ᵐ x ∂entrance (planeSeed p), ∀ (R : ℕ) (c : ℚ × ℚ) (d e ε : ℚ) (i : ℕ) (k m j : ℤ),
      0 < R → (d : ℝ) < e → (e : ℝ) < ε → w i ∈ ball (ratC c) (d : ℝ) →
      ball (ratC c / (R : ℂ)) ((ε : ℝ) / R) ⊆ D → DifferentiableOn ℂ (Lc c ε) (ball (ratC c) (ε : ℝ)) →
      ∀ ψ : DiskField,
        restrictField (win (ball (ratC c / (R : ℂ)) ((e : ℝ) / R))) ψ =
          pullAdd (win (ball (ratC c / (R : ℂ)) ((e : ℝ) / R))) (fun ζ => (R : ℂ) * ζ)
            (fun ζ => -(planeSeed p).A * (Lc c ε ((R : ℂ) * ζ)).im +
              ((m : ℝ) * (planeSeed p).r - (planeSeed p).A * ((k : ℝ) * (2 * Real.pi))) + j * (sd p.q).r) x.2.rep →
        N79_1RadialRay.ray p.q 0 0 (win (ball (ratC c / (R : ℂ)) ((d : ℝ) / R)))
            (win (ball (ratC c / (R : ℂ)) ((e : ℝ) / R))) (win (ball (ratC c / (R : ℂ)) ((ε : ℝ) / R)))
            (w i / (R : ℂ)) ψ =
          (rd hq hG (w i) (ratC c) d e (pullAdd (win (ball (ratC c) (e : ℝ))) (fun ζ => ζ)
            (fun ζ => -(planeSeed p).A * (Lc c ε ζ).im +
              ((m : ℝ) * (planeSeed p).r - (planeSeed p).A * ((k : ℝ) * (2 * Real.pi)))) x.2.rep)).map
                (dilation ((R : ℝ)⁻¹)) := by
    simp only [ae_all_iff]
    intro R c d e ε i k m j hR hde heε hw hD hL
    have h := ae_disk_one p hp hq hG (w i) (R := (R : ℝ)) (by exact_mod_cast hR) (ratC c) d e ε hde heε hw
      (by simpa only [Complex.ofReal_natCast] using hD) (Lc c ε) hL
      ((m : ℝ) * (planeSeed p).r - (planeSeed p).A * ((k : ℝ) * (2 * Real.pi))) j
    simpa only [Complex.ofReal_natCast] using h
  filter_upwards [key] with x hx
  intro R hR c d e ε i hd hde heε hw h0 hD lg m j ψ hlg hexp hψ
  have hdeR : (d : ℝ) < e := by exact_mod_cast hde
  have heεR : (e : ℝ) < ε := by exact_mod_cast heε
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hL := Classical.epsilon_spec (p := fun L : ℂ → ℂ =>
    DifferentiableOn ℂ L (ball (ratC c) (ε : ℝ)) ∧ ∀ z ∈ ball (ratC c) (ε : ℝ), Complex.exp (L z) = z)
    ⟨lg, hlg, hexp⟩
  change DifferentiableOn ℂ (Lc c ε) _ ∧ ∀ z ∈ ball (ratC c) (ε : ℝ), Complex.exp (Lc c ε z) = z at hL
  have hwε : w i ∈ ball (ratC c) (ε : ℝ) := ball_subset_ball (hdeR.trans heεR).le hw
  have h1 : ∀ z ∈ ball (ratC c) (ε : ℝ), Complex.exp (lg z - Lc c ε z) = 1 := by
    intro z hz
    rw [Complex.exp_sub, hexp z hz, hL.2 z hz, div_self]
    rw [← hexp z hz]
    exact Complex.exp_ne_zero _
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 (h1 _ hwε)
  have him : ∀ z ∈ ball (ratC c) (ε : ℝ), (lg z).im = (Lc c ε z).im + (k : ℝ) * (2 * Real.pi) := by
    have h2 : ∀ z ∈ ball (ratC c) (ε : ℝ), (lg z - Lc c ε z).im - (k : ℝ) * (2 * Real.pi) = 0 := by
      refine IGBlueprint.Lib.N79_1FollowedTransfer.eq_zero_of_exp (convex_ball _ _).isPreconnected
        (h := fun z => (lg z - Lc c ε z).im - (k : ℝ) * (2 * Real.pi)) ?_ ?_ hwε ?_
      · exact (Complex.continuous_im.comp_continuousOn (hlg.continuousOn.sub hL.1.continuousOn)).sub
          continuousOn_const
      · intro z hz
        have h3 : (lg z - Lc c ε z).re = 0 := by
          have := congrArg norm (h1 z hz)
          rw [Complex.norm_exp, norm_one, Real.exp_eq_one_iff] at this
          exact this
        have h4 : ((((lg z - Lc c ε z).im - (k : ℝ) * (2 * Real.pi) : ℝ)) : ℂ) * Complex.I =
            (lg z - Lc c ε z) - (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
          apply Complex.ext <;> simp [h3]
        rw [h4, Complex.exp_sub, h1 z hz, Complex.exp_int_mul_two_pi_mul_I, div_one]
      · rw [hk]
        simp
    intro z hz
    have := h2 z hz
    rw [Complex.sub_im] at this
    linarith
  have hsub : ball (ratC c) (e : ℝ) ⊆ ball (ratC c) (ε : ℝ) := ball_subset_ball heεR.le
  have hψ' := hψ.trans (N21_2Fin.pullAdd_congr_window x.2.rep
    (V := win (ball (ratC c / (R : ℂ)) ((e : ℝ) / R))) (g := fun ζ => (R : ℂ) * ζ)
    (b := fun ζ => -(planeSeed p).A * (Lc c ε ((R : ℂ) * ζ)).im +
      ((m : ℝ) * (planeSeed p).r - (planeSeed p).A * ((k : ℝ) * (2 * Real.pi))) + j * (sd p.q).r)
    (fun _ _ => rfl) (fun ζ hζ => by
      rw [N79_1.points_disc, mem_ball_iff_norm] at hζ
      have hz : (R : ℂ) * ζ ∈ ball (ratC c) (ε : ℝ) := by
        refine hsub ?_
        rw [mem_ball_iff_norm, show (R : ℂ) * ζ - ratC c = (R : ℂ) * (ζ - ratC c / R) by field_simp,
          norm_mul, Complex.norm_natCast, ← lt_div_iff₀' hR0]
        exact hζ
      change -(planeSeed p).A * (lg ((R : ℂ) * ζ)).im + m * (planeSeed p).r + j * (sd p.q).r = _
      rw [him _ hz]
      ring))
  have hc : cfield p lg m x.2.rep (win (ball (ratC c) (e : ℝ))) =
      pullAdd (win (ball (ratC c) (e : ℝ))) (fun ζ => ζ)
        (fun ζ => -(planeSeed p).A * (Lc c ε ζ).im +
          ((m : ℝ) * (planeSeed p).r - (planeSeed p).A * ((k : ℝ) * (2 * Real.pi)))) x.2.rep := by
    refine N21_2Fin.pullAdd_congr_window x.2.rep (fun _ _ => rfl) fun ζ hζ => ?_
    rw [N79_1.points_disc] at hζ
    change -(planeSeed p).A * (lg ζ).im + m * (planeSeed p).r = _
    rw [him _ (hsub hζ)]
    ring
  rw [hc]
  exact hx R c d e ε i k m j hR hdeR heεR hw hD hL.1 ψ hψ'

end

end IGBlueprint.QLines
end

section
/-!
# The plane flow line is followed by short disk rays

`partFollow_all`: at every time the plane line is followed near that time by a short ray of the disk field from a
seed of any dense sequence.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory ProbabilityTheory Metric

namespace IGBlueprint.QLines

open scoped NNReal ENNReal Real Classical
open LQGMetric InteractingSLE.GFF
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1RadialRay IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin

/-- The clause of following, for good parameters, a dense sequence of seeds and the plane graph property. -/
theorem partFollow_all (p : PairParameters) (w : ℕ → ℂ) (hp : p.good) (hG : PlaneGraph (sd p.q)) (hw : DenseRange w) :
    PartFollow p w :=
  partFollow_of p w hp hG (partMerge_all p w hp hG hw) (partDisk_all p w hp hG)

end IGBlueprint.QLines
end
#print axioms IGBlueprint.QLines.partFollow_all
