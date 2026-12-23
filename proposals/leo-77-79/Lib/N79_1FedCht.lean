import IGBlueprint.Lib.N79_1FedPts

/-!
# `follows_edge` of node 79.1: the chart between a cap and a half disc of the edge

The two parts of a contact.

* `ContactStep`, `BeginStep` (chordal): a flow line of a word in the half-plane, read through a map `Υ` which is univalent near a real point and
  respects the half-plane, runs near its contact (near its start) along a line of a half-plane field with constant data (with one jump).
* `ChartStep` (deterministic): the map from the cap of an opening at the time `s` of the radial path to the half-plane coordinate of the inner
  edge, and the field in it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.QLines
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverTip)
open IGBlueprint.AnnularCut (halfDisc)

/-- `Υ` is univalent near the real point `x₀`, real on the real line, and keeps the half-plane. -/
structure Cht (Υ : ℂ → ℂ) (x₀ δ : ℝ) : Prop where
  pos : 0 < δ
  diff : DifferentiableOn ℂ Υ (ball (x₀ : ℂ) δ)
  inj : InjOn Υ (ball (x₀ : ℂ) δ)
  real : ∀ x : ℝ, |x - x₀| < δ → (Υ x).im = 0
  up : ∀ z ∈ ball (x₀ : ℂ) δ, 0 < z.im → 0 < (Υ z).im

/-- The half disc of radius `2ε` about `-c` is in the image, `Φ` is the inverse there, and `a` is the argument of `Φ'` which is 0 on the
real line. -/
structure Back (Υ Φ : ℂ → ℂ) (a : ℂ → ℝ) (x₀ δ c ε : ℝ) : Prop where
  pos : 0 < ε
  cov : ∀ ζ : ℂ, ‖ζ + c‖ < 2*ε → ζ ∈ Υ '' ball (x₀ : ℂ) δ
  left : ∀ z ∈ ball (x₀ : ℂ) δ, Φ (Υ z) = z
  lift : Lift (points (halfDisc c (2*ε))) Φ a
  zero : ∀ x : ℝ, |x + c| < 2*ε → Tendsto a (𝓝[points (halfDisc c (2*ε))] (x : ℂ)) (𝓝 0)

/-- `F` gives the line of the steps `b` from the height `y` up to its exit from the half disc (`EdgeVersion`, for any steps). -/
def Reads (q : ℝ) (b : Steps) (c ε y : ℝ) (F : Fld (halfDisc c ε) → Curve) : Prop :=
  Measurable F ∧ ∀ᵐ h ∂b.law, F (restrictField (halfDisc c ε) h) =
    (b.line q (-y) 0 h).through (pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + c‖ < ε})ᶜ

/-- The piece of `K` between the times `u` and `v`, read by `Υ`, is an arc of `L`; the piece stays where `Υ` is a chart. -/
def Runs (Υ : ℂ → ℂ) (x₀ δ : ℝ) (K L : Curve) (u v : ℝ) : Prop :=
  (∀ s ∈ Icc u v, ∃ z ∈ ball (x₀ : ℂ) δ, 0 ≤ z.im ∧ K.run s = pt z) ∧ ((K.part u v).map fun x => pt (Υ (value x))).subarc L

/-- **Part (chordal): contacts.** Near a point where the data of the word are constant, a flow line of the word runs, in the coordinate `Υ`,
before and after each contact with the real line, along a line of the field with the same constant data from a rational height. -/
def ContactStep : Prop := ∀ (q : ℝ), flowing q → ∀ w : Word, w.legal → ∀ (b : Steps), b.valid → ∀ v : ℝ, (∀ x ∉ b.changes, b.value x = v) →
  ∀ (Υ Φ : ℂ → ℂ) (a : ℂ → ℝ) (x₀ δ c ε : ℝ), Cht Υ x₀ δ → Back Υ Φ a x₀ δ c ε →
    (∀ x : ℝ, |x - x₀| < δ → x ≠ 0 ∧ x ∉ w.marks ∧ w.heights q x = v) →
    ∀ F : ℚ → Fld (halfDisc c ε) → Curve, (∀ y : ℚ, |y - c| < ε → (b.word q (-y) 0).ready → Reads q b c ε y (F y)) →
      ∀ᵐ k ∂paired q w, ∀ τ ∈ Ioo (0:ℝ) 1, ∀ x₁ : ℝ, k.1.run τ = pt x₁ → |x₁ - x₀| < δ → ‖Υ x₁ + c‖ < ε →
        ∃ y : ℚ, |y - c| < ε ∧ (b.word q (-y) 0).ready ∧ ∃ u v : ℝ, 0 ≤ u ∧ u < τ ∧ τ < v ∧ v ≤ 1 ∧
          Runs Υ x₀ δ k.1 (F y (coordField (halfDisc c ε) Φ a (chi q) k.2)) u v

/-- **Part (chordal): the start.** The same at the start, where the data have one jump. -/
def BeginStep : Prop := ∀ (q : ℝ), flowing q → ∀ w : Word, w.legal → ∀ (b : Steps), b.valid → ∀ (v₁ v₂ : ℝ) (y : ℝ),
  (∀ x ∉ b.changes, (x < -y → b.value x = v₁) ∧ (-y < x → b.value x = v₂)) →
  ∀ (Υ Φ : ℂ → ℂ) (a : ℂ → ℝ) (δ c ε : ℝ), Cht Υ 0 δ → Back Υ Φ a 0 δ c ε → Υ 0 = ((-y : ℝ) : ℂ) → |y - c| < ε →
    (∀ x : ℝ, |x| < δ → x ≠ 0 → x ∉ w.marks ∧ w.heights q x = if x < 0 then v₁ else v₂) → (b.word q (-y) 0).ready →
    ∀ F : Fld (halfDisc c ε) → Curve, Reads q b c ε y F →
      ∀ᵐ k ∂paired q w, ∃ v ∈ Ioc (0:ℝ) 1, Runs Υ 0 δ k.1 (F (coordField (halfDisc c ε) Φ a (chi q) k.2)) 0 v

/-- The logarithmic coordinate of the cap: the tip is at `o.a.w`. -/
def capT (o : Opening) (z : ℂ) : ℂ := -Complex.I * o.lift z

/-- The disk field of the reference, read in the half disc of the edge (coordinate `ζ`, `w = -iζ`). -/
def readHalf (p : PairParameters) (I : AnnularCut) (c ε : ℝ) (φ : DiskField) : Fld (halfDisc c ε) :=
  pullAdd (halfDisc c ε) (fun ζ => stubMap I (-Complex.I*ζ))
    (fun ζ => (refWord p I).strength p.q * refArg I (-Complex.I*ζ) - chi p.q * refTurn I (-Complex.I*ζ) + π*chi p.q/2) φ

/-- `Υ` reads the cap of the opening `o` at the time `s` of the radial driver `r.W` near the real point `x₀` in the coordinate of the edge:
the point `z` of the cap is the point `-iΥ(z)` of the strip. The last clause is the change of the field. -/
structure IsCht (p : PairParameters) (I : AnnularCut) (r : Radial) (s : ℝ≥0) (o : Opening) (Υ : ℂ → ℂ) (x₀ δ : ℝ) : Prop where
  cht : Cht Υ x₀ δ
  sub : ∀ z ∈ ball (x₀ : ℂ) δ, ‖z‖ < o.R
  read : ∀ z ∈ ball (x₀ : ℂ) δ, 0 < z.im → -Complex.I * Υ z ∈ I.openStrip ∧ stubMap I (-Complex.I * Υ z) = r.inv s (o.f z) ∧
    refArg I (-Complex.I * Υ z) = (radialCoverInv r.W s (capT o z)).re
  field : ∀ c ε : ℝ, 0 < ε → 2*ε < min π I.modulus → (∀ ζ : ℂ, ‖ζ + c‖ < 2*ε → ζ ∈ Υ '' ball (x₀ : ℂ) δ) →
    ∃ (Φ : ℂ → ℂ) (a : ℂ → ℝ), Back Υ Φ a x₀ δ c ε ∧ ∀ φ : DiskField, readHalf p I c ε φ =
      coordField (halfDisc c ε) Φ a (chi p.q) (o.localField p.q 0 (refC p) (r.rechart ((refWord p I).strength p.q) (chi p.q) 0 s φ))

/-- **Part (deterministic): the chart.** At a real point `x₁` of the cap near which the inverse Loewner map of the time `s` is real, with a
value in the range of the collar. -/
def ChartStep : Prop := ∀ (p : PairParameters) (I : AnnularCut), p.good → I.marked → I.separated → TipRead I →
  ∀ (r : Radial) (s : ℝ≥0) (o : Opening), IGBlueprint.Lib.N23_1Fin.AllGen r.W → o.valid → o.a.w = r.W s →
    o.a.strength p.q = (refWord p I).strength p.q → o.calibration p.q 0 (refC p) = 0 → ∀ x₁ : ℝ, |x₁| < o.R →
      (∀ᶠ x : ℝ in 𝓝 x₁, (radialCoverInv r.W s (capT o x)).im = 0) → ∃ (Υ : ℂ → ℂ) (δ : ℝ), IsCht p I r s o Υ x₁ δ

end IGBlueprint.Lib.N79_1Fed
