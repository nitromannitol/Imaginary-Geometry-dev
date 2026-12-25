import IGBlueprint.Lib.PrintedP16CutoffStatements
import IGBlueprint.Lib.PrintedP16PlaneInfinityDef
import IGBlueprint.Lib.PrintedP2cLink

/-!
# Theorem 1.6 of arXiv 1302.4738 in the whole plane: the statements

Print: `K > 4` is the parameter of the counterflow line, `α < chi K`, any `β`, start point `z`.
A coupling `J` lives on pairs `(e, h)`: `e` is the ray from `0` (the curve is `e.η + z`) and `h`
is the whole-plane field modulo `r = (Seed.counter K α β).r`. The seed of the ray reads `-h`,
seen from `z` (`frame`). Statements only.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin

/-! ## The times and the data up to a time -/

/-- A stopping time of the curve alone. `⊤` is allowed, and `τ ≠ ⊥` almost surely. -/
def CurveStop (P : Measure PlaneRay) (τ : PlaneRay → EReal) : Prop :=
  AEMeasurable τ P ∧ (∀ᵐ e ∂P, τ e ≠ ⊥) ∧
    ∀ t : ℝ, Known P (observed fun e : PlaneRay => e.prefixTo t) {e | τ e ≤ (t : EReal)}

/-- The curve from `z` up to the time `T`. -/
def hullUpTo (z : ℂ) (e : PlaneRay) (T : EReal) : Set ℂ := (fun w => w + z) '' (outsideUpTo e T)ᶜ

/-- What is conditioned on: the curve up to `τ`. The time `stopAt τ n`, from
`PrintedP16CurveEnd.lean`, is `(min τ n).toReal`: it tends to `τ` from below, so no part of the curve
after `τ` is seen. -/
def curveSigma (p : Seed) (J : Measure (PlanePair p)) (τ : PlaneRay → EReal) :
    MeasurableSpace (PlanePair p) :=
  ⨆ n, readSigma J (fun x => x.1.prefixTo (stopAt τ n x.1))

/-- From the field `h` of the coupling to the field which the seed reads. -/
def frame (p : Seed) (z : ℂ) (x : PlanePair p) : PlanePair p := seenFrom p z (flip p x)

/-! ## E1, the Markov property in the field `h` -/

/-- Given the curve up to `τ`, the field `h` is `M` plus a zero-boundary free field off the curve,
and `M` is the function `-mean (· - z)` with one integer multiple of `r`. -/
def CounterLaw (p : Seed) (z : ℂ) (J : Measure (PlanePair p)) (τ : PlaneRay → EReal) : Prop :=
  ∃ M : PlanePair p → PlaneField,
    (∀ᵐ x ∂J,
      (τ x.1 = ⊤ → ∀ w ∈ outsideUpTo x.1 ⊤,
        Tendsto (fun t => x.1.mean p t w) atTop (𝓝 (meanUpTo p x.1 ⊤ w))) ∧
      Harmonic (hullUpTo z x.1 (τ x.1))ᶜ (fun w => -meanUpTo p x.1 (τ x.1) (w - z)) ∧
      ∃ n : ℤ, Represents (M x) (hullUpTo z x.1 (τ x.1))ᶜ
        (fun w => -meanUpTo p x.1 (τ x.1) (w - z) + n * p.r)) ∧
    ModGreenGiven J (curveSigma p J τ) Prod.snd M (fun x => (hullUpTo z x.1 (τ x.1))ᶜ)

/-! ## E2, the values on the two sides

Pathwise, for every finite time `s`. Frames: the two `chartData` identities are in the frame of
`h`; the formula for `e.mean` on the outer component and the whole cut-off block (`MeanData`) are
in the frame of the seed, which reads `-h`. -/

def CounterSides (K α β : ℝ) (J : Measure (PlanePair (Seed.counter K α β))) : Prop :=
  let p := Seed.counter K α β
  ∀ᵐ x ∂J, ∀ s : ℝ,
    let e := x.1
    e.X s ∈ Icc 0 fullTurn ∧
    e.lifted p.ρ s = CircleWord.reciprocal (-e.U s) (-(e.U s + e.X s)) p.ρ ∧
    (∀ t ∈ Ioo (-e.U s - e.X s) (-e.U s),
      chartData K α β (e.U s) (e.X s) t = flowSide' K (π / 2) (t + 3 * π / 2) 1) ∧
    (∀ t ∈ Ioo (-e.U s) (-e.U s + fullTurn - e.X s),
      chartData K α β (e.U s) (e.X s) t = flowSide' K (-(π / 2)) (t + π / 2) (-1)) ∧
    (∃ Q L : ℂ → ℂ,
      (DifferentiableOn ℂ Q (e.exterior s) ∧ Tendsto Q (cocompact ℂ) (𝓝 0) ∧
        ∀ w ∈ e.exterior s, Complex.exp (Q w) = w * e.jCoord s w / Real.exp s) ∧
      (DifferentiableOn ℂ L (e.exterior s) ∧ Tendsto L (cocompact ℂ) (𝓝 0) ∧
        ∀ w ∈ e.exterior s, Complex.exp (L w) = -w ^ 2 * deriv (e.jCoord s) w / Real.exp s) ∧
      ∀ w ∈ e.exterior s, e.mean p s w =
        (e.lifted p.ρ s).harmonic p.q p.C (e.jCoord s w) + p.a * (Q w).im - p.σ * (L w).im
          + p.b * ((Q w).re + s) - π * p.σ) ∧
    ∀ (V : Set ℂ) (F LF LD : ℂ → ℂ), Cutoff.CutOff e s V → Cutoff.DiskMap F V →
      Cutoff.Branches F LF LD → ∃ uP ∈ Ico 0 fullTurn, ∃ m c,
        Cutoff.Sides e F (e.loss (F 0)) uP m ∧ Cutoff.period p c ∧
          Cutoff.MeanData p e s F LF LD uP m c

/-! ## Couplings whose Markov property is asked at times of the curve only -/

/-- `PlanePrescription` with stopping times of the curve, conditioning on the stopped curve. -/
def CurvePrescription (p : Seed) (J : Measure (PlanePair p)) : Prop :=
  IsProbabilityMeasure J ∧ IsWPField (J.map Prod.snd) ∧ (∀ᵐ x ∂J, x.1.admissible) ∧
  ∀ τ : PlaneRay → ℝ, AEMeasurable τ (J.map Prod.fst) →
    (∀ t : ℝ, Known (J.map Prod.fst) (observed fun e : PlaneRay => e.prefixTo t)
      {e | τ e ≤ t}) →
    ∃ M : PlanePair p → PlaneField,
      (∀ᵐ x ∂J, x.1.hasBanks p (τ x.1) ∧ ∃ n : ℤ, Represents (M x) (x.1.outside (τ x.1))
        (fun w => x.1.mean p (τ x.1) w + n * p.r)) ∧
      ModGreenGiven J (readSigma J (fun x => x.1.prefixTo (τ x.1))) Prod.snd M
        (fun x => x.1.outside (τ x.1))

def CurvePlaneAt (p : Seed) (z : ℂ) (J : Measure (PlanePair p)) : Prop :=
  AEMeasurable (seenFrom p z) J ∧ CurvePrescription p (J.map (seenFrom p z))

def CurveCounterAt (p : Seed) (z : ℂ) (J : Measure (PlanePair p)) : Prop :=
  AEMeasurable (flip p) J ∧ CurvePlaneAt p z (J.map (flip p))

/-! ## The pieces which are not in the library -/

/-- The mean at a time which may be infinite, in the frame of the seed: the limit exists, is
harmonic, and the function of the Markov property is it, with one integer. -/
def NamedMean (p : Seed) : Prop :=
  ∀ J : Measure (PlanePair p), PlanePrescription p J → J.map Prod.fst = p.rayLaw →
  ∀ τ : PlaneRay → EReal, CurveStop p.rayLaw τ →
  ∃ M : PlanePair p → PlaneField,
    (∀ᵐ x ∂J,
      (τ x.1 = ⊤ →
        (∀ w ∈ outsideUpTo x.1 ⊤,
          Tendsto (fun t => x.1.mean p t w) atTop (𝓝 (meanUpTo p x.1 ⊤ w))) ∧
        Harmonic (outsideUpTo x.1 ⊤) (meanUpTo p x.1 ⊤)) ∧
      ∃ n : ℤ, Represents (M x) (outsideUpTo x.1 (τ x.1))
        (fun w => meanUpTo p x.1 (τ x.1) w + n * p.r)) ∧
    ModGreenGiven J (curveSigma p J τ) Prod.snd M (fun x => outsideUpTo x.1 (τ x.1))

/-- From the frame of the seed back to the field `h` seen from the origin of the plane. -/
def FrameBack : Prop :=
  ∀ p : Seed, p.good → ∀ (z : ℂ) (J : Measure (PlanePair p)), CounterAt p z J →
  J.map Prod.fst = p.rayLaw → ∀ τ : PlaneRay → EReal, CurveStop p.rayLaw τ →
  ∀ M₀ : PlanePair p → PlaneField,
    (∀ᵐ y ∂J.map (frame p z), ∃ n : ℤ, Represents (M₀ y) (outsideUpTo y.1 (τ y.1))
      (fun w => meanUpTo p y.1 (τ y.1) w + n * p.r)) →
    ModGreenGiven (J.map (frame p z)) (curveSigma p (J.map (frame p z)) τ) Prod.snd M₀
      (fun y => outsideUpTo y.1 (τ y.1)) →
    ∃ M : PlanePair p → PlaneField,
      (∀ᵐ x ∂J, ∃ n : ℤ, Represents (M x) (hullUpTo z x.1 (τ x.1))ᶜ
        (fun w => -meanUpTo p x.1 (τ x.1) (w - z) + n * p.r)) ∧
      ModGreenGiven J (curveSigma p J τ) Prod.snd M (fun x => (hullUpTo z x.1 (τ x.1))ᶜ)

/-- The same change of frame for harmonicity. -/
def HarmonicBack : Prop :=
  ∀ (z : ℂ) (u : ℂ → ℝ) (A : Set ℂ), Harmonic A u →
    Harmonic ((fun w => w + z) '' Aᶜ)ᶜ (fun w => -u (w - z))

/-- Uniqueness among capacity traces whose Markov property is asked at times of the curve. -/
def CurveUnique : Prop :=
  ∀ p : Seed, p.good → ∀ (z : ℂ) (J J' : Measure (PlanePair p)), PlaneAt p z J →
    J.map Prod.fst = p.rayLaw → CurvePlaneAt p z J' → J'.map (markless p) = J.map (markless p)

/-! ## Uniqueness for the curve and the field, and the class of the second curve

The print says "a random path". For arbitrary random curves this is not unique: the curve stopped
on leaving a disc has the same conditional laws. The print's own argument (lines 1495-1500 of the
source) maps out the curve up to a time `t` and uses a continuous driving function, so the class is:
whole-plane Loewner traces with continuous driver and coherent marks, in capacity time, the data
being read along the curve. -/

/-- The curve and the field, without driver and mark. -/
def curveField (p : Seed) (x : PlanePair p) : (ℝ → ℂ) × WPField p.r := (x.1.η, x.2)

/-- A law `Q` of a curve and the field in the class. The lift `J'` carries a continuous driver with
which the curve is a capacity trace, coherent marks, and the Markov property at stopping times of
the curve. That a curve of the class alone determines such a driver and mark is **not** proved
here. -/
def ClassCoupling (p : Seed) (z : ℂ) (Q : Measure ((ℝ → ℂ) × WPField p.r)) : Prop :=
  ∃ J' : Measure (PlanePair p), CurveCounterAt p z J' ∧ J'.map (curveField p) = Q

/-! ## Printed clauses which the theorem of the root does not contain -/

/-- The singularity of the print, `h_αβ = h + sing`. -/
def sing (α β : ℝ) (z w : ℂ) : ℝ := -α * Complex.arg (w - z) - β * Real.log ‖w - z‖

/-- Adding the singularity to the field and to the mean. Algebra and integrability only. -/
def SingularityAdded : Prop :=
  ∀ (α β : ℝ) (z : ℂ) (M : PlaneField) (A : Set ℂ) (m : ℂ → ℝ), IsOpen A → ContinuousOn m A →
    Represents M A m → ∀ φ : Test ⊤, tsupport (φ : ℂ → ℝ) ⊆ A →
      M φ + ∫ w, sing α β z w * φ w = ∫ w, (m w + sing α β z w) * φ w

/-- What the field shows outside the disc of radius `R`. -/
def outerSigma (p : Seed) (R : ℝ) : MeasurableSpace (PlanePair p) :=
  ⨆ φ : {φ : Test ⊤ // resonant p.r φ ∧ tsupport (φ : ℂ → ℝ) ⊆ (Metric.closedBall 0 R)ᶜ},
    MeasurableSpace.comap (fun x : PlanePair p => x.2.character φ.1) inferInstance

/-- The print's reading of "the same boundary conditions" when the domain is the plane: far from
the origin the conditional law of `h` given the curve up to `τ` is close in total variation to the
law of `h`. Written for the two joint laws, on the event that `τ` is finite. -/
def SameAtInfinity (p : Seed) (J : Measure (PlanePair p)) (τ : PlaneRay → EReal) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop,
    ∀ C : Set (PlanePair p × PlanePair p),
      MeasurableSet[(curveSigma p J τ).prod (outerSigma p R)] C →
      |J.real {x | τ x.1 ≠ ⊤ ∧ (x, x) ∈ C}
        - (J.prod J).real {q | τ q.1.1 ≠ ⊤ ∧ q ∈ C}| ≤ ε

end IGBlueprint.PrintedIV
