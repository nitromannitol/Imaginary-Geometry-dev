import IGBlueprint.S21Entrance

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Testing a coupling solely on its survivor. Laws in these
definitions store the regular field and all raw lifts. -/

def CircleWord.legal (a : CircleWord) :=
  a.ordered ∧ ∀ x ∈ Icc (0 : ℝ) fullTurn,
    -2 < (∑ i : a.Idx, if a.gap i ≤ x then a.ρ i else 0) ∧
    -2 < (∑ i : a.Idx, if x ≤ a.gap i then a.ρ i else 0)

def DiskSurvival (q b C : ℝ) (a : CircleWord) (J : Measure DiskPair) :=
  IsProbabilityMeasure J ∧
  Coupling J (radial q (b/Real.sqrt q) a) (gffLaw dWin (a.harmonic q C)) ∧
  (∀ᵐ x ∂J, x.1.life = ⊤) ∧
  ∀ τ : Radial → ℝ≥0, RecordStop (J.map Prod.fst) Radial.past τ →
    let recd := fun x : DiskPair => x.1.record a (τ x.1)
    let A := fun x : DiskPair => x.1.dom (τ x.1)
    ProjectionTest J (readSigma J recd) Prod.snd (a.harmonic q C) A ∧
    ∀ φ : DiskTest, ∀ᵐ x ∂J, tsupport φ ⊆ A x →
      condExp (readSigma J recd) J (fun y => cis (y.2 φ)) x =
        charGaussian (against (x.1.survivorMean a q b C (τ x.1)) φ) (greenCov (A x) φ φ)

def halfDisk (r : ℝ) := H ∩ Metric.ball (0 : ℂ) r
def hCap (r : ℝ) := win (halfDisk r)
def outerCircle (r : ℝ) := (pt '' Metric.ball (0 : ℂ) r)ᶜ

/-- Opening and chart data. a is the lifted disk word, z the image
of the target in H, and x the chosen anchoring point. -/
structure Opening where
  a : CircleWord
  z : ℂ
  R : ℝ
  x : ℝ
deriving Inhabited

namespace Opening

def poleImage (o : Opening) := cis o.a.w * star o.z / o.z

def f (o : Opening) (w : ℂ) := o.poleImage * (w-o.z) / (w-star o.z)
def inv (o : Opening) (v : ℂ) := (v*star o.z - o.poleImage*o.z) / (v-o.poleImage)

def pivot (o : Opening) :=
  Classical.epsilon fun y => y ∈ Ioo 0 fullTurn ∧ cis (o.a.w+y) = o.poleImage

def location (o : Opening) (i : o.a.Idx) := (o.inv (cis (o.a.v i))).re

def word (o : Opening) : Word :=
  let l := List.ofFn (fun i : o.a.Idx => i)
  let mark := fun i => (o.location i,o.a.ρ i)
  ⟨(l.reverse.filter fun i => o.pivot < o.a.gap i).map mark,
   (l.filter fun i => o.a.gap i < o.pivot).map mark⟩

def valid (o : Opening) :=
  o.a.legal ∧ 0 < o.R ∧ 8*o.R < o.z.im ∧
  (∀ i, cis (o.a.v i) ≠ o.poleImage) ∧
  |o.x| ∈ Ioo (3*o.R/2) (2*o.R) ∧ o.x ∉ o.word.marks

def unforced (o : Opening) :=
  ∀ i, (o.a.gap i < o.pivot → o.x < 0) ∧ (o.pivot < o.a.gap i → 0 < o.x)

/-- The two argument lifts are based at the tip. -/
def lift (o : Opening) :=
  logAt (Metric.ball (0 : ℂ) (3*o.R)) o.f 0 (o.a.w * Complex.I)

def dlift (o : Opening) :=
  logAt (Metric.ball (0 : ℂ) (3*o.R)) (deriv o.f) 0
    (Real.log ‖deriv o.f 0‖ + (o.a.w + π/2)*Complex.I)

def correction (o : Opening) (q b : ℝ) (w : ℂ) :=
  o.a.strength q * (o.lift w).im + b * (o.lift w).re - chi q * (o.dlift w).im

def calibration (o : Opening) (q b C : ℝ) :=
  o.a.harmonic q C (o.f o.x) + o.correction q b o.x - o.word.heights q o.x

def localField (o : Opening) (q b C : ℝ) (h : DiskField) :=
  pullAdd (hCap (2*o.R)) o.f (fun z => o.correction q b z - o.calibration q b C) h

def time (o : Opening) (r : Radial) := sInf {t | o.R ≤ ‖o.inv (r.tip t)‖}
def cut (o : Opening) (r : Radial) :=
  Curve.ofFun (fun t => pt (o.inv (r.tip ((o.time r : ℝ)*t).toNNReal)))

def reference (o : Opening) (q : ℝ) :=
  (paired q o.word).map (fun x =>
    (x.1.through (outerCircle o.R),restrictField (hCap (2*o.R)) x.2))

def Law (o : Opening) (q : ℝ) (J : Measure (Curve × Fld (hCap (2*o.R)))) :=
  Equivalent J (o.reference q) ∧
    ∃ G : Fld (hCap (2*o.R)) → Curve, Measurable G ∧
      (∀ᵐ x ∂J, G x.2 = x.1) ∧ ∀ᵐ x ∂o.reference q, G x.2 = x.1

def graph (o : Opening) (q b C : ℝ) (J : Measure DiskPair) :=
  (∀ᵐ x ∂J, ‖o.inv (x.1.tip (o.time x.1))‖ = o.R) ∧
    o.Law q (J.map fun x => (o.cut x.1,o.localField q b C x.2))

end Opening

end IGBlueprint
