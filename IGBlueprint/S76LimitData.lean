import IGBlueprint.S76WeldingData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
abbrev MarkedConeSample := (Curve × C(ℝ, ℝ) × PlaneField) × ℝ

def smallBead (γ r : ℝ) (D : BeadSequence) (ℓ : ℝ) :=
  let δ := Real.exp (-γ*r/2)
  ∃ n, let T := (D n).1
       let z := beadTotals γ D (Ioo 0 T)
       let B := (D n).2
       let j := (B.length γ .left univ).toReal
       let k := (B.length γ .right univ).toReal
       T ∈ Icc 1 2 ∧ (ℓ-z.1)/δ ∈ Ioo 1 2 ∧ (z.2-ℓ)/δ ∈ Ioo 0 (1/2) ∧
         j/δ ∈ Ioo 4 5 ∧ k/δ ∈ Ioo 8 9

def markClock (γ : ℝ) (D : BeadSequence) (ℓ : ℝ) :=
  sInf {t ∈ unitInterval | ℓ ≤ shoreClock γ D .left t}

def markNormalized (γ : ℝ) (D : BeadSequence) (A : Curve) (ℓ : ℝ) :=
  A.map (atInfinity (fun z => z / value (A.run (markClock γ D (ℓ/2)))))

def smoothedAxis (φ H : ℝ → ℝ) (x : ℝ) := ∫ v in (0 : ℝ)..1, φ v*H (x+v)

def beadBounds (γ r C : ℝ) (φ : ℝ → ℝ) (D : BeadSequence) (x : MarkedConeSample) :=
  let A := x.1.1
  let H := smoothedAxis φ x.1.2.1
  let ℓ := x.2
  let m := -Real.log ‖value (A.run (markClock γ D (ℓ/2)))‖
  let δ := Real.exp (-γ*r/2)
  (∀ y ∈ Icc (m-1) (m+1), |H y| ≤ C) ∧
    ∃ a < m-4, ∀ y ∈ Icc a (a+1),
      |H y+r| ≤ C ∧ |shoreClock γ D .left (A.firstRadius (Real.exp (-y)))-ℓ| ≤ C*δ

def Curve.argLift (A : Curve) (θ : ℝ → ℝ) :=
  ContinuousOn θ (Ioo 0 1) ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, A.run t ≠ pole ∧ A.run t ≠ pt 0 ∧
      cis (θ t) = value (A.run t)/‖value (A.run t)‖

def roundedTurns (A : Curve) (θ : ℝ → ℝ) (j k : ℝ) : ℤ :=
  ⌊(θ (A.firstRadius k)-θ (A.lastRadius j))/fullTurn⌋

def logReverse (A : Curve) := A.rev.map (atInfinity Neg.neg)

def windingIncrement (A : Curve) (θ : ℝ → ℝ) (n : ℕ) :=
  θ (A.lastRadius (Real.exp n))-θ (A.firstRadius (Real.exp (-(n : ℝ))))

def windingReadout (A : Curve) (n : ℕ) :=
  windingIncrement A (Classical.epsilon A.argLift) n

def occupiedBetween (f : SphereMap) (a b : Curve) :=
  ∃ U : Region,
    frontier U = a.trace ∪ b.trace ∧
      f (pt 0) = a.finish ∧ f pole = a.start ∧
      IsUniformization (pt ∘ unpack ∘ f) half (pt '' (unpack '' U)) ∧
      BijOn f (closure half) (closure U) ∧ ContinuousOn f (closure half)

def Radial.firstRadius (X : Radial) (r : ℝ) :=
  sInf {t : ℝ≥0 | ‖X.tip t‖ = r}

def movedSlit (u : ℝ) (z : ℂ) := (z+u*Complex.I)/(1-u*Complex.I*z)
def slitConstant (d : ℝ) := (1+d)^2/(4*d)
def slitFrom (d u : ℝ) := movedSlit u '' (Complex.ofReal '' Icc d 1)

def normalizedSlit (d u : ℝ) :=
  Classical.epsilon fun f : SphereMap =>
    Extended f disc (pt '' (D \ slitFrom d u)) ∧ f (pt 0) = pt 0 ∧
      (deriv (localCoord f) 0).re > 0 ∧ (deriv (localCoord f) 0).im = 0

end IGBlueprint
