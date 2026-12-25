import IGBlueprint.S76LimitData
import IGBlueprint.Lib.N76_5Facts

/-! The steps of the proof of Lemma 76.5 itself, (4) to (8), as statements; nothing here is proved.
They use the four statements of `N76_5Facts` (prefix continuity, exhausting loops, agreement on the
initial side, agreement on the tail). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.N765

/-- The hypotheses of `n76_5`, without the bump function. -/
structure Setup (γ W : ℝ) (P : Measure (C(ℝ, ℝ) × PlaneField))
    (D : (Curve × C(ℝ, ℝ) × PlaneField) → BeadSequence) (q : ℝ → ℝ × ℝ → ℝ) (K : (ℝ × ℝ) → Measure Curve) : Prop where
  hγ : γ ∈ Ioo 0 2
  hW : W ∈ Ioo 0 (γ^2/2)
  hP : thinCone γ W P
  hD : AEMeasurable D ((zipperOrientedLaw γ W).prod P)
  hWeld : ∀ᵐ x ∂(zipperOrientedLaw γ W).prod P, weldedSeam γ (D x) x.1
  hField : ∀ᵐ x ∂(zipperOrientedLaw γ W).prod P, ∀ n, ((D x n).2).resolve γ x.1 x.2.2
  hLaw : quantumWedge γ W (((zipperOrientedLaw γ W).prod P).map D)
  hq : hasBeadDensities γ (((zipperOrientedLaw γ W).prod P).map D) q
  hK : ∀ T ℓ, T ∈ Icc 1 2 → ℓ ∈ Icc 1 2 →
    ∃ R A, bridgeBeads γ T ℓ (((zipperOrientedLaw γ W).prod P).map D) q R ∧
      K (T,ℓ) = R.map A ∧ ∀ᵐ X ∂ R, diagonalWeld γ ℓ X T (A X)

def square : Set (ℝ × ℝ) := Icc 1 2 ×ˢ Icc 1 2

/-- The density of the mixing variables `(T,ℓ)`. -/
def mixing (q : ℝ → ℝ × ℝ → ℝ) : Measure (ℝ × ℝ) :=
  normalize (weight (volume.restrict square) (fun u => q u.1 (u.2,u.2)))

/-- The cone sample with an independent uniform length mark. -/
def marked (γ W : ℝ) (P : Measure (C(ℝ, ℝ) × PlaneField)) : Measure MarkedConeSample :=
  ((zipperOrientedLaw γ W).prod P).prod (normalize (volume.restrict (Icc (1 : ℝ) 2)))

def event (γ r : ℝ) (D : (Curve × C(ℝ, ℝ) × PlaneField) → BeadSequence) : Set MarkedConeSample :=
  {x | smallBead γ r (D x.1) x.2}

/-- The marked sample conditioned on the event. -/
def conditioned (γ W : ℝ) (P : Measure (C(ℝ, ℝ) × PlaneField))
    (D : (Curve × C(ℝ, ℝ) × PlaneField) → BeadSequence) (r : ℝ) : Measure MarkedConeSample :=
  normalize ((marked γ W P).restrict (event γ r D))

/-- The bead `n` qualifies in the event of `smallBead`. -/
def beadAt (γ r : ℝ) (D : BeadSequence) (ℓ : ℝ) (n : ℕ) : Prop :=
  let δ := Real.exp (-γ*r/2)
  let T := (D n).1
  let z := beadTotals γ D (Ioo 0 T)
  let B := (D n).2
  let j := (B.length γ .left univ).toReal
  let k := (B.length γ .right univ).toReal
  T ∈ Icc 1 2 ∧ (ℓ-z.1)/δ ∈ Ioo 1 2 ∧ (z.2-ℓ)/δ ∈ Ioo 0 (1/2) ∧ j/δ ∈ Ioo 4 5 ∧ k/δ ∈ Ioo 8 9

example (γ r : ℝ) (D : BeadSequence) (ℓ : ℝ) : smallBead γ r D ℓ ↔ ∃ n, beadAt γ r D ℓ n := Iff.rfl

/-- The time of a qualifying bead (there is at most one when the clocks increase). -/
def beadTime (γ r : ℝ) (D : BeadSequence) (ℓ : ℝ) : ℝ := (D (Classical.epsilon (beadAt γ r D ℓ))).1

/-- The mixing variables and the prefix of the beads through `κ T`. -/
def markedPrefix (γ r κ : ℝ) (D : (Curve × C(ℝ, ℝ) × PlaneField) → BeadSequence) (x : MarkedConeSample) :
    (ℝ × ℝ) × Measure (ℝ × Fld quantumStrip) :=
  ((beadTime γ r (D x.1) x.2, x.2), bridgeConfiguration (κ * beadTime γ r (D x.1) x.2) (D x.1))

/-- The same pair for the diagonal bridge, the mixing variables drawn from `mixing q`. -/
def diagonalPrefix (γ κ : ℝ) (B : Measure BeadSequence) (q : ℝ → ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    Measure ((ℝ × ℝ) × Measure (ℝ × Fld quantumStrip)) :=
  ((weight B (prefixDensity γ q p.1 (κ*p.1) (p.2,p.2))).map (bridgeConfiguration (κ*p.1))).map (Prod.mk p)

def PrefixesConverge (γ W : ℝ) (P : Measure (C(ℝ, ℝ) × PlaneField))
    (D : (Curve × C(ℝ, ℝ) × PlaneField) → BeadSequence) (q : ℝ → ℝ × ℝ → ℝ) : Prop :=
  ∀ κ ∈ Ioo (0 : ℝ) 1,
    (∀ᶠ r in atTop, AEMeasurable (markedPrefix γ r κ D) (conditioned γ W P D r)) ∧
    AEMeasurable (diagonalPrefix γ κ (((zipperOrientedLaw γ W).prod P).map D) q) (mixing q) ∧
    Tendsto (fun r => tv ((conditioned γ W P D r).map (markedPrefix γ r κ D))
      (Measure.bind (mixing q) (diagonalPrefix γ κ (((zipperOrientedLaw γ W).prod P).map D) q))) atTop (𝓝 0)

/-- The part of `n76_4` used below: a choice of diagonal welds is measurable. -/
def Stmt76_4 : Prop := ∀ (γ W T ℓ : ℝ), γ ∈ Ioo 0 2 → W ∈ Ioo 0 (γ^2/2) → T ∈ Icc 1 2 → ℓ ∈ Icc 1 2 →
  ∀ (P : Measure BeadSequence) (q : ℝ → ℝ × ℝ → ℝ), quantumWedge γ W P → hasBeadDensities γ P q →
  ∀ R, bridgeBeads γ T ℓ P q R → ∀ A : BeadSequence → Curve, (∀ᵐ D ∂R, diagonalWeld γ ℓ D T (A D)) →
    AEMeasurable A R

/-- (4) The kernel of the diagonal welds is measurable on the square. -/
def KernelMeasurable : Prop := Stmt76_4 → ∀ γ W P D q K, Setup γ W P D q K →
  PrefixContinuity → ExhaustingLoops → InitialSideAgreement →
  ∃ L : ℝ × ℝ → Measure Curve, Measurable L ∧ EqOn L K square

/-- (5) Poisson compensation: the probability of the event. -/
def MarkProbability : Prop := ∀ γ W P D q K, Setup γ W P D q K →
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ r in atTop,
    c*(Real.exp (-γ*r/2))^(1+2*W/γ^2) ≤ (marked γ W P (event γ r D)).toReal ∧
    (marked γ W P (event γ r D)).toReal ≤ C*(Real.exp (-γ*r/2))^(1+2*W/γ^2)

/-- (6) The marked prefix converges in total variation to the diagonal bridge. -/
def MarkedPrefixLimit : Prop := ∀ γ W P D q K, Setup γ W P D q K → PrefixContinuity →
  PrefixesConverge γ W P D q

/-- (7) Directed convergence of the normalized seam. -/
def SeamLimit : Prop := ∀ γ W P D q K, Setup γ W P D q K → ExhaustingLoops → InitialSideAgreement →
  PrefixesConverge γ W P D q →
  (∃ L : ℝ × ℝ → Measure Curve, Measurable L ∧ EqOn L K square) → Stmt76_4 →
  WeakFor Curve.fd atTop
    (fun r => (conditioned γ W P D r).map (fun x => markNormalized γ (D x.1) x.1.1 x.2))
    (Measure.bind (mixing q) K)

def nearBound (γ C : ℝ) (φ : ℝ → ℝ) (D : BeadSequence) (x : MarkedConeSample) : Prop :=
  let m := -Real.log ‖value (x.1.1.run (markClock γ D (x.2/2)))‖
  ∀ y ∈ Icc (m-1) (m+1), |smoothedAxis φ x.1.2.1 y| ≤ C

def farBound (γ r C : ℝ) (φ : ℝ → ℝ) (D : BeadSequence) (x : MarkedConeSample) : Prop :=
  let m := -Real.log ‖value (x.1.1.run (markClock γ D (x.2/2)))‖
  ∃ a < m-4, ∀ y ∈ Icc a (a+1), |smoothedAxis φ x.1.2.1 y+r| ≤ C ∧
    |shoreClock γ D .left (x.1.1.firstRadius (Real.exp (-y)))-x.2| ≤ C*Real.exp (-γ*r/2)

example (γ r C : ℝ) (φ : ℝ → ℝ) (D : BeadSequence) (x : MarkedConeSample) :
    beadBounds γ r C φ D x ↔ nearBound γ C φ D x ∧ farBound γ r C φ D x := Iff.rfl

def Bump (φ : ℝ → ℝ) : Prop := ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ (∀ x, 0 ≤ φ x) ∧
  HasCompactSupport φ ∧ tsupport φ ⊆ Ioo 0 1 ∧ ∫ x, φ x = 1

/-- (8a) The field bound around the mark. -/
def NearFieldBound : Prop := ∀ γ W P D q K, Setup γ W P D q K → ExhaustingLoops → InitialSideAgreement →
  PrefixesConverge γ W P D q → ∀ φ, Bump φ → ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ C > 0, ∀ᶠ r in atTop,
    conditioned γ W P D r {x | ¬ nearBound γ C φ (D x.1) x} ≤ ENNReal.ofReal ε

/-- (8b) The interval further out. -/
def FarFieldBound : Prop := ∀ γ W P D q K, Setup γ W P D q K → TailAgreement →
  ∀ φ, Bump φ → ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ C > 0, ∀ᶠ r in atTop,
    conditioned γ W P D r {x | ¬ farBound γ r C φ (D x.1) x} ≤ ENNReal.ofReal ε

end IGBlueprint.N765
