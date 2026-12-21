import IGBlueprint.S76QuantumData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
attribute [local instance] quantumQ._proof_1
/-- The area statement uses a Dirichlet patch. The boundary
statement uses the reflected Neumann patch, realized as the
symmetrized Dirichlet field with doubled covariance. -/
theorem n76_1 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    QuantumReadingsMeasurable γ ∧
    (∀ U : Window, IsOpen (points U) → Bornology.IsBounded (points U) →
      ∀ᵐ h ∂gffLaw U 0,
        let μ := areaLimit γ h
        CirclePatch h (points U) ∧ AreaLimit γ h μ ∧ diffuseSupport (points U) μ ∧
        ∀ (V : Window) (F : ℂ → ℂ) (v : ℂ → ℝ),
          DifferentiableOn ℂ F (points V) → InjOn F (points V) →
          F '' points V ⊆ points U → ContinuousOn v (points U) →
          let g := pullAdd V F
            (fun z => v (F z)+quantumQ γ*Real.log ‖deriv F z‖) h
          let ν := areaLimit γ g
          CirclePatch g (points V) ∧ AreaLimit γ g ν ∧ diffuseSupport (points V) ν ∧
          ν.map F = (weight μ (fun z => Real.exp (γ*v z))).restrict
            (F '' points V)) ∧
    (∀ᵐ h ∂gffLaw dWin 0,
      let G := reflectedDisk h
      let I := Ioo (-1 : ℝ) 1
      let ν := lengthLimit γ I G
      CirclePatch G (Complex.ofReal '' I) ∧ LengthLimit γ I G ν ∧ diffuseSupport I ν ∧
        ∀ (J : Set ℝ) (f : ℝ → ℝ) (F : ℂ → ℂ) (W : Window),
          IsOpen J → (∀ t ∈ J, (t : ℂ) ∈ points W ∧ F (t : ℂ) = (f t : ℂ)) →
          DifferentiableOn ℂ F (points W) → InjOn F (points W) →
          f '' J ⊆ I →
          let V := win (points W ∩ F ⁻¹' points dWin)
          let h' := pullAdd V F (fun z => quantumQ γ*Real.log ‖deriv F z‖) G
          let ν' := lengthLimit γ J h'
          CirclePatch h' (Complex.ofReal '' J) ∧ LengthLimit γ J h' ν' ∧ diffuseSupport J ν' ∧
          ν'.map f = ν.restrict (f '' J)) := by
  sorry

def smoothedMedianAt (μ : Measure ℂ) (x : ℝ) :=
  (μ.map Complex.re).conv (ProbabilityTheory.gaussianReal 0 1) (Iic x) = μ univ / 2

def smoothedMedian (μ : Measure ℂ) := smoothedMedianAt μ 0

structure QuantumBead where
  openDisk : Region
  strip : SphereMap
  field : Fld quantumStrip
  bank : Side → ℝ → ℝ

instance : MeasurableSpace QuantumBead := observed fun b : QuantumBead =>
  (b.strip,b.field,b.bank)

def QuantumBead.upper (_ : QuantumBead) (s : Side) := decide (s = .left)
def QuantumBead.interval (_ : QuantumBead) (_ : Side) : Set ℝ := univ

def QuantumBead.shoreField (B : QuantumBead) (s : Side) := stripShore B.field s

def QuantumBead.length (B : QuantumBead) (γ : ℝ) (s : Side) :=
  stripLengthLimit γ (B.shoreField s)

def alongShore (γ : ℝ) (D : ℕ → QuantumBead) (s : Side) :=
  Measure.sum fun n => ((D n).length γ s).map ((D n).bank s)

def repeatedTimes (A : Curve) := {t ∈ unitInterval | A.run t ∈ A.multiple}

def beadProjection (A : Curve) (w : ℂ) : Sph :=
  pt (Complex.exp (if A.start = pole then -w else w))

def beadWall (p : ℝ → ℂ) (s : Side) (t : ℝ) :=
  if s = .left then p t + fullTurn * Complex.I else p t

/-- Both walls run from the entrance to the exit in the lifted strip. -/
def QuantumBead.geometry (B : QuantumBead) (A : Curve) :=
  ((A.start = pt 0 ∧ A.finish = pole) ∨ (A.start = pole ∧ A.finish = pt 0)) ∧
  ∃ (p : ℝ → ℂ) (a b : Side → ℝ) (U : Set ℂ) (F : SphereMap),
    ContinuousOn p (Ioo 0 1) ∧ InjOn p (Ioo 0 1) ∧
    (∀ t ∈ Ioo 0 1, beadProjection A (p t) = A.run t) ∧
    (∀ s, 0 < a s ∧ a s < b s ∧ b s < 1) ∧
    let enter := beadWall p .right (a .right)
    let leave := beadWall p .right (b .right)
    enter = beadWall p .left (a .left) ∧ leave = beadWall p .left (b .left) ∧
    (∀ s, Disjoint (beadWall p s '' Ioo (a s) (b s)) (beadWall p s.opp '' Ioo 0 1)) ∧
    StripChart F (pt '' U) (pt enter) (pt leave) ∧
    BijOn (beadProjection A) U B.openDisk ∧ B.openDisk ∈ componentsOf A.traceᶜ ∧
    (∀ z ∈ closure stripArea,
      B.strip (pt z) = beadProjection A (value (F (pt (Complex.exp z))))) ∧
    ∀ s, ∃ u : ℝ → ℝ, Continuous u ∧ StrictMono u ∧ range u = Ioo (a s) (b s) ∧
      (∀ y, B.bank s y = u (if s = .left then -y else y)) ∧
      ∀ x : ℝ, F (pt (Complex.exp ((x:ℂ) + (if s = .left then π else 0)*Complex.I))) =
        pt (beadWall p s (u x))

def centeredStrip (γ : ℝ) (k : Fld quantumStrip) :=
  let μ := areaLimit γ k
  AreaLimit γ k μ ∧ μ univ ∈ Ioo 0 ⊤ ∧ smoothedMedian μ

def StripReadings (γ : ℝ) (k : Fld quantumStrip) :=
  let μ := areaLimit γ k
  CirclePatch k (points quantumStrip) ∧
  AreaLimit γ k μ ∧ diffuseSupport (points quantumStrip) μ ∧ μ univ ∈ Ioo 0 ⊤ ∧
  ∀ s : Side,
    let g := stripShore k s
    let ν := stripLengthLimit γ g
    InwardPatch g ∧ StripLengthLimit γ g ν ∧ diffuseSupport univ ν ∧ ν univ ∈ Ioo 0 ⊤

def QuantumBead.pullsField (B : QuantumBead) (γ : ℝ) (A : Curve) (h : PlaneField) :=
  B.geometry A ∧
    PullAdd (localCoord B.strip) (fun z => quantumQ γ*Real.log ‖deriv (localCoord B.strip) z‖)
      h B.field

def QuantumBead.resolve (B : QuantumBead) (γ : ℝ) (A : Curve) (h : PlaneField) :=
  B.pullsField γ A h ∧ centeredStrip γ B.field

def resolvesBeads (γ : ℝ) (A : Curve) (h : PlaneField) (D : ℕ → QuantumBead) :=
  Function.Injective (fun n => (D n).openDisk) ∧
  (∀ n, (D n).resolve γ A h) ∧
  range (fun n => (D n).openDisk) = componentsOf A.traceᶜ

def planeUnitPinned (γ W : ℝ) (P : Measure PlaneField) :=
  IsProbabilityMeasure P ∧
    ∀ φ : PlaneTest, mass φ = 0 →
      (∫ h, cis (h φ) ∂P) = charGaussian
        (∫ z, -(quantumQ γ-W/(2*γ))*Real.log ‖z‖*φ z) (planeCov φ φ)

def thinInwardLaw (γ W : ℝ) := (wpTrace (γ^2) (W-2) 0).map (fun A => A.map invert)
def zipperOrientedLaw (γ W : ℝ) := (thinInwardLaw γ W).map Curve.rev

theorem n76_2 (γ W : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : W ∈ Ioo 0 (γ^2/2))
    (P : Measure PlaneField) (hP : planeUnitPinned γ W P) :
    ∀ᵐ x ∂(thinInwardLaw γ W).prod P,
      (∀ B : QuantumBead, B.pullsField γ x.1 x.2 → StripReadings γ B.field) ∧
      (∃ D, resolvesBeads γ x.1 x.2 D) ∧
      ∀ D : ℕ → QuantumBead, resolvesBeads γ x.1 x.2 D →
        (∀ n s, StripLengthLimit γ ((D n).shoreField s) ((D n).length γ s) ∧
          ∀ y : ℝ, (D n).length γ s {y} = 0) →
        alongShore γ D .left = alongShore γ D .right ∧
          ∀ s, alongShore γ D s (repeatedTimes x.1) = 0 := by
  sorry

end IGBlueprint
