import IGBlueprint.S75Winding
import IGBlueprint.S29Lifts
import IGBlueprint.S26Counterexample

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def quantumQ (γ : ℝ) := 2/γ+γ/2

def radialMollifier (z : ℂ) :=
  if ‖z‖ < 1 then Real.exp (-(1-‖z‖^2)⁻¹) else 0

def circleTest {U : Window} (z : ℂ) (r : ℝ) (n : ℕ) :=
  let ε : ℝ := (n+1 : ℝ)⁻¹
  let C := ∫ w : ℂ, radialMollifier w
  asTest U fun w => Real.circleAverage
    (fun v => radialMollifier ((w-v)/ε)/(C*ε^2)) z r

def fieldCircle {U : Window} (h : Fld U) (z : ℂ) (r : ℝ) :=
  limUnder atTop (fun n => h (circleTest (U := U) z r n))

def scalarLimit (a : ℕ → ℝ) : ℝ :=
  if h : ∃ v, Tendsto a atTop (𝓝 v) then h.choose else 0

def circleTerm {U : Window} (h : Fld U) (z : ℂ) (r : ℝ) (n : ℕ) :=
  if 0 < r ∧ Metric.closedBall z (r + ((n:ℝ)+1)⁻¹) ⊆ points U then
    h (circleTest (U := U) z r n)
  else 0

def quantumCircle {U : Window} (h : Fld U) (z : ℂ) (r : ℝ) :=
  scalarLimit (circleTerm h z r)

/-- The radius bound is common to all centers in K. The sequence here
uses the actual pairings, which agree with circleTerm for all large n. -/
def CirclePatch {U : Window} (h : Fld U) (Z : Set ℂ) :=
  ∀ K ⊆ Z, IsCompact K → ∃ δ : ℝ, 0 < δ ∧
    ContinuousOn (fun p : ℂ × ℝ => quantumCircle h p.1 p.2) (K ×ˢ Ioo 0 δ) ∧
    ∀ z ∈ K, ∀ r ∈ Ioo 0 δ, Metric.closedBall z r ⊆ points U ∧
      Tendsto (fun n => h (circleTest (U := U) z r n)) atTop (𝓝 (quantumCircle h z r))

def vagueLocal {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (U : Set X) (m : ℝ → Measure X) (μ : Measure X) :=
  μ Uᶜ = 0 ∧ (∀ B ⊆ U, IsCompact B → μ B < ⊤) ∧
    ∀ f : X → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ U →
      Tendsto (fun ε => ∫ x, f x ∂m ε) (𝓝[>] (0 : ℝ)) (𝓝 (∫ x, f x ∂μ))

def diffuseSupport {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (U : Set X) (m : Measure X) :=
  (∀ x, m {x} = 0) ∧ ∀ B ⊆ U, IsOpen B → B.Nonempty → 0 < m B

def localArea {U : Window} (γ : ℝ) (h : Fld U) (ε : ℝ) :=
  weight (volume.restrict {z | Metric.closedBall z ε ⊆ points U})
    (fun z => ε ^ (γ^2/2)*Real.exp (γ*quantumCircle h z ε))

def localLength {U : Window} (γ : ℝ) (I : Set ℝ) (g : Fld U) (ε : ℝ) :=
  weight (volume.restrict {x ∈ I | Metric.closedBall (x : ℂ) ε ⊆ points U})
    (fun x => ε ^ (γ^2/4)*Real.exp (γ*quantumCircle g (x : ℂ) ε/2))

def AreaLimit {U : Window} (γ : ℝ) (h : Fld U) := vagueLocal (points U) (localArea γ h)
def LengthLimit {U : Window} (γ : ℝ) (I : Set ℝ) (g : Fld U) := vagueLocal I (localLength γ I g)

def dyadicVague {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (U : Set X) (m : ℝ → Measure X) (μ : Measure X) :=
  μ Uᶜ = 0 ∧ (∀ B ⊆ U, IsCompact B → μ B < ⊤) ∧
    (∀ B ⊆ U, IsCompact B → ∀ᶠ n : ℕ in atTop, m ((2:ℝ)^n)⁻¹ B < ⊤) ∧
    ∀ f : X → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ U →
      Tendsto (fun n : ℕ => ∫ x, f x ∂m ((2:ℝ)^n)⁻¹) atTop (𝓝 (∫ x, f x ∂μ))

def dyadicMeasure {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (U : Set X) (m : ℝ → Measure X) : Measure X :=
  if h : ∃ μ, dyadicVague U m μ then h.choose else 0

def areaLimit {U : Window} (γ : ℝ) (h : Fld U) :=
  dyadicMeasure (points U) (localArea γ h)

def lengthLimit {U : Window} (γ : ℝ) (I : Set ℝ) (g : Fld U) :=
  dyadicMeasure I (localLength γ I g)

def reflectedDisk (h : Fld dWin) : Fld dWin :=
  Classical.epsilon fun G : Fld dWin => ∀ φ : Test dWin,
    G φ = (h φ + h (asTest dWin (fun z => φ (star z)))) / Real.sqrt 2

def stripArea : Set ℂ := {z | 0 < z.im ∧ z.im < π}
def quantumStrip := win stripArea

def stripShore (g : Fld quantumStrip) (s : Side) :=
  if s = .left then pullAdd quantumStrip (fun z => π*Complex.I - z) (fun _ => 0) g
  else g

def inwardTerm (g : Fld quantumStrip) (y ε : ℝ) (n j : ℕ) :=
  if ε ∈ Ioo (0:ℝ) 1 then
    2 * g (asTest quantumStrip fun w =>
      Real.smoothTransition ((j:ℝ)*w.im-1) * circleTest (U := ⊤) (y:ℂ) ε n w)
  else 0

def inwardInner (g : Fld quantumStrip) (y ε : ℝ) (n : ℕ) :=
  scalarLimit (inwardTerm g y ε n)

def inwardAverage (g : Fld quantumStrip) (y ε : ℝ) :=
  scalarLimit (inwardInner g y ε)

def InwardConverges (g : Fld quantumStrip) (y ε : ℝ) :=
  (∀ᶠ n : ℕ in atTop, Tendsto (inwardTerm g y ε n) atTop (𝓝 (inwardInner g y ε n))) ∧
    Tendsto (inwardInner g y ε) atTop (𝓝 (inwardAverage g y ε))

def InwardPatch (g : Fld quantumStrip) :=
  ∀ K : Set ℝ, IsCompact K → ∃ δ ∈ Ioc (0:ℝ) 1,
    ContinuousOn (fun p : ℝ × ℝ => inwardAverage g p.1 p.2) (K ×ˢ Ioo 0 δ) ∧
    ∀ y ∈ K, ∀ ε ∈ Ioo 0 δ, InwardConverges g y ε

def stripLengthApprox (γ : ℝ) (g : Fld quantumStrip) (ε : ℝ) : Measure ℝ :=
  if ε ∈ Ioo (0:ℝ) 1 then
    weight volume (fun y => ε ^ (γ^2/4)*Real.exp (γ*inwardAverage g y ε/2))
  else 0

def StripLengthLimit (γ : ℝ) (g : Fld quantumStrip) :=
  vagueLocal univ (stripLengthApprox γ g)

def stripLengthLimit (γ : ℝ) (g : Fld quantumStrip) :=
  dyadicMeasure univ (stripLengthApprox γ g)

def QuantumReadingsMeasurable (γ : ℝ) :=
  Measurable reflectedDisk ∧
  (∀ U : Window,
    (∀ n, Measurable (fun p : Fld U × ℂ × ℝ => circleTerm p.1 p.2.1 p.2.2 n)) ∧
    Measurable (fun p : Fld U × ℂ × ℝ => quantumCircle p.1 p.2.1 p.2.2) ∧
    MeasurableSet {p : Fld U × ℂ × ℝ | 0 < p.2.2 ∧
      Metric.closedBall p.2.1 p.2.2 ⊆ points U ∧
      Tendsto (circleTerm p.1 p.2.1 p.2.2) atTop (𝓝 (quantumCircle p.1 p.2.1 p.2.2))} ∧
    Measurable (areaLimit (U := U) γ) ∧
    ∀ I : Set ℝ, IsOpen I → Measurable (lengthLimit (U := U) γ I)) ∧
  (∀ s, Measurable (fun g : Fld quantumStrip => stripShore g s)) ∧
  (∀ n j, Measurable (fun p : Fld quantumStrip × ℝ × ℝ => inwardTerm p.1 p.2.1 p.2.2 n j)) ∧
  (∀ n, Measurable (fun p : Fld quantumStrip × ℝ × ℝ => inwardInner p.1 p.2.1 p.2.2 n)) ∧
  Measurable (fun p : Fld quantumStrip × ℝ × ℝ => inwardAverage p.1 p.2.1 p.2.2) ∧
  MeasurableSet {p : Fld quantumStrip × ℝ × ℝ | p.2.2 ∈ Ioo (0:ℝ) 1 ∧
    InwardConverges p.1 p.2.1 p.2.2} ∧
  Measurable (stripLengthLimit γ)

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
