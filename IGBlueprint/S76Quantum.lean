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
    (fun z => ε ^ (γ^2/2)*Real.exp (γ*fieldCircle h z ε))

def localLength (γ : ℝ) (I : Set ℝ) (g : PlaneField) (ε : ℝ) :=
  weight (volume.restrict I)
    (fun x => ε ^ (γ^2/4)*Real.exp (γ*fieldCircle g (x : ℂ) ε/2))

def AreaLimit {U : Window} (γ : ℝ) (h : Fld U) := vagueLocal (points U) (localArea γ h)
def LengthLimit (γ : ℝ) (I : Set ℝ) (g : PlaneField) := vagueLocal I (localLength γ I g)

def areaLimit {U : Window} (γ : ℝ) (h : Fld U) :=
  Classical.epsilon (AreaLimit γ h)

def lengthLimit (γ : ℝ) (I : Set ℝ) (g : PlaneField) :=
  Classical.epsilon (LengthLimit γ I g)

/-- The area statement uses a Dirichlet patch. The boundary
statement uses the reflected Neumann patch, realized as the
symmetrized Dirichlet field with doubled covariance. -/
theorem n76_1 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    (∀ U : Window, IsOpen (points U) → Bornology.IsBounded (points U) →
      ∀ᵐ h ∂gffLaw U 0,
        let μ := areaLimit γ h
        AreaLimit γ h μ ∧ diffuseSupport (points U) μ ∧
        ∀ (V : Window) (F : ℂ → ℂ) (v : ℂ → ℝ),
          DifferentiableOn ℂ F (points V) → InjOn F (points V) →
          F '' points V ⊆ points U → ContinuousOn v (points U) →
          let g := pullAdd V F
            (fun z => v (F z)+quantumQ γ*Real.log ‖deriv F z‖) h
          let ν := areaLimit γ g
          AreaLimit γ g ν ∧ ν.map F = (weight μ (fun z => Real.exp (γ*v z))).restrict
            (F '' points V)) ∧
    (∀ᵐ h ∂gffLaw dWin 0,
      let g := pullAdd (⊤ : Window) id (fun _ => 0) h
      let G := (Real.sqrt 2)⁻¹ •
        (g + pullAdd (⊤ : Window) star (fun _ => 0) g)
      let I := Ioo (-1 : ℝ) 1
      let ν := lengthLimit γ I G
      LengthLimit γ I G ν ∧ diffuseSupport I ν ∧
        ∀ (J : Set ℝ) (f : ℝ → ℝ) (F : ℂ → ℂ) (W : Window),
          IsOpen J → (∀ t ∈ J, (t : ℂ) ∈ points W ∧ F (t : ℂ) = (f t : ℂ)) →
          DifferentiableOn ℂ F (points W) → InjOn F (points W) →
          f '' J ⊆ I →
          let h' := pullAdd (⊤ : Window) F (fun z => quantumQ γ*Real.log ‖deriv F z‖) G
          let ν' := lengthLimit γ J h'
          LengthLimit γ J h' ν' ∧ ν'.map f = ν.restrict (f '' J)) := by
  sorry

structure QuantumBead where
  openDisk : Region
  strip : SphereMap
  field : PlaneField
  bank : Side → ℝ → ℝ
  upper : Side → Bool
  interval : Side → Set ℝ

instance : MeasurableSpace QuantumBead := observed fun b : QuantumBead =>
  (b.strip,b.field,b.bank,b.upper,b.interval)

def QuantumBead.shoreField (B : QuantumBead) (s : Side) :=
  if B.upper s then pullAdd (⊤ : Window) (fun z => π*Complex.I - z) (fun _ => 0) B.field
  else B.field

def QuantumBead.length (B : QuantumBead) (γ : ℝ) (s : Side) :=
  lengthLimit γ (B.interval s) (B.shoreField s)

def alongShore (γ : ℝ) (D : ℕ → QuantumBead) (s : Side) :=
  Measure.sum fun n => ((D n).length γ s).map ((D n).bank s)

def repeatedTimes (A : Curve) := {t ∈ unitInterval | A.run t ∈ A.multiple}

def stripArea : Set ℂ := {z | 0 < z.im ∧ z.im < π}

def smoothedMedianAt (μ : Measure ℂ) (x : ℝ) :=
  (μ.map Complex.re).conv (ProbabilityTheory.gaussianReal 0 1) (Iic x) = μ univ / 2

def smoothedMedian (μ : Measure ℂ) := smoothedMedianAt μ 0

def QuantumBead.resolve (B : QuantumBead) (γ : ℝ) (A : Curve) (h : PlaneField) :=
  Extended B.strip (pt '' stripArea) B.openDisk ∧
    (∀ s, StrictMonoOn (B.bank s) (B.interval s) ∧
      ∀ y ∈ B.interval s, A.run (B.bank s y) =
        B.strip (pt ((if B.upper s then -y else y)+
          (if B.upper s then π else 0)*Complex.I))) ∧
    B.field = pullAdd (⊤ : Window) (localCoord B.strip)
      (fun z => quantumQ γ*Real.log ‖deriv (localCoord B.strip) z‖) h ∧
    smoothedMedian (areaLimit γ (restrictField (win stripArea) B.field))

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
      ∀ D : ℕ → QuantumBead,
        Function.Injective (fun n => (D n).openDisk) →
        (∀ n, (D n).resolve γ x.1 x.2) →
        range (fun n => (D n).openDisk) = componentsOf (univ \ x.1.trace) →
        (∀ n s, LengthLimit γ ((D n).interval s) ((D n).shoreField s) ((D n).length γ s) ∧
          diffuseSupport ((D n).interval s) ((D n).length γ s)) →
        alongShore γ D .left = alongShore γ D .right ∧
          ∀ s, alongShore γ D s (repeatedTimes x.1) = 0 := by
  sorry

end IGBlueprint
