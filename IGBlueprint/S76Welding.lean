import Mathlib.Probability.Distributions.Poisson.Basic
import IGBlueprint.S76Quantum

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def killedDriftDensity (v m t x y : ℝ) :=
  let g := fun z : ℝ => Real.exp (-(z^2)/(2*v*t))/Real.sqrt (2*π*v*t)
  Real.exp ((m*(y-x)-m^2*t/2)/v)*(g (y-x)-g (y+x))

def positiveDriftDensity (v m t x y : ℝ) :=
  let H := fun z => 1-Real.exp (-2*m*z/v)
  if 0 < x then killedDriftDensity v m t x y * H y / H x
  else limUnder (𝓝[>] (0 : ℝ)) (fun a => killedDriftDensity v m t a y * H y / H a)

def PositiveDrift (v m : ℝ) (P : Measure (ℝ≥0 → ℝ)) :=
  IsProbabilityMeasure P ∧ (∀ᵐ X ∂P, Continuous X ∧ X 0 = 0 ∧ ∀ t > 0, 0 < X t) ∧
    ∀ s t : ℝ≥0, 0 < t →
      Given P (fun X u => X (min s u)) (fun X => X (s+t))
        (fun X => weight (volume.restrict (Ioi 0)) (positiveDriftDensity v m t (X s)))

def lateralKernel (height : ℝ) (periodic : Bool) (z w : ℂ) :=
  let a := if periodic then 1 else π/height
  let r := Real.exp (-a*|z.re-w.re|)
  let L := Real.log ‖1-(r : ℂ)*cis (a*(z.im-w.im))‖
  (-L) - (if periodic then 0 else Real.log ‖1-(r : ℂ)*cis (a*(z.im+w.im))‖)

def LateralLaw (U : Window) (height : ℝ) (periodic : Bool) (P : Measure (Fld U)) :=
  IsProbabilityMeasure P ∧ ∀ φ : Test U,
    (∫ h, cis (h φ) ∂P) = charGaussian 0
      (∫ z, ∫ w, lateralKernel height periodic z w * φ z * φ w)

def coneAxis (B X : ℝ≥0 → ℝ) (m x : ℝ) :=
  if 0 ≤ x then B x.toNNReal-m*x else X (-x).toNNReal

def cylinderChart (z : ℂ) := Complex.exp (-z.re+Complex.I*z.im)
def cylinderWindow := win {z : ℂ | z.im ∈ Ioo 0 fullTurn}

def thinCone (γ W : ℝ) (P : Measure ((ℝ → ℝ) × PlaneField)) :=
  let m := W/(2*γ)
  ∃ (B X : Measure (ℝ≥0 → ℝ)) (G : Measure (Fld cylinderWindow)),
    IsBrownianReal (fun t a => a t) B ∧ PositiveDrift 1 m X ∧
    LateralLaw cylinderWindow fullTurn true G ∧
    P.map Prod.fst = (B.prod X).map (fun b x => coneAxis b.1 b.2 m x) ∧
    Coupling (P.map fun a =>
      (a.1,pullAdd cylinderWindow cylinderChart
        (fun z => -quantumQ γ*z.re-a.1 z.re) a.2))
      (P.map Prod.fst) G ∧
    IndepFun (fun a => a.1) (fun a =>
      pullAdd cylinderWindow cylinderChart
        (fun z => -quantumQ γ*z.re-a.1 z.re) a.2) P

def quantumStrip := win stripArea

def centerDiskAtMedian (γ : ℝ) (h : Fld quantumStrip) :=
  let m := Classical.epsilon (smoothedMedianAt (areaLimit γ h))
  pullAdd quantumStrip (fun z => z+m) (fun _ => 0) h

def diskHeightLaw (γ W : ℝ) (N : Measure (Fld quantumStrip)) :=
  let m := γ/2-W/γ
  ∃ (X : Measure (ℝ≥0 → ℝ)) (G : Measure (Fld quantumStrip)),
    PositiveDrift 2 m X ∧ LateralLaw quantumStrip π false G ∧
    N = ((X.prod X).prod (G.prod (weight volume (fun c => Real.exp (-m*c))))).map
      (fun z => centerDiskAtMedian γ (z.2.1 + regular quantumStrip (fun u =>
        z.2.2-(if 0 ≤ u.re then z.1.1 u.re.toNNReal else z.1.2 (-u.re).toNNReal))))

abbrev BeadSequence := ℕ → ℝ × QuantumBead

def beadTotals (γ : ℝ) (D : BeadSequence) (A : Set ℝ) : ℝ × ℝ :=
  (∑' n, if (D n).1 ∈ A then (((D n).2.length γ .left) univ).toReal else 0,
   ∑' n, if (D n).1 ∈ A then (((D n).2.length γ .right) univ).toReal else 0)

def quantumWedge (γ W : ℝ) (P : Measure BeadSequence) :=
  IsProbabilityMeasure P ∧
    ∃ N : Measure (Fld quantumStrip), diskHeightLaw γ W N ∧
    (∀ᵐ D ∂P, Function.Injective (fun n => (D n).1) ∧
      ∀ n, 0 < (D n).1 ∧ ∀ s,
        LengthLimit γ ((D n).2.interval s) ((D n).2.shoreField s) ((D n).2.length γ s) ∧
          ((D n).2.length γ s) univ ∈ Ioo 0 ⊤) ∧
    ∀ (j : ℕ) (A : Fin j → Set (ℝ × Fld quantumStrip)),
      (∀ i, MeasurableSet (A i)) → Pairwise (fun i k => Disjoint (A i) (A k)) →
      let I := (volume.restrict (Ioi 0)).prod N
      (∀ i, I (A i) < ⊤) →
      let C := fun i (D : BeadSequence) =>
        ({n | ((D n).1,restrictField quantumStrip (D n).2.field) ∈ A i}).encard.toNat
      iIndepFun C P ∧ ∀ i, HasLawOn P (C i) (poissonMeasure (I (A i)).toNNReal)

def shoreClock (γ : ℝ) (D : BeadSequence) (s : Side) (t : ℝ) :=
  (alongShore γ (fun n => (D n).2) s (Icc 0 t)).toReal

def weldedSeam (γ : ℝ) (D : BeadSequence) (A : Curve) :=
  (∀ s, ContinuousOn (shoreClock γ D s) (Ico 0 1) ∧
    StrictMonoOn (shoreClock γ D s) (Ico 0 1)) ∧
  EqOn (shoreClock γ D .left) (shoreClock γ D .right) (Ico 0 1) ∧
  ∀ n, (D n).2.openDisk ∈ componentsOf A.traceᶜ

theorem n76_3 (γ W : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : W ∈ Ioo 0 (γ^2/2))
    (P : Measure ((ℝ → ℝ) × PlaneField)) (hP : thinCone γ W P) :
    let R := (zipperOrientedLaw γ W).prod P
    ∃ D : (Curve × (ℝ → ℝ) × PlaneField) → BeadSequence,
      AEMeasurable D R ∧ quantumWedge γ W (R.map D) ∧
      ∀ᵐ x ∂R, weldedSeam γ (D x) x.1 ∧
        (∀ n, ((D x n).2).resolve γ x.1 x.2.2) ∧
        (∀ n k, (D x n).1 < (D x k).1 →
          ∀ s y z, y ∈ (D x n).2.interval s → z ∈ (D x k).2.interval s →
            (D x n).2.bank s y < (D x k).2.bank s z) := by
  sorry

def bridgeBeads (γ T ℓ : ℝ) (P : Measure BeadSequence)
    (q : ℝ → ℝ × ℝ → ℝ) (R : Measure BeadSequence) :=
  IsProbabilityMeasure R ∧ (∀ᵐ D ∂R, beadTotals γ D (Ioo 0 T) = (ℓ,ℓ)) ∧
    ∀ t ∈ Ioo 0 T,
      let F := fun (D : BeadSequence) => fun n =>
        if (D n).1 ∈ Ioo 0 t then some ((D n).1,restrictField quantumStrip (D n).2.field) else none
      R.map F = (weight P (fun D => q (T-t) ((ℓ,ℓ)-beadTotals γ D (Ioo 0 t)) /
        q T (ℓ,ℓ))).map F

def hasBeadDensities (γ : ℝ) (P : Measure BeadSequence) (q : ℝ → ℝ × ℝ → ℝ) :=
  ContinuousOn (fun x : ℝ × (ℝ × ℝ) => q x.1 x.2) (Ioi 0 ×ˢ univ) ∧
    (∀ T > 0, HasLawOn P (fun D => beadTotals γ D (Ioo 0 T)) (weight volume (q T))) ∧
    ∀ T u v, 0 < T → 0 < u → 0 < v → 0 < q T (u,v)

def bridgeShore (γ : ℝ) (D : BeadSequence) (E : ℕ → QuantumBead)
    (T : ℝ) (s : Side) :=
  Measure.sum fun n => if (D n).1 ∈ Ioo 0 T then ((E n).length γ s).map ((E n).bank s) else 0

def diagonalWeld (γ ℓ : ℝ) (D : BeadSequence) (T : ℝ) (A : Curve) :=
  A ∈ properCurves ∧
    ∃ E : ℕ → QuantumBead,
      (∀ n, (D n).1 ∈ Ioo 0 T →
        let B := E n
        B.field = (D n).2.field ∧
        B.openDisk ∈ componentsOf A.traceᶜ ∧
        Extended B.strip (pt '' stripArea) B.openDisk ∧
        ∀ s, B.interval s = (D n).2.interval s ∧ B.upper s = (D n).2.upper s ∧
          StrictMonoOn (B.bank s) (B.interval s) ∧
          ∀ y ∈ B.interval s, A.run (B.bank s y) =
            B.strip (pt ((if B.upper s then -y else y)+
              (if B.upper s then π else 0)*Complex.I))) ∧
      (∀ n k, n ≠ k → (D n).1 ∈ Ioo 0 T → (D k).1 ∈ Ioo 0 T →
        Disjoint (E n).openDisk (E k).openDisk) ∧
      bridgeShore γ D E T .left = bridgeShore γ D E T .right ∧
      (bridgeShore γ D E T .left) univ = ENNReal.ofReal ℓ ∧
      ∃ t ∈ Ioo (0 : ℝ) 1, A.run t = pt 1 ∧
        (bridgeShore γ D E T .left (Icc 0 t)).toReal = ℓ/2

theorem n76_4 (γ W T ℓ : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : W ∈ Ioo 0 (γ^2/2))
    (hT : T ∈ Icc 1 2) (hℓ : ℓ ∈ Icc 1 2)
    (P : Measure BeadSequence) (q : ℝ → ℝ × ℝ → ℝ)
    (hP : quantumWedge γ W P) (hq : hasBeadDensities γ P q) :
    ∃ (R : Measure BeadSequence) (A : BeadSequence → Curve),
      bridgeBeads γ T ℓ P q R ∧ AEMeasurable A R ∧
      (∀ᵐ D ∂R, diagonalWeld γ ℓ D T (A D)) ∧
      (R.map A).map invertedReverse = R.map A := by
  sorry

end IGBlueprint
