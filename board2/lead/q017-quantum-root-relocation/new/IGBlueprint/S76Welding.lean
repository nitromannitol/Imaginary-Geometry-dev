import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Probability.Distributions.Poisson.Basic
import IGBlueprint.S76QuantumArea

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

def PositiveDrift (v m : ℝ) (P : Measure C(ℝ≥0, ℝ)) :=
  IsProbabilityMeasure P ∧ (∀ᵐ (X : C(ℝ≥0, ℝ)) ∂P, Continuous (fun t => X t) ∧ X 0 = 0 ∧ ∀ t > 0, 0 < X t) ∧
    ∀ s t : ℝ≥0, 0 < t →
      Given P (fun X => (⟨fun u => X (min s u), by fun_prop⟩ : C(ℝ≥0, ℝ))) (fun X => X (s+t))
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

def coneAxis (B X : C(ℝ≥0, ℝ)) (m : ℝ) : C(ℝ, ℝ) :=
  let a := fun x : ℝ => if 0 ≤ x then B x.toNNReal-m*x else X (-x).toNNReal
  if h : Continuous a then ⟨a,h⟩ else 0

def cylinderChart (z : ℂ) := Complex.exp (-z)

def cylinderWindow := win {z : ℂ | z.im ∈ Ioo 0 fullTurn}

def thinCone (γ W : ℝ) (P : Measure (C(ℝ, ℝ) × PlaneField)) :=
  let m := W/(2*γ)
  ∃ (B X : Measure C(ℝ≥0, ℝ)) (G : Measure (Fld cylinderWindow)),
    IsBrownianReal (fun t a => a t) B ∧ PositiveDrift 1 m X ∧
    LateralLaw cylinderWindow fullTurn true G ∧
    (∀ᵐ a ∂P, NegSobolev (1/8) (restrictField (win {z : ℂ | z ≠ 0}) a.2)) ∧
    P.map Prod.fst = (B.prod X).map (fun b => coneAxis b.1 b.2 m) ∧
    Coupling (P.map fun a =>
      (a.1,pullAdd cylinderWindow cylinderChart
        (fun z => -quantumQ γ*z.re-a.1 z.re) a.2))
      (P.map Prod.fst) G ∧
    IndepFun (fun a => a.1) (fun a =>
      pullAdd cylinderWindow cylinderChart
        (fun z => -quantumQ γ*z.re-a.1 z.re) a.2) P

def centerDiskAtMedian (γ : ℝ) (h : Fld quantumStrip) :=
  let μ := areaLimit γ h
  let m := if μ univ ∈ Ioo 0 ⊤ then Classical.epsilon (smoothedMedianAt μ) else 0
  pullAdd quantumStrip (fun z => z+m) (fun _ => 0) h

def diskSamples (γ W : ℝ) (X : Measure C(ℝ≥0, ℝ)) (G : Measure (Fld quantumStrip)) :=
  let m := γ/2-W/γ
  (X.prod X).prod (G.prod (weight volume (fun c : ℝ => (γ/2)*Real.exp (-m*c))))

def uncenteredDisk (z : (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) × Fld quantumStrip × ℝ) :=
  z.2.1 + regular quantumStrip (fun u =>
    z.2.2-(if 0 ≤ u.re then z.1.1 u.re.toNNReal else z.1.2 (-u.re).toNNReal))

def diskHeightLaw (γ W : ℝ) (N : Measure (Fld quantumStrip)) :=
  let m := γ/2-W/γ
  ∃ (X : Measure C(ℝ≥0, ℝ)) (G : Measure (Fld quantumStrip)),
    PositiveDrift 2 m X ∧ LateralLaw quantumStrip π false G ∧
    N = (diskSamples γ W X G).map (centerDiskAtMedian γ ∘ uncenteredDisk)

def DiskReadings (γ W : ℝ) :=
  Measurable uncenteredDisk ∧ Measurable (centerDiskAtMedian γ) ∧
  (∀ (X : Measure C(ℝ≥0, ℝ)) (G : Measure (Fld quantumStrip)),
    PositiveDrift 2 (γ/2-W/γ) X → LateralLaw quantumStrip π false G →
    ∀ᵐ z ∂diskSamples γ W X G, StripReadings γ (uncenteredDisk z)) ∧
  ∀ N, diskHeightLaw γ W N → SigmaFinite N ∧
    ∀ᵐ k ∂N, centeredStrip γ k ∧ StripReadings γ k

abbrev BeadSequence := ℕ → ℝ × QuantumBead

def sideMass (γ : ℝ) (D : BeadSequence) (s : Side) (A : Set ℝ) : ℝ≥0∞ :=
  ∑' n, if (D n).1 ∈ A then (D n).2.length γ s univ else 0

def beadTotals (γ : ℝ) (D : BeadSequence) (A : Set ℝ) : ℝ × ℝ :=
  ((sideMass γ D .left A).toReal, (sideMass γ D .right A).toReal)

def QuantumBead.goodMark (B : QuantumBead) (γ : ℝ) :=
  centeredStrip γ B.field ∧ StripReadings γ B.field

def wedgeReadings (γ : ℝ) (P : Measure BeadSequence) :=
  ∀ᵐ D ∂P, (∀ n, (D n).2.goodMark γ) ∧
    ∀ T > 0, ∀ s, sideMass γ D s (Ioo 0 T) < ⊤

def quantumWedge (γ W : ℝ) (P : Measure BeadSequence) :=
  IsProbabilityMeasure P ∧
    ∃ N : Measure (Fld quantumStrip), diskHeightLaw γ W N ∧
    (∀ᵐ D ∂P, Function.Injective (fun n => (D n).1) ∧ ∀ n, 0 < (D n).1) ∧
    ∀ (j : ℕ) (A : Fin j → Set (ℝ × Fld quantumStrip)),
      (∀ i, MeasurableSet (A i)) → Pairwise (fun i k => Disjoint (A i) (A k)) →
      let I := (volume.restrict (Ioi 0)).prod N
      (∀ i, I (A i) < ⊤) →
      let hits := fun i (D : BeadSequence) => {n | ((D n).1,(D n).2.field) ∈ A i}
      let C := fun i D => (hits i D).encard.toNat
      (∀ᵐ D ∂P, ∀ i, (hits i D).Finite) ∧
      iIndepFun C P ∧ ∀ i, HasLawOn P (C i) (poissonMeasure (I (A i)).toNNReal)

def shoreClock (γ : ℝ) (D : BeadSequence) (s : Side) (t : ℝ) :=
  (alongShore γ (fun n => (D n).2) s (Icc 0 t)).toReal

def orderedBeads (D : BeadSequence) (E : ℕ → QuantumBead) (J : Set ℝ) (A : Curve) :=
  BijOn (fun n => (E n).openDisk) {n | (D n).1 ∈ J} (componentsOf A.traceᶜ) ∧
  ∀ n k, (D n).1 ∈ J → (D k).1 ∈ J → (D n).1 < (D k).1 →
    ∀ s y z, (E n).bank s y < (E k).bank s z

def seamRelation (γ : ℝ) (D : BeadSequence) (J : Set ℝ) (x y : ℝ) :=
  (x,y) ∈ closure {z : ℝ × ℝ | ∃ n, (D n).1 ∈ J ∧
    (z = beadTotals γ D (Ioo 0 (D n).1) ∨ z = beadTotals γ D (Ioc 0 (D n).1))}

def clockQuotient (γ : ℝ) (D : BeadSequence) (J I : Set ℝ) (A : Curve) (c : ℝ → ℝ) :=
  ∀ t ∈ I, ∀ u ∈ I, A.run t = A.run u ↔ Relation.EqvGen (seamRelation γ D J) (c t) (c u)

def weldedSeam (γ : ℝ) (D : BeadSequence) (A : Curve) :=
  (∀ s, ContinuousOn (shoreClock γ D s) (Ico 0 1) ∧
    StrictMonoOn (shoreClock γ D s) (Ico 0 1) ∧ shoreClock γ D s 0 = 0 ∧
    (∀ t ∈ Ico (0:ℝ) 1, alongShore γ (fun n => (D n).2) s (Icc 0 t) < ⊤) ∧
    Tendsto (shoreClock γ D s) (𝓝[<] 1) atTop) ∧
  EqOn (shoreClock γ D .left) (shoreClock γ D .right) (Ico 0 1) ∧
  orderedBeads D (fun n => (D n).2) (Ioi 0) A ∧
  clockQuotient γ D (Ioi 0) (Ico 0 1) A (shoreClock γ D .left)

def hasBeadDensities (γ : ℝ) (P : Measure BeadSequence) (q : ℝ → ℝ × ℝ → ℝ) :=
  ContinuousOn (fun x : ℝ × (ℝ × ℝ) => q x.1 x.2) (Ioi 0 ×ˢ univ) ∧
    (∀ T > 0, HasLawOn P (fun D => beadTotals γ D (Ioo 0 T)) (weight volume (q T))) ∧
    (∀ T u v, 0 < T → (u ≤ 0 ∨ v ≤ 0) → q T (u,v) = 0) ∧
    ∀ T u v, 0 < T → 0 < u → 0 < v → 0 < q T (u,v)

theorem n76_3 (γ W : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : W ∈ Ioo 0 (γ^2/2))
    (P : Measure (C(ℝ, ℝ) × PlaneField)) (hP : thinCone γ W P) :
    DiskReadings γ W ∧
    (∀ M : Measure BeadSequence, quantumWedge γ W M →
      wedgeReadings γ M ∧ ∃ q, hasBeadDensities γ M q) ∧
    let R := (zipperOrientedLaw γ W).prod P
    ∃ D : (Curve × C(ℝ, ℝ) × PlaneField) → BeadSequence,
      AEMeasurable D R ∧ quantumWedge γ W (R.map D) ∧
      ∀ᵐ x ∂R, weldedSeam γ (D x) x.1 ∧
        (∀ n, ((D x n).2).resolve γ x.1 x.2.2) ∧
        (∀ n k, (D x n).1 < (D x k).1 →
          ∀ s y z, y ∈ (D x n).2.interval s → z ∈ (D x k).2.interval s →
            (D x n).2.bank s y < (D x k).2.bank s z) := by
  sorry

def bridgeConfiguration (t : ℝ) (D : BeadSequence) : Measure (ℝ × Fld quantumStrip) :=
  Measure.sum fun n => if (D n).1 ∈ Ioo 0 t then
    Measure.dirac ((D n).1, (D n).2.field) else 0

def bridgeBeads (γ T ℓ : ℝ) (P : Measure BeadSequence)
    (q : ℝ → ℝ × ℝ → ℝ) (R : Measure BeadSequence) :=
  IsProbabilityMeasure R ∧
    (∀ᵐ D ∂R, (∀ s, sideMass γ D s (Ioo 0 T) = ENNReal.ofReal ℓ) ∧
      InjOn (fun n => (D n).1) {n | (D n).1 ∈ Ioo 0 T}) ∧
    ∀ t ∈ Ioo 0 T,
      R.map (bridgeConfiguration t) =
        (weight P (fun D => q (T-t) ((ℓ,ℓ)-beadTotals γ D (Ioo 0 t)) /
          q T (ℓ,ℓ))).map (bridgeConfiguration t)

def bridgeShore (γ : ℝ) (D : BeadSequence) (E : ℕ → QuantumBead)
    (T : ℝ) (s : Side) :=
  Measure.sum fun n => if (D n).1 ∈ Ioo 0 T then ((E n).length γ s).map ((E n).bank s) else 0

def diagonalWeld (γ ℓ : ℝ) (D : BeadSequence) (T : ℝ) (A : Curve) :=
  A ∈ properCurves ∧
    ∃ E : ℕ → QuantumBead,
      (∀ n, (D n).1 ∈ Ioo 0 T →
        let B := E n
        B.field = (D n).2.field ∧
        B.geometry A) ∧
      orderedBeads D E (Ioo 0 T) A ∧
      bridgeShore γ D E T .left = bridgeShore γ D E T .right ∧
      (bridgeShore γ D E T .left) univ = ENNReal.ofReal ℓ ∧
      let c := fun t => (bridgeShore γ D E T .left (Icc 0 t)).toReal
      ContinuousOn c unitInterval ∧ StrictMonoOn c unitInterval ∧ c 0 = 0 ∧ c 1 = ℓ ∧
      clockQuotient γ D (Ioo 0 T) unitInterval A c ∧
      ∃ t ∈ Ioo (0 : ℝ) 1, A.run t = pt 1 ∧
        (bridgeShore γ D E T .left (Icc 0 t)).toReal = ℓ/2

theorem n76_4 (γ W T ℓ : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : W ∈ Ioo 0 (γ^2/2))
    (hT : T ∈ Icc 1 2) (hℓ : ℓ ∈ Icc 1 2)
    (P : Measure BeadSequence) (q : ℝ → ℝ × ℝ → ℝ)
    (hP : quantumWedge γ W P) (hq : hasBeadDensities γ P q) :
    (∀ t, Measurable (bridgeConfiguration t)) ∧
    (∀ R, bridgeBeads γ T ℓ P q R →
      (∀ᵐ D ∂R, ∀ n, (D n).1 ∈ Ioo 0 T → (D n).2.goodMark γ) ∧
      ∀ A : BeadSequence → Curve, (∀ᵐ D ∂R, diagonalWeld γ ℓ D T (A D)) →
        AEMeasurable A R ∧ Recovers R (bridgeConfiguration T) A) ∧
    ∃ (R : Measure BeadSequence) (A : BeadSequence → Curve),
      bridgeBeads γ T ℓ P q R ∧ AEMeasurable A R ∧ Recovers R (bridgeConfiguration T) A ∧
      (∀ᵐ D ∂R, diagonalWeld γ ℓ D T (A D)) ∧
      (R.map A).map invertedReverse = R.map A := by
  sorry

end IGBlueprint
