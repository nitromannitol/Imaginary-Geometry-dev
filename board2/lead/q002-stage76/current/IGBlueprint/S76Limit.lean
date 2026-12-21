import IGBlueprint.S76Welding
import IGBlueprint.Lib.N76_11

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

theorem n76_5 (γ W : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : W ∈ Ioo 0 (γ^2/2))
    (P : Measure (C(ℝ, ℝ) × PlaneField)) (hP : thinCone γ W P)
    (D : (Curve × C(ℝ, ℝ) × PlaneField) → BeadSequence)
    (q : ℝ → ℝ × ℝ → ℝ) (K : (ℝ × ℝ) → Measure Curve)
    (hD : AEMeasurable D ((zipperOrientedLaw γ W).prod P))
    (hWeld : ∀ᵐ x ∂(zipperOrientedLaw γ W).prod P, weldedSeam γ (D x) x.1)
    (hField : ∀ᵐ x ∂(zipperOrientedLaw γ W).prod P, ∀ n, ((D x n).2).resolve γ x.1 x.2.2)
    (hLaw : quantumWedge γ W (((zipperOrientedLaw γ W).prod P).map D))
    (hq : hasBeadDensities γ (((zipperOrientedLaw γ W).prod P).map D) q)
    (hK : ∀ T ℓ, T ∈ Icc 1 2 → ℓ ∈ Icc 1 2 →
      ∃ R A, bridgeBeads γ T ℓ (((zipperOrientedLaw γ W).prod P).map D) q R ∧
        K (T,ℓ) = R.map A ∧ ∀ᵐ X ∂R, diagonalWeld γ ℓ X T (A X))
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : WithTop ℕ∞) φ ∧ (∀ x, 0 ≤ φ x) ∧
      HasCompactSupport φ ∧ tsupport φ ⊆ Ioo 0 1 ∧ ∫ x, φ x = 1) :
    let J := ((zipperOrientedLaw γ W).prod P).prod (normalize (volume.restrict (Icc 1 2)))
    let E := fun r => {x : MarkedConeSample | smallBead γ r (D x.1) x.2}
    let R := fun r => normalize (J.restrict (E r))
    let δ := fun r => Real.exp (-γ*r/2)
    let p := 2*W/γ^2
    let B := normalize (weight (volume.restrict (Icc (1 : ℝ) 2 ×ˢ Icc (1 : ℝ) 2))
      (fun u => q u.1 (u.2,u.2)))
    let Q := Measure.bind B K
    ProbKernelOn (Icc (1 : ℝ) 2 ×ˢ Icc (1 : ℝ) 2) K ∧ AEMeasurable K B ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ r in atTop,
      c*(δ r)^(1+p) ≤ (J (E r)).toReal ∧ (J (E r)).toReal ≤ C*(δ r)^(1+p)) ∧
    WeakFor Curve.fd atTop
      (fun r => (R r).map (fun x => markNormalized γ (D x.1) x.1.1 x.2)) Q ∧
    ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ C > 0, ∀ᶠ r in atTop,
      ENNReal.ofReal (1-ε) ≤ R r {x | beadBounds γ r C φ (D x.1) x} := by
  sorry

theorem n76_6 (q ρ μ : ℝ)
    (h : (0 < q ∧ q < 4 ∧ -2 < ρ) ∨ (4 < q ∧ q ≤ 8 ∧ q/2-4 ≤ ρ)) :
    ordinaryReverse q ρ μ := by
  sorry

def Curve.argLift (A : Curve) (θ : ℝ → ℝ) :=
  ContinuousOn θ (Ioo 0 1) ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, A.run t ≠ pole ∧ A.run t ≠ pt 0 ∧
      cis (θ t) = value (A.run t)/‖value (A.run t)‖

def roundedTurns (A : Curve) (θ : ℝ → ℝ) (j k : ℝ) : ℤ :=
  ⌊(θ (A.firstRadius k)-θ (A.lastRadius j))/fullTurn⌋

theorem n76_7 (q ρ μ : ℝ) (hq : q ∈ Ioo 0 4) (hr : -2 < ρ) :
    ∀ᵐ A ∂wpTrace q ρ μ, ∀ B ∈ ({A,invertedReverse A} : Set Curve),
      ∀ θ, B.argLift θ → ∀ j > 0,
        (∀ᶠ k in atTop, B.lastRadius j < B.firstRadius k) ∧
        Tendsto (fun k : ℝ => (ρ+2)*lam q*(roundedTurns B θ j k : ℝ)/Real.log k)
          atTop (𝓝 (Real.sqrt q*μ)) := by
  sorry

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

theorem n76_8 (K ρ μ : ℝ) (hK : 8 < K) (hρ : K/2-4 ≤ ρ) :
    (∀ r > -2, ∀ b : ℝ, (wpTrace K ρ μ).map invertedReverse ≠ wpTrace K r b) ∧
    (∀ r > -2, ∀ b : ℝ, (∀ᵐ A ∂wpTrace K r b, A ∈ properCurves) →
      ∃ N : Measure ℝ, NormalAt N 0 (4*K/(r+2)^2) ∧
        WeakFor dist atTop
          (fun n : ℕ => (wpTrace K r b).map (fun A =>
            (windingReadout A n-(2*n)*2*K*b/(r+2))/Real.sqrt (2*n))) N) ∧
    let p : Seed := ⟨dual K,(ρ+2)*lam K/lam (dual K)-2,-Real.sqrt K*μ⟩
    let P := wpField p.r
    let Z := fun x : WPField p.r => wallLines p (sectorWalls p x.rep)
    let B := fun x => ((Z x).1.packedLine,(Z x).2.packedLine)
    let T := fun x => (logReverse (B x).2,logReverse (B x).1)
    (P.map T = P.map B) ∧
    Conditional P T (fun x => logReverse (highStrip K p x.rep))
      (fun z J => ∃ f, occupiedBetween f z.1 z.2 ∧ J = inChart f (chordal K .bare)) := by
  sorry

theorem n76_9 (p : Seed) (hp : p.good) (hq : p.q < 4) :
    (∀ᵐ e ∂p.rayLaw, ∀ θ, e.physicalArg θ →
      Tendsto (fun R => θ (e.firstRadius R)/Real.log R) atTop
        (𝓝 (-(2*Real.sqrt p.q*p.b)/(p.ρ+2))) ∧
      -(2*Real.sqrt p.q*p.b)/(p.ρ+2) = -p.b/(chi p.q+p.A)) ∧
    (p.b ≠ 0 → wpTrace p.q p.ρ p.μ ≠ wpTrace p.q p.ρ (-p.μ)) ∧
    ∀ (a : CircleWord) (z : ℝ≥0),
      a.total = 2-p.q → 0 < z →
      let R := radial p.q 0 a
      let m := fun (X : Radial) (t : ℝ≥0) =>
        -(X.W t-X.V 0 t)/Real.sqrt p.q - chi p.q*X.V 0 t
      let f := fun X => Real.exp (-p.b*(m X z-m X 0)-p.b^2*z/2)
      HasLawOn (weight R f) (fun X => X.past z)
        ((radial p.q (p.b/Real.sqrt p.q) a).map (fun X => X.past z)) := by
  sorry

def Radial.firstRadius (X : Radial) (r : ℝ) :=
  sInf {t : ℝ≥0 | ‖X.tip t‖ = r}

theorem n76_10 :
    ∃ C > (0 : ℝ), ∀ X : Radial, X.valid → X.life = ⊤ →
      Tendsto X.tip atTop (𝓝 0) → Continuous X.W →
      ∀ θ : ℝ≥0 → ℝ, Continuous θ →
        (∀ t, X.tip t ≠ 0 ∧ cis (θ t) = X.tip t/‖X.tip t‖) →
        θ 0-X.W 0 ∈ Ico (-fullTurn) fullTurn →
        (∀ t, ContinuousOn (X.inv t) (closure D)) ∧
        ∀ r ∈ Ioo (0 : ℝ) 1, let T := X.firstRadius r
          |(⌊(θ T-θ 0)/fullTurn⌋ : ℝ) - (X.W T-X.W 0)/fullTurn| ≤ C := by
  sorry

def movedSlit (u : ℝ) (z : ℂ) := (z+u*Complex.I)/(1-u*Complex.I*z)
def slitConstant (d : ℝ) := (1+d)^2/(4*d)
def slitFrom (d u : ℝ) := movedSlit u '' (Complex.ofReal '' Icc d 1)

def normalizedSlit (d u : ℝ) :=
  Classical.epsilon fun f : SphereMap =>
    Extended f disc (pt '' (D \ slitFrom d u)) ∧ f (pt 0) = pt 0 ∧
      (deriv (localCoord f) 0).re > 0 ∧ (deriv (localCoord f) 0).im = 0

theorem n76_11 (d : ℝ) (hd : d ∈ Ioo 0 (1/3)) :
    let b := slitConstant d
    let g := localCoord (InverseOn (normalizedSlit d 0) (closure disc))
    (∀ z ∈ D \ slitFrom d 0, g z / (1+g z)^2 = b*z/(1+z)^2) ∧
    let w := fun u => value (InverseOn (normalizedSlit d u) (closure disc) (pt (movedSlit u d)))
    let v := fun u => movedSlit u d
    Tendsto (fun u => (w u).arg/u) (𝓝[>] 0) (𝓝 (6*b-4)) ∧
    Tendsto (fun u => (v u).arg/u) (𝓝[>] 0) (𝓝 (4*b-2)) ∧
    ∀ᶠ u in 𝓝[>] (0 : ℝ), StrictMonoOn (fun x : ℝ => ‖movedSlit u x‖) (Icc d 1) ∧
      ‖v u‖ < 1/2 ∧ w u ≠ cis (v u).arg := by
  exact Lib.N76.main d hd

end IGBlueprint
