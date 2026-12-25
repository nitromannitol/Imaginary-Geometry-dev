import IGBlueprint.S76LimitData
import IGBlueprint.Lib.N76_11
import IGBlueprint.Lib.N76_10Fin
import IGBlueprint.Lib.N76_9Fin
import IGBlueprint.S46Dual
import IGBlueprint.S77Ordered
import IGBlueprint.S74Reversal
import IGBlueprint.Lib.N76_6Fin
import IGBlueprint.Lib.N76_7Fin
import IGBlueprint.Lib.N76_8Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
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
        K (T,ℓ) = R.map A ∧ ∀ᵐ X ∂ R, diagonalWeld γ ℓ X T (A X))
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ (∀ x, 0 ≤ φ x) ∧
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
  exact Lib.N76_6Fin.n76_6_of @n74_0 @n74_3 q ρ μ h

theorem n76_7 (q ρ μ : ℝ) (hq : q ∈ Ioo 0 4) (hr : -2 < ρ) :
    ∀ᵐ A ∂wpTrace q ρ μ, ∀ B ∈ ({A,invertedReverse A} : Set Curve),
      ∀ θ, B.argLift θ → ∀ j > 0,
        (∀ᶠ k in atTop, B.lastRadius j < B.firstRadius k) ∧
        Tendsto (fun k : ℝ => (ρ+2)*lam q*(roundedTurns B θ j k : ℝ)/Real.log k)
          atTop (𝓝 (Real.sqrt q*μ)) := by
  exact Lib.N76_7Fin.n76_7_of @n76_6 q ρ μ hq hr

theorem n76_8 (K ρ μ : ℝ) (hK : 8 < K) (hρ : K/2-4 ≤ ρ) :
    (∀ r > -2, ∀ b : ℝ, (wpTrace K ρ μ).map invertedReverse ≠ wpTrace K r b) ∧
    (∀ r > -2, ∀ b : ℝ, (∀ᵐ A ∂wpTrace K r b, A ∈ properCurves) →
      ∃ N : Measure ℝ, NormalAt N 0 (4*K/(r+2)^2) ∧
        WeakFor dist atTop
          (fun n : ℕ => (wpTrace K r b).map (fun A =>
            (windingReadout A n-(2*n)*2*K*b/(r+2))/Real.sqrt (2*n))) N) ∧
    let p : Seed := ⟨dual K,(ρ+2)*lam K/lam (dual K)-2,-Real.sqrt K*μ⟩
    let P := wpField p.r
    let F := sectorField p
    let Z := fun x : WPField p.r => wallLines p (sectorWalls p (F x))
    let B := fun x => ((Z x).1.packedLine,(Z x).2.packedLine)
    let T := fun x => (logReverse (B x).2,logReverse (B x).1)
    let pr := fun c : Curve × Curve => (c.1.map expPacked,c.2.map expPacked)
    (P.map (pr ∘ T) = P.map (pr ∘ B)) ∧
    Conditional P T (fun x => logReverse (highStrip K p (F x)))
      (fun z J => ∃ f, occupiedBetween f z.1 z.2 ∧ J = inChart f (chordal K .bare)) := by
  exact Lib.N76_8Fin.n76_8_of @n46_3 @n74_0 K ρ μ hK hρ

theorem n76_9 (p : Seed) (hp : p.good) (hq : p.q < 4) :
    (∀ᵐ e ∂p.rayLaw, ∀ θ, e.physicalArg θ →
      Tendsto (fun R => θ (e.firstRadius R)/Real.log R) atTop
        (𝓝 (-(2*Real.sqrt p.q*p.b)/(p.ρ+2))) ∧
      -(2*Real.sqrt p.q*p.b)/(p.ρ+2) = -p.b/(chi p.q+p.A)) ∧
    (p.b ≠ 0 → wpTrace p.q p.ρ p.μ ≠ wpTrace p.q p.ρ (-p.μ)) ∧
    ∀ (a : CircleWord) (z : ℝ≥0),
      a.ordered → a.data.length = 1 → a.total = 2-p.q → 0 < z →
      let R := radial p.q 0 a
      let m := fun (X : Radial) (t : ℝ≥0) =>
        -(X.W t-X.V 0 t)/Real.sqrt p.q - chi p.q*X.V 0 t
      let f := fun X => Real.exp (-p.b*(m X z-m X 0)-p.b^2*z/2)
      HasLawOn (weight R f) (fun X => X.past z)
        ((radial p.q (p.b/Real.sqrt p.q) a).map (fun X => X.past z)) := by
  exact Lib.N76_9Fin.corrected p hp hq

theorem n76_10 :
    ∃ C > (0 : ℝ), ∀ X : Radial, X.valid → X.life = ⊤ →
      Tendsto X.tip atTop (𝓝 0) → Continuous X.W →
      ∀ θ : ℝ≥0 → ℝ, Continuous θ →
        (∀ t, X.tip t ≠ 0 ∧ cis (θ t) = X.tip t/‖X.tip t‖) →
        θ 0-X.W 0 ∈ Ico (-fullTurn) fullTurn →
        (∀ t, ContinuousOn (X.inv t) (closure D)) ∧
        ∀ r ∈ Ioo (0 : ℝ) 1, let T := X.firstRadius r
          |(⌊(θ T-θ 0)/fullTurn⌋ : ℝ) - (X.W T-X.W 0)/fullTurn| ≤ C := by
  exact Lib.N76_10Fin.n76_10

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
