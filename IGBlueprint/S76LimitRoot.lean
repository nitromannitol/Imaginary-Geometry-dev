import IGBlueprint.S76Limit
import IGBlueprint.Lib.N76_5Root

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
      ENNReal.ofReal (1-ε) ≤ R r {x | beadBounds γ r C φ (D x.1) x} :=
  IGBlueprint.n76_5_root γ W hγ hW P hP D q K hD hWeld hField hLaw hq hK φ hφ

end IGBlueprint
