import IGBlueprint.S23
import IGBlueprint.LogDriving

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
instance curveTopology : TopologicalSpace Curve :=
  TopologicalSpace.generateFrom {A | ∃ (c : Curve) (r : ℝ), A = {b | c.fd b < r}}

def curveTightOn (P : ℕ → Measure Curve) (A : Set Curve) :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ B ⊆ A, IsCompact B ∧ MeasurableSet B ∧
    ∀ n, P n Bᶜ ≤ ε

def curveWeakLimit (P : ℕ → Measure Curve) (R : Measure Curve) :=
  IsProbabilityMeasure R ∧
    ∀ f : Curve → ℝ, Continuous f → (∃ M, ∀ c, |f c| ≤ M) →
      Tendsto (fun n => ∫ c, f c ∂P n) atTop (𝓝 (∫ c, f c ∂R))

def properCurves : Set Curve :=
  {A | A.start = pt 0 ∧ A.finish = pole ∧
    Disjoint A.openTrace {pt 0,pole}}

def invertedReverse (A : Curve) := A.rev.map invert
def conjugateCurve (A : Curve) := A.map (atInfinity star)

def radiusSet (r : ℝ) : Region := pt '' {z : ℂ | ‖z‖ = r}

def Curve.firstRadius (A : Curve) (r : ℝ) := A.firstTime (radiusSet r)

def Curve.lastRadius (A : Curve) (r : ℝ) :=
  sSup {t ∈ unitInterval | A.run t ∈ radiusSet r}

def PlaneRay.firstRadius (A : PlaneRay) (r : ℝ) :=
  sInf {t : ℝ | ‖A.η t‖ = r}

def switchedPlaneLaw (q ρ₀ μ₀ ρ₁ μ₁ : ℝ) (n : ℕ) (P : Measure PlaneRay) :=
  let s := -(n : ℝ)
  let t := (n : ℝ)
  IsProbabilityMeasure P ∧ (∀ᵐ e ∂P, e.generated) ∧
    HasLawOn P (fun e => e.past s) ((wpLaw q ρ₀ μ₀).map (fun e => e.past s)) ∧
    (∀ u ∈ Ico s t, Given P (fun e => e.past u)
      (fun e => (e.inward u).past ((t-u).toNNReal))
      (fun b =>
        let a := b u
        (radial q (-μ₁) (CircleWord.reciprocal (-(a.1.arg)) (-(a.1.arg)-a.2.1) ρ₁)).map
          (fun r => r.past ((t-u).toNNReal)))) ∧
    (∀ u ≥ t, PlaneRestart q ρ₀ μ₀ P (fun _ => u))

def uniformlyL2 (Q H : ℕ → Measure Curve) :=
  ∃ N M, ∀ n ≥ N, ∃ f : Curve → ℝ≥0∞, Measurable f ∧
    Q n = (H n).withDensity f ∧ (∫⁻ x, (f x)^2 ∂H n) ≤ M ∧ M < ⊤

theorem n73_1 (q ρ₀ μ₀ ρ₁ μ₁ : ℝ) (hq : 0 < q ∧ q < 4)
    (h₀ : -2 < ρ₀) (h₁ : -2 < ρ₁)
    (h : (avoid q ≤ ρ₀ ∧ avoid q ≤ ρ₁) ∨ (ρ₀ < avoid q ∧ ρ₁ < avoid q)) :
    ∃ P : ℕ → Measure PlaneRay, (∀ n, switchedPlaneLaw q ρ₀ μ₀ ρ₁ μ₁ n (P n)) ∧
      let H := fun n => (P n).map PlaneRay.path
      let A := if avoid q ≤ ρ₀ then properCurves ∩ {c | c.Simple} else properCurves
      curveTightOn H properCurves ∧
      (∀ (f : ℕ → ℕ) (R : Measure Curve), StrictMono f → curveWeakLimit (H ∘ f) R →
        R ≪ wpTrace q ρ₁ μ₁) ∧
      (∀ s : Bool, curveTightOn
        (fun n => (H n).map (fun c => c.map (dilation (Real.exp (if s then n else -(n : ℝ)))))) A) ∧
      ∀ Q : ℕ → Measure Curve, (∀ n, IsProbabilityMeasure (Q n) ∧
        (Q n).map invertedReverse = Q n) → uniformlyL2 Q H →
          (wpTrace q ρ₁ μ₁).map invertedReverse = wpTrace q ρ₁ μ₁ := by
  sorry

end IGBlueprint
