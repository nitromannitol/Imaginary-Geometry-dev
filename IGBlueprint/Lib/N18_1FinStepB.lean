import IGBlueprint.Lib.N18_1FinStep
import IGBlueprint.Lib.N18_1FinPth
import InteractingSLE.Spec.Sec2.MartingaleFinalImage

/-!
# Node 18.1: the last independent steps, as propositions

* `SwallowAll`: a trace which covers the real line and tends to infinity swallows every point off it;
* `MarkNear`: the image of the first mark on the right depends on the driver without loss of a constant;
* `ArcLeft`, `ArcRight`: the limits of the flow of a simple stage at a point of its left or right pocket;
* `Assembly`: the frozen statement from `MeanLimit` and `MeanFlip`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N18_1Fin

open IGBlueprint
open IGBlueprint.Lib.StrongMarkov (GoodSt)
open QuantumZipper (fwdHull fwdMap logDerivFwd)

/-- A trace which covers the real line and tends to infinity swallows every point off it. -/
def SwallowAll : Prop :=
  ∀ (W : ℝ → ℝ) (η : ℝ → ℂ), Continuous W → W 0 = 0 → InteractingSLE.IsLoewnerTrace W η →
    (∀ t, 0 ≤ t → 0 ≤ (η t).im) → (∀ x : ℝ, ∃ t, 0 ≤ t ∧ η t = x) → Tendsto (fun t => ‖η t‖) atTop atTop →
    ∀ z ∈ QuantumZipper.H, z ∉ η '' Ici 0 → ∃ t, 0 ≤ t ∧ z ∈ fwdHull W t

/-- The image of the mark `0⁺` moves at most as much as the driver. -/
def MarkNear : Prop :=
  ∀ (W W' : ℝ → ℝ), Continuous W → W 0 = 0 → Continuous W' → W' 0 = 0 → ∀ q δ : ℝ, 0 ≤ q →
    (∀ t ∈ Icc (0 : ℝ) q, |W t - W' t| ≤ δ) →
    |InteractingSLE.MartChar.RealFlow.rightImg W 0 q - InteractingSLE.MartChar.RealFlow.rightImg W' 0 q| ≤ δ

/-- The flow of a simple stage at a point of a left pocket. -/
def ArcLeft : Prop :=
  ∀ b ∈ GoodSt, Function.Injective b.η → (∀ t, 0 < t → 0 < (b.η t).im) →
    ∀ p : Pocket, p.ofChord b.path → p.side = .left → ∀ ζ ∈ QuantumZipper.H,
      let W := b.toDrive.realDriver
      let z := localCoord p.chart ζ
      (∀ t : ℝ, 0 ≤ t → z ∈ QuantumZipper.H \ fwdHull W t) ∧
      Tendsto (fun t : ℝ => (fwdMap W t z).arg) atTop (𝓝 π) ∧
      Tendsto (fun t : ℝ => (logDerivFwd W t z).im) atTop (𝓝 (-p.arg ζ)) ∧
      ∀ t : ℝ, 0 ≤ t → ζ.arg ≤ (fwdMap W t z - lEnd W t).arg

/-- The flow of a simple stage at a point of a right pocket. -/
def ArcRight : Prop :=
  ∀ b ∈ GoodSt, Function.Injective b.η → (∀ t, 0 < t → 0 < (b.η t).im) →
    ∀ p : Pocket, p.ofChord b.path → p.side = .right → ∀ ζ ∈ QuantumZipper.H,
      let W := b.toDrive.realDriver
      let z := localCoord p.chart ζ
      (∀ t : ℝ, 0 ≤ t → z ∈ QuantumZipper.H \ fwdHull W t) ∧
      Tendsto (fun t : ℝ => (fwdMap W t z).arg) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ => (logDerivFwd W t z).im) atTop (𝓝 (-p.arg ζ))

/-- **The frozen statement** from the convergence of the means and their change under reversal. -/
def Assembly : Prop :=
  (∀ K, narrow K → MeanLimit K ∧ MeanFlip K) → ∀ K, narrow K →
    let k := dual K
    SideChance (adjLaw k (avoid k) (avoid k)) (fun z => (1-z.re)/2) ∧
    SideChance (adjLaw K (crit K) (crit K)) (fun z => 1/2 + (k/4-1/2)*z.re) ∧
    HasStripCoupling k (avoid k) (lp k) (-2*lp k) false ∧
    HasStripCoupling K (crit K) (2*lp k - lam k) (2*lam k) true

end IGBlueprint.Lib.N18_1Fin
