import IGBlueprint.Lib.N79_1ForTxt
import IGBlueprint.Lib.N79_1ChartClause

/-!
# Node 79.1, second line: the two parts of `ForeRunStep` about the rays of the disc

The chart of the stub is random. The seeds are first the preimages by this chart of a fixed dense family of the plane.

* `ForeChartStep`: the rays move with the random chart, on every piece of it.
* `ForeSeedStep`: a path which follows the rays from the preimages of the fixed family follows the rays from every family which is dense.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1For

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Fog IGBlueprint.Lib.N79_1FollowedTransfer IGBlueprint.Lib.N79_1ChartClause

/-- The preimages in the disc of the points `w n` of the plane; 0 when there is none. -/
def seedPts (f : ℂ → ℂ) (w : ℕ → ℂ) (n : ℕ) : ℂ :=
  if w n ∈ f '' (D \ {0}) then Function.invFunOn f (D \ {0}) (w n) else 0

/-- **Open part 3: the rays move with the random chart.** For a fixed chart and a fixed family this is `N79_1DiskCharts.ae_chartsIn_piece`. -/
def ForeChartStep : Prop :=
  ∀ p : PairParameters, p.good → ∀ (v : ℝ) (Y : Smp p → Radial) (φ : Smp p → DiskField), Measurable Y → Measurable φ →
    (∀ᵐ k ∂wpField (ps p).r, Carries p v k (Y k)) → (∀ᵐ k ∂wpField (ps p).r, Matches p v k (φ k)) →
    (∀ t : ℝ≥0, JointAt p.q (cst p) (fore p v) ((wpField (ps p).r).map (trip p Y φ)) t) →
    ∀ w : ℕ → ℂ, ∀ᵐ k ∂wpField (ps p).r, ∀ (R : ℕ) (c0 : ℂ) (r0 : ℚ) (ℓ1 ℓ2 : ℂ → ℂ), 0 < R → ratPoint c0 →
      closedBall c0 r0 ⊆ D \ {0} → (∀ u ∈ closedBall c0 (r0 : ℝ), ‖chart p v k u‖ < R) →
      DifferentiableOn ℂ ℓ1 (ball c0 r0) → DifferentiableOn ℂ ℓ2 (ball c0 r0) →
      (∀ u ∈ ball c0 (r0 : ℝ), Complex.exp (ℓ1 u) = u / (chart p v k u / (R : ℂ))) →
      (∀ u ∈ ball c0 (r0 : ℝ), deriv (fun x => chart p v k x / (R : ℂ)) u = Complex.exp (-(ℓ2 u))) →
      ∀ φ' : DiskField,
        (∀ (c : ℂ) (η : ℝ), ball c η ⊆ ball c0 r0 → restrictField (win (ball c η)) (φ k) =
          pullAdd (win (ball c η)) (fun x => chart p v k x / (R : ℂ))
            (fun u => chi p.q * (ℓ2 u).im - (fore p v (gap p k)).strength p.q * (ℓ1 u).im) φ') →
        ChartsIn p.q ((fore p v (gap p k)).strength p.q) (fun x => chart p v k x / (R : ℂ)) (fun u => -(ℓ2 u).im)
          (seedPts (chart p v k) w) (ball c0 r0) φ'

/-- **Open part 4: the change of the seeds.** Two rays of the same angle merge, so the seeds need only be dense. -/
def ForeSeedStep : Prop :=
  ∀ p : PairParameters, p.good → ∀ (v : ℝ) (Y : Smp p → Radial) (φ : Smp p → DiskField), Measurable Y → Measurable φ →
    (∀ᵐ k ∂wpField (ps p).r, Carries p v k (Y k)) → (∀ᵐ k ∂wpField (ps p).r, Matches p v k (φ k)) →
    (∀ t : ℝ≥0, JointAt p.q (cst p) (fore p v) ((wpField (ps p).r).map (trip p Y φ)) t) →
    ∀ w : ℕ → ℂ, DenseRange w → ∀ Ω : Set ℂ, IsOpen Ω → Ω ⊆ D \ {0} → ∀ Z : ℕ → ℂ, Ω ⊆ closure (range Z ∩ Ω) →
      ∀ᵐ k ∂wpField (ps p).r, ∀ t : ℝ≥0, 0 < t → radialTip (Y k).W t ∈ Ω →
        Clause p.q ((fore p v (gap p k)).strength p.q) (D \ {0}) (seedPts (chart p v k) w) (Y k).W (φ k) t →
        Clause p.q ((fore p v (gap p k)).strength p.q) Ω Z (Y k).W (φ k) t

end IGBlueprint.Lib.N79_1For
