import IGBlueprint.S18Data
import IGBlueprint.Lib.N4_5ZX
import IGBlueprint.Lib.N4_5CompactMeanLimit

/-!
# Node 18.1: the independent steps

Exact statements, as propositions, of the steps of the proof which do not depend on each other.

* `SideIndex`: for a simple middle chord the winding number side is the incident pocket.
* `IndexStable`: the winding number side does not change under small Fréchet perturbations.
* `CritChar`: the conditional law of the field given the whole critical counterflow path, off the
  trace: the mean is the limit of the stage means, the covariance is that of the complement.
* `FreshMiss`: almost every real point between the end marks is missed by the rest of the path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N18_1Fin

open IGBlueprint
open IGBlueprint.Lib.N4_5K (offTr gCF)

/-- The winding side of a simple middle chord is its left pocket. -/
def SideIndex : Prop :=
  ∀ y : Curve, Middle y → ∀ z ∈ points Vstrip, pt (stripToH z) ∉ y.trace →
    (onLeft y z ↔ z ∈ stripSide y .left)

/-- The winding side is stable under small perturbations of the whole chord. -/
def IndexStable : Prop :=
  ∀ c : Curve, halfChord c → ∀ z ∈ points Vstrip, pt (stripToH z) ∉ c.trace →
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : Curve, halfChord y → c.fd y < δ → (onLeft c z ↔ onLeft y z)

/-- The word of the critical counterflow. -/
abbrev cw (K : ℝ) : Word := .adjacent (crit K) (crit K)

/-- The times increasing to the closing time of a point. -/
def toClose (a : Stage) (z : ℂ) : Filter ℝ≥0 :=
  comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] N4_5ClosingMean.closing a z)

/-- The stage means converge locally uniformly off the critical trace, up to closing. -/
def MeanLimit (K : ℝ) : Prop :=
  ∀ᵐ a ∂stageLaw K (cw K), ∀ z ∈ offTr a.path, ∃ (r : ℝ) (m : ℂ → ℝ), 0 < r ∧
    TendstoUniformlyOn (fun (s : ℝ≥0) (y : ℂ) => N4_5W.stageMean K (cw K) a s y) m (toClose a z)
      (Metric.ball z r)

/-- The field given the whole critical counterflow path, off the trace, once the means converge. -/
def CritChar : Prop :=
  ∀ K : ℝ, narrow K → MeanLimit K →
    ∃ M : Curve → ℂ → ℝ, Measurable (fun x : ℂ × Curve => M x.2 x.1) ∧
    (∀ᵐ a ∂stageLaw K (cw K), ∀ z ∈ offTr a.path,
      Tendsto (fun s : ℝ≥0 => N4_5W.stageMean K (cw K) a s z) (toClose a z) (𝓝 (M a.path z))) ∧
    ∀ᵐ c ∂chordal K (cw K), LocallyIntegrableOn (M c) (offTr c) ∧
      ∀ [IsFiniteMeasure (paired K (cw K))] (Φ : HTest), tsupport (Φ : ℂ → ℝ) ⊆ offTr c →
        ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂(paired K (cw K)).condKernel c =
          gCF (offTr c) (M c) Φ

/-- After any rational time, almost no real point strictly between the images of the two end marks
is visited by the rest of the critical path, in the centred chart of that time. -/
def FreshMiss : Prop :=
  ∀ K : ℝ, narrow K → ∀ᵐ a ∂stageLaw K (cw K), ∀ q : ℚ≥0, ∀ᵐ x : ℝ,
    x ∈ Ioo (a.V .left 0 (q : ℝ≥0) - a.W (q : ℝ≥0)) (a.V .right 0 (q : ℝ≥0) - a.W (q : ℝ≥0)) →
      ∀ u : ℝ, 0 ≤ u →
        InteractingSLE.loewnerTip (QuantumZipper.RS.shiftDrive a.realDriver ((q : ℝ≥0) : ℝ)) u ≠ (x : ℂ)

end IGBlueprint.Lib.N18_1Fin
