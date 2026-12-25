import IGBlueprint.Lib.PrintedR4AGoInjLine
import IGBlueprint.PrintedR4AJointLawStmt
import IGBlueprint.Lib.PrintedR4AGoOn

/-!
# The sampled property of a coupling

Near each stretch of the singular line off the real line, the field and the drive of the coupling are
those of a line sampled from a comparison field.  `SampledOfAreaStmt` says that every coupling has
this property once the curve has the area rate.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV.R4A

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin
open QuantumZipper (H fwdHull)
open InteractingSLE LQGMetric
open SupercriticalConformalCovariance.GM24 (smoothDist)

/-- What the drive alone gives before the lifetime: its trace is a simple curve from `0` which
fills the hulls. -/
def TraceGood (w : ℝ≥0 → ℝ) (Z : ℝ≥0∞) : Prop :=
  traceFn w 0 = 0 ∧ ContinuousOn (traceFn w) {t : ℝ≥0 | (t : ℝ≥0∞) < Z} ∧
    (∀ t : ℝ≥0, (t : ℝ≥0∞) < Z →
      IsFilling (fwdHull (fun s : ℝ => w s.toNNReal) t) (traceFn w '' Icc 0 t)) ∧
    InjOn (traceFn w) {t : ℝ≥0 | (t : ℝ≥0∞) < Z}

/-- The field and the drive near a stretch are those of a line sampled from a comparison field. -/
def SampledClause (k α β x : ℝ) (z : ℂ) (w : Word) {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (h' : Ω → HField) (W : ℝ≥0 → Ω → ℝ)
    (WL : Fin w.left.length → ℝ≥0 → Ω → ℝ) (WR : Fin w.right.length → ℝ≥0 → Ω → ℝ)
    (ζ : Ω → ℝ≥0∞) : Prop :=
  ∀ G : HField → Prop, (∀ᵐ g ∂w.field k, G g) → ∀ O : Opens ℂ,
    O ≤ upperHalfPlaneOpens → IsCompact (closure (O : Set ℂ)) → ∀ᵐ p ∂μ, ∀ (q : ℚ) (t : ℝ≥0),
      (q : ℝ).toNNReal ≤ t → (t : ℝ≥0∞) < ζ p →
      Disjoint (closure (O : Set ℂ))
        (fwdHull (fun s : ℝ => W s.toNNReal p) ((q : ℝ).toNNReal : ℝ)) →
      (∀ u, (q : ℝ).toNNReal ≤ u → u ≤ t →
        (∀ i, W u p ≠ WL i u p) ∧ ∀ i, W u p ≠ WR i u p) →
      (∀ u, (q : ℝ).toNNReal ≤ u → u ≤ t → 0 < (traceFn (fun r => W r p) u).im) →
      ∃ (l : List (ℚ × ℚ)) (m : ℕ) (K : ℂ → ℝ) (g : HField),
        CutWindow α β (z - x) (polyV (z - x) l) l.length K (winC (z - x) l m) ∧
        fwdHull (fun s : ℝ => W s.toNNReal p) t ⊆ winC (z - x) l m ∧
        G g ∧
        restrictField O (g + smoothDist upperHalfPlaneOpens
            (fun y => mirrorPart α β (z - x) y - K y)) = restrictField O (h' p) ∧
        ∀ X : Stage, X = sampleStage (k, w, g) →
          N2_3.Regular w X ∧ (t : ℝ≥0∞) < X.life ∧ ∀ u ≤ t, W u p = X.W u ∧
            (∀ i, WL i u p = X.toDrive.left w i u) ∧ ∀ i, WR i u p = X.toDrive.right w i u

/-- **The remaining piece**: from the area rate, every coupling of the field with a singular line
has the sampled property. -/
def SampledOfAreaStmt : Prop :=
  ∀ (k α β x θ : ℝ) (z : ℂ) (b : Steps), flowing k → -chi k < α → 0 < z.im → b.valid →
    (b.word k x θ).ready → AreaRate k α β x θ z b →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (h' : Ω → HField) (W : ℝ≥0 → Ω → ℝ)
      (WL : Fin (b.word k x θ).left.length → ℝ≥0 → Ω → ℝ)
      (WR : Fin (b.word k x θ).right.length → ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞),
      Measurable h' →
      HasLawOn μ (fun ω => Exist.flowField (-x) (-(θ * QuantumZipper.chiC k)) (h' ω))
        (gffLaw hWin (mirrorMean b α β z)) →
      Before.LineLocal k α β (b.word k x θ).ρL (b.word k x θ).ρR (z - x) μ h' W WL WR ζ →
      (∀ᵐ ω ∂μ, SingularPath (b.word k x θ).xL (b.word k x θ).xR (b.word k x θ).ρL
          (b.word k x θ).ρR (z - x) (fun t => W t ω) (fun i t => WL i t ω) (fun i t => WR i t ω)
          (ζ ω) ∧ TraceGood (fun t => W t ω) (ζ ω)) →
      SampledClause k α β x z (b.word k x θ) μ h' W WL WR ζ

end IGBlueprint.PrintedIV.R4A
