import IGBlueprint.Lib.N8_2ArcDefs

/-! Node 8.2 cards 34 to 36: definitions of the two statements about the charts. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Arc
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Geometry (CodedCursor)
open IGBlueprint.Lib.N42_1ChartRead (K)
open IGBlueprint.Lib.N42_1RecordOperations (mapCurve compCode)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

local instance : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact

/-! ## The two statements about the charts -/

/-- The chart of the pocket of a far curve is close to the identity (card 34). -/
def FarChartData (C : ℝ) : Prop := ∀ (R ξ : ℝ) (q : Curve), C ≤ R → FarCurve R ξ q →
  MapsTo (incident q 1).chart (closure half) (closure half) ∧
  (∀ z ∈ closure half, sdist ((incident q 1).chart z) z ≤ C / R) ∧
  (∀ x : ℝ, (incident q 1).chart (realPt x) ≠ pole) ∧
  (∃ h : ℝ → ℝ, StrictMonoOn h (Ici 0) ∧ ContinuousOn h (Ici 0) ∧
    (∀ x, 0 ≤ x → (incident q 1).chart (realPt x) = realPt (h x)) ∧
    ∀ x : ℝ, 0 ≤ x → x ≤ R / C → |h x - x| ≤ C * x * (1 + x) / R) ∧
  ∃ (φ : ℝ → ℝ) (r₁ : ℝ), R / C ≤ r₁ ∧ StrictMonoOn φ (Icc 0 r₁) ∧ ContinuousOn φ (Icc 0 r₁) ∧
    φ 0 = 0 ∧ φ r₁ = -ξ ∧
    (∀ x ∈ Icc 0 r₁, (incident q 1).chart (realPt (-x)) = realPt (-(φ x))) ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ R / C → |φ x - x| ≤ C * x * (1 + x) / R) ∧
    ∀ᵐ x ∂volume.restrict (Ioi r₁), ¬ ∀ᶠ y in 𝓝 x,
      (incident q 1).chart (realPt (-y)) ∈ range realPt

/-- The two charts of the finished arcs read through the chart of the past (card 35). -/
def LastChartData (w : Wall) (z : CodedCursor) : Prop := ∃ l y : ℝ, ∃ σ : ℝ → ℝ, 0 < l ∧ 0 ≤ y ∧
  N42_1ChartRead.eval z.1 (realPt y) = pt 0 ∧
  N42_1ChartRead.eval z.1 (realPt (l + y)) = realPt 1 ∧
  N42_1ChartRead.eval z.1 pole = pole ∧
  (∀ a ∈ closure half, a ≠ pole → N42_1ChartRead.eval z.1 a ≠ pole) ∧
  (∀ a ∈ closure half, N42_1ChartRead.eval z.1 a ∈ range realPt → a ∈ range realPt) ∧
  StrictMonoOn σ (Ici 0) ∧ ContinuousOn σ (Ici 0) ∧ Tendsto σ atTop atTop ∧ 0 ≤ σ 0 ∧
  (∀ t, 0 ≤ t → N42_1ChartRead.eval z.1 (realPt (-t)) = realPt (-(σ t))) ∧
  (∀ u < 0, N42_1ChartRead.eval z.1 (realPt (-u)) ∈ Side.left.physicalRay →
    |(value (N42_1ChartRead.eval z.1 (realPt (-u)))).re| ≤ σ 0) ∧
  (∀ x : K, N7_3Pocket.wallChartAt .right 1 (z.2.2.2.join (mapCurve z.1 (alongRay .left))) x =
    N42_1ChartRead.eval z.1 (affSph l y x)) ∧
  (∃ v0 : Wall, v0.valid ∧ (∀ i, v0.diff i ≠ 0) ∧ ∃ S : Finset ℝ, ∀ r, 0 < r → r ∉ S →
    open Classical in
    (if ∀ᶠ a in 𝓝 r, N42_1ChartRead.eval z.1 (realPt (-(l * a - y))) ∈ Side.left.physicalRay
      then w.val |(value (N42_1ChartRead.eval z.1 (realPt (-(l * r - y))))).re| else 0) = v0.val r) ∧
  ∀ (R ξ : ℝ) (q : Curve), 0 < R → FarCurve R ξ q → ∃ m b : ℝ, 0 < m ∧ 0 ≤ b ∧
    (incident q 1).chart (realPt b) = realPt y ∧
    (incident q 1).chart (realPt (m + b)) = realPt (l + y) ∧
    ∀ x : K, N7_3Pocket.wallChartAt .right 1 (z.2.2.2.join (mapCurve z.1 q)) x =
      N42_1ChartRead.eval z.1 ((incident q 1).chart (affSph m b x))

end IGBlueprint.Lib.N8_2Arc
