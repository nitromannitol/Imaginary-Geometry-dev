import IGBlueprint.Lib.N80_2FinDefs
import IGBlueprint.Lib.N76_1FinChart
import IGBlueprint.Lib.N76_1FinCurve

/-!
# Node 80.2: `pieceConv`, the mollified circle pairings converge

The proofs are those of the other group (`80.2/P27_pieceConv.lean`), with their names; what the four files repeat stands once, in `N80_2FinDefs`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Root802

open QuantumZipper LQGMetric SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
  IGBlueprint.Lib.N76_1CircleRead IGBlueprint.Lib.N76_1CircleIndex IGBlueprint.Lib.N76_1ZeroWidth
  IGBlueprint.Lib.N76_1CoupledProbe IGBlueprint.Lib.N76_1CirclePatch IGBlueprint.Lib.N76_1PushedTest
  IGBlueprint.Lib.N76_1TargetSmooth IGBlueprint.Lib.N76_1SourceMixture IGBlueprint.Lib.N76_1TargetDensity
  IGBlueprint.Lib.N76_1BumpScale IGBlueprint.Lib.N76_1Fin

-- the curve space keeps only the topology of its metric, as elsewhere in the library
attribute [-instance] curveTopology

namespace Piece

/-- The circle of radius `r` about the origin, as a curve index. -/
def circ (r : ℝ) : CurveIndex :=
  BoundedContinuousFunction.mkOfCompact ⟨fun u : UnitCircle => r • u.val, by fun_prop⟩

/-- A closed neighbourhood of a circle inside a window stays a positive distance away from the
complement of the window. -/
theorem margin (U : Window) {r : ℝ} (hsub : sphere (0:ℂ) r ⊆ points U) :
    ∃ δ > 0, ∀ z ∈ sphere (0:ℂ) r, ∀ w ∉ points U, δ < dist z w := by
  obtain ⟨δ, hδ, hth⟩ := (isCompact_sphere (0:ℂ) r).exists_cthickening_subset_open U.isOpen hsub
  refine ⟨δ, hδ, fun z hz w hw => ?_⟩
  by_contra hc
  exact hw (hth (mem_cthickening_of_dist_le w z δ _ hz (by rw [dist_comm]; exact not_lt.1 hc)))

/-- The circle with a small positive width lies in one of the analytic classes of image circles:
only a buffer around the circle itself has to lie in the window, not the disk. -/
theorem circ_good (U : Window) {r : ℝ} (hr : 0 < r) {B k n : ℕ} {s : ℝ}
    (hB : 2 * r ≤ (B : ℝ) + 1)
    (hk : ∀ z ∈ sphere (0:ℂ) r, ∀ w ∉ points U, 2 * aa k ≤ dist z w)
    (hn : (1/2 : ℝ) ^ n ≤ r) (hs : 0 < s) (hsa : s ≤ aa k) :
    (circ r, s) ∈ IGBlueprint.Lib.N76_1CircleIndex.good U (rr 0) ((B : ℝ) + 1) (aa k) (mm 0) n := by
  have hnorm : ∀ u : UnitCircle, ‖r • u.val‖ = r := fun u => by
    rw [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.1 u.property, mul_one]
  have h8 : mm 0 ≤ 1 := by unfold mm; norm_num
  have hmr : mm 0 * (1/2 : ℝ) ^ n ≤ r :=
    calc mm 0 * (1/2 : ℝ) ^ n ≤ 1 * (1/2 : ℝ) ^ n := mul_le_mul_of_nonneg_right h8 (by positivity)
      _ ≤ r := by rw [one_mul]; exact hn
  have hrr : rr 0 = 2 := by unfold rr; norm_num
  refine ⟨⟨hs, hsa⟩, fun u => ⟨?_, mem_iInter.2 fun w => ?_⟩, fun u v => ?_,
    fun z => (r : ℂ) * z, by fun_prop, fun z hz => ?_, fun u => ?_⟩
  · refine mem_closedBall_zero_iff.2 ?_
    show ‖r • u.val‖ ≤ (B : ℝ) + 1
    rw [hnorm u]
    linarith
  · exact hk (r • u.val) (mem_sphere_zero_iff_norm.2 (hnorm u)) w.val w.property
  · show mm 0 * (1/2 : ℝ) ^ n * ‖u.val - v.val‖ ≤ ‖r • u.val - r • v.val‖
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_mul_of_nonneg_right hmr (norm_nonneg _)
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    have h1 : ‖z‖ ≤ 2 := hrr ▸ mem_closedBall_zero_iff.1 hz
    calc r * ‖z‖ ≤ r * 2 := mul_le_mul_of_nonneg_left h1 hr.le
      _ ≤ (B : ℝ) + 1 := by linarith
  · show (r : ℂ) * u.val = r • u.val
    exact Complex.real_smul.symm

/-- The mollified circle test of scale `1/(N+1)` is the smoothed reading of the circle at that
width, as soon as the circle with this width lies in a class. -/
theorem read_eq (U : Window) {r : ℝ} (h : Fld U) {B k n N : ℕ}
    (hx : (circ r, ((N : ℝ) + 1)⁻¹) ∈
      IGBlueprint.Lib.N76_1CircleIndex.good U (rr 0) ((B : ℝ) + 1) (aa k) (mm 0) n) :
    h (circleTest (U := U) 0 r N) = smoothRead h (circ r) ((N : ℝ) + 1)⁻¹ := by
  have hmap : (circleUnif 0 1).map (circleEval (circ r, ((N : ℝ) + 1)⁻¹)) =
      (circleUnif 0 1).map (fun v : ℂ => 0 + r • v) := by
    refine Measure.map_congr ?_
    filter_upwards [ae_unit_circle] with v hv
    show circleEval (circ r, ((N : ℝ) + 1)⁻¹) v = 0 + r • v
    rw [zero_add]
    exact circleEval_coe (circ r, ((N : ℝ) + 1)⁻¹) ⟨v, mem_sphere_zero_iff_norm.2 hv⟩
  have hker : ∀ w, IGBlueprint.Lib.N76_1CircleIndex.test (aa_pos k) ⟨_, hx⟩ w =
      circleKernel ((N : ℝ) + 1)⁻¹ (0, r) w := fun w => by
    show targetKernel ((N : ℝ) + 1)⁻¹
      ((circleUnif 0 1).map (circleEval (circ r, ((N : ℝ) + 1)⁻¹))) w = _
    rw [hmap, literal_kernel]
  have hct : ∀ w, (circleTest (U := U) 0 r N) w = circleKernel ((N : ℝ) + 1)⁻¹ (0, r) w :=
    fun w => Classical.epsilon_spec (show ∃ f : Test U, ∀ w, f w = circleKernel ((N : ℝ) + 1)⁻¹ (0, r) w
      from ⟨_, hker⟩) w
  rw [smoothRead_eq (aa_pos k) h hx]
  congr 1
  ext w
  rw [hct w, hker w]

end Piece

theorem pieceConv : PieceConv := by
  intro U hU r hr hsub
  filter_upwards [step_chart U hU] with h hh
  obtain ⟨δ, hδ, hfar⟩ := Piece.margin U hsub
  obtain ⟨k, hk⟩ := (aa_tendsto.eventually (Iio_mem_nhds (half_pos hδ))).exists
  have hk' : aa k < δ / 2 := hk
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr (show (1/2 : ℝ) < 1 by norm_num)
  obtain ⟨M, -, hM⟩ := class_control hh 0 ⌈2 * r⌉₊ k 0
  obtain ⟨-, -, hlim⟩ := hM n
  have hB : 2 * r ≤ ((⌈2 * r⌉₊ : ℕ) : ℝ) + 1 := (Nat.le_ceil _).trans (by linarith)
  have hkk : ∀ z ∈ sphere (0:ℂ) r, ∀ w ∉ points U, 2 * aa k ≤ dist z w := fun z hz w hw => by
    have := hfar z hz w hw
    linarith
  refine ⟨rawRead h (Piece.circ r), ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨η, hη, hη'⟩ := hlim ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (scales_limit.eventually (Iio_mem_nhds (lt_min hη (aa_pos k))))
  refine ⟨N, fun m hm => ?_⟩
  have h1 : ((m : ℝ) + 1)⁻¹ < min η (aa k) := hN m hm
  have hx := Piece.circ_good U hr hB hkk hn.le (by positivity) (h1.trans_le (min_le_right _ _)).le
  rw [Piece.read_eq U h hx]
  exact hη' _ _ hx (h1.trans_le (min_le_left _ _))

end IGBlueprint.Root802
