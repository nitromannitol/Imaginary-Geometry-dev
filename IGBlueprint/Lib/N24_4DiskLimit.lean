import IGBlueprint.Lib.N24_4DiskMeasure
import IGBlueprint.Lib.N24_4SplitLimit

/-! Late cuts ground a growing family of test densities. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology QuantumZipper QuantumZipper.K3
open scoped RealInnerProductSpace ENNReal
namespace IGBlueprint.Lib.N24_4
open Metric Real

theorem disk_limit {U : ℕ → Set ℂ} (hU : Antitone U)
    (hz : ∀ b, ∀ᶠ m in atTop, ∀ r ∈ Ioc 0 b, ∃ z, ‖z‖ = r ∧ z ∉ U m)
    {μ : Measure ℂ} (hμ : IsAdmissibleDual univ (zeroSpace (U 0)) μ)
    {b : ℕ → ℝ} (hb : ∀ n, 0 < b n)
    {w : ℕ → ℂ → ℝ} (hw : ∀ n, Continuous (w n)) (hk : ∀ n, HasCompactSupport (w n))
    (hp : ∀ n z, 0 ≤ w n z) (hs : ∀ n, Function.support (w n) ⊆ closedBall 0 (b n))
    {M : ℝ} (hM : 0 < M) (hbw : ∀ n, b n * Real.sqrt (∫ z, w n z ^ 2) ≤ M)
    (ht : Tendsto (fun n => Real.sqrt (∫ z, w n z ^ 2)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᶠ m in atTop, |dualCov (U m) (zeroSpace (U m)) μ
      (volume.withDensity fun z => ENNReal.ofReal (w n z))| < ε := by
  let K := Real.sqrt (4 * π ^ 2 * (2 * π))
  have hK : 0 < K := by unfold K; positivity
  refine split_limit hU hμ (mul_pos hK hM) ?_ hε
  intro g hg
  obtain ⟨R,hR⟩ := hg.2.1.isBounded.subset_ball (0 : ℂ)
  let L := max R 1
  have hL : 0 < L := by unfold L; positivity
  have hgz : ∀ z, L ≤ ‖z‖ → g z = 0 := by
    intro z h
    by_contra h'
    have hz' := hR (subset_tsupport g (show z ∈ Function.support g from h'))
    rw [mem_ball,dist_zero_right] at hz'
    exact ((le_max_left _ _).trans h).not_gt hz'
  refine ⟨fun n => K * (L * Real.sqrt (∫ z, w n z ^ 2)),?_,Eventually.of_forall fun n => ?_⟩
  · simpa only [mul_zero] using (ht.const_mul L).const_mul K
  filter_upwards [hz (b n),hz (max L (b n))] with m hm hm'
  refine ⟨disk_admissible (hb n) hm (hw n) (hk n) (hp n) (hs n),?_⟩
  intro f hf
  rw [density_eq (hw n) (hp n)]
  refine (split_bound hL (hb n) hm' hf hg hgz (compact_mem (hw n) (hk n)) (hs n)).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hbw n) hK.le) (norm_nonneg _))

end IGBlueprint.Lib.N24_4
