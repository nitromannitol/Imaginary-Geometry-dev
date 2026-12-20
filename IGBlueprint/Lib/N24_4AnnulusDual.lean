import IGBlueprint.Lib.N24_4Remote
import IGBlueprint.Lib.N24_4CutBound

/-! Admissibility of an annular test measure and the uniform bound along
any sequence of annuli with inner radius tending to infinity. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology QuantumZipper QuantumZipper.K3
open scoped RealInnerProductSpace ENNReal
namespace IGBlueprint.Lib.N24_4
open N4_5P Real

theorem annulus_admissible {U : Set ℂ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hz : ∀ r ∈ Icc a b, ∃ z, ‖z‖ = r ∧ z ∉ U)
    {w : ℂ → ℝ} (hw : Continuous w) (hk : HasCompactSupport w) (hp : ∀ z, 0 ≤ w z)
    (hs : Function.support w ⊆ ann 0 a b) :
    IsAdmissibleDual univ (zeroSpace U) (volume.withDensity fun z => ENNReal.ofReal (w z)) := by
  refine admissible_bound (isGoodMeas_withDensity hw hk)
    (C := Real.sqrt (4 * π ^ 2 * (2 * π)) * (b * Real.sqrt (∫ z, w z ^ 2))) ?_
  intro f hf
  simpa only [gradFeat_zero (ground_space univ),sub_zero] using
    annulus_error ha hb hz hf (ground_space univ).zero_mem (fun _ _ => rfl) hw hk hp hs

theorem annulus_uniform {U : ℕ → Set ℂ} (hU : Antitone U)
    {μ : Measure ℂ} (hμ : IsAdmissibleDual univ (zeroSpace (U 0)) μ)
    {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (ht : Tendsto a atTop atTop)
    (hz : ∀ n, ∀ᶠ m in atTop, ∀ r ∈ Icc (a n) (b n), ∃ z, ‖z‖ = r ∧ z ∉ U m)
    {w : ℕ → ℂ → ℝ} (hw : ∀ n, Continuous (w n)) (hk : ∀ n, HasCompactSupport (w n))
    (hp : ∀ n z, 0 ≤ w n z) (hs : ∀ n, Function.support (w n) ⊆ ann 0 (a n) (b n))
    {M : ℝ} (hM : 0 < M) (hbw : ∀ n, b n * Real.sqrt (∫ z, w n z ^ 2) ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᶠ m in atTop, |dualCov (U m) (zeroSpace (U m)) μ
      (volume.withDensity fun z => ENNReal.ofReal (w n z))| < ε := by
  refine dual_far hU hμ (C := Real.sqrt (4 * π ^ 2 * (2 * π)) * M) (by positivity) ?_ hε
  intro g hg
  obtain ⟨R,hR⟩ := hg.2.1.isBounded.subset_ball (0 : ℂ)
  filter_upwards [ht.eventually_ge_atTop R] with n hn
  have hgz : ∀ z, a n ≤ ‖z‖ → g z = 0 := by
    intro z h
    by_contra h'
    have hz' := hR (subset_tsupport g (show z ∈ Function.support g from h'))
    rw [Metric.mem_ball,dist_zero_right] at hz'
    exact (hn.trans h).not_gt hz'
  filter_upwards [hz n] with m hm
  refine ⟨annulus_admissible (ha n) (hb n) hm (hw n) (hk n) (hp n) (hs n),?_⟩
  intro f hf
  refine (annulus_error (ha n) (hb n) hm hf hg hgz (hw n) (hk n) (hp n) (hs n)).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbw n) (by positivity))
    (norm_nonneg _)

end IGBlueprint.Lib.N24_4
