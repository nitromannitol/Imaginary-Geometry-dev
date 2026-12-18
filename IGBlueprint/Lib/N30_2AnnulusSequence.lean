import IGBlueprint.Lib.N30_2AnnulusTests
import IGBlueprint.Lib.N30_2AnnulusPairing

/-! The annular probability test sequence has shrinking support and
vanishing surviving Green covariance whenever the hole contains a
connected compact trace from the seed to the fixed stub radius. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open QuantumZipper LQGMetric InteractingSLE.GFF

namespace IGBlueprint.Lib.N30_2AnnulusSequence

open N30_2AnnulusTests N30_2AnnulusPairing

/-- A connected set containing the center and reaching a given radius
meets every intermediate circle. -/
theorem exists_sphere_mem_of_connected {K : Set ℂ} (hK : IsPreconnected K) {z : ℂ} (hz : z ∈ K)
    {R : ℝ} (hR : ∃ w ∈ K, R ≤ dist w z) {r : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) :
    ∃ w ∈ sphere z r, w ∈ K := by
  let F (w : ℂ) := dist w z
  have hF : Continuous F := continuous_id.dist continuous_const
  have hI := (hK.image F hF.continuousOn).ordConnected
  obtain ⟨w,hw,hwr⟩ := hR
  have h0 : (0:ℝ) ∈ F '' K := ⟨z,hz,dist_self _⟩
  have hmax : dist w z ∈ F '' K := ⟨w,hw,rfl⟩
  obtain ⟨v,hv,he⟩ := hI.out h0 hmax ⟨hr,hrR.trans hwr⟩
  exact ⟨v,mem_sphere.2 he,hv⟩

/-- A prescribed numerical covariance upper bound tending to zero. -/
def annulusVarianceBound (n : ℕ) : ℝ := (2*Real.pi)^3 * (64*expNegInvGlue 1/bumpMass) / (n+1)

theorem annulusVarianceBound_nonneg (n : ℕ) : 0 ≤ annulusVarianceBound n := by
  unfold annulusVarianceBound
  exact div_nonneg (mul_nonneg (by positivity [Real.pi_pos]) (div_nonneg (mul_nonneg (by norm_num) (expNegInvGlue.nonneg _)) bumpMass_pos.le)) (by positivity)

theorem tendsto_annulusVarianceBound : Tendsto annulusVarianceBound atTop (𝓝 0) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat ((2*Real.pi)^3*(64*expNegInvGlue 1/bumpMass))).comp (tendsto_add_atTop_nat 1)
  apply h.congr
  intro n
  change (2*Real.pi)^3*(64*expNegInvGlue 1/bumpMass) / ((n+1:ℕ):ℝ) = annulusVarianceBound n
  unfold annulusVarianceBound
  push_cast
  rfl

/-- A single deterministic test family works for every surviving
subdomain missing any connected stub of the prescribed radius. -/
theorem exists_annulus_test_sequence {U : TopologicalSpace.Opens ℂ} (hU : ZBAdmissible U)
    (z : ℂ) {R : ℝ} (hR : 0 < R) (hB : closedBall z R ⊆ U) :
    ∃ φ : ℕ → TestOn U,
      (∀ n, tsupport (φ n) ⊆ ball z (R/(n+1))) ∧ (∀ n w, 0 ≤ φ n w) ∧ (∀ n, ∫ w, φ n w = 1) ∧
        ∀ n (A : TopologicalSpace.Opens ℂ), A ≤ U → ∀ K : Set ℂ, K ⊆ (A : Set ℂ)ᶜ → IsPreconnected K →
          z ∈ K → (∃ w ∈ K, R ≤ dist w z) → zeroGFFTestCov A (φ n) (φ n) ≤ annulusVarianceBound n := by
  let r (n : ℕ) := R/((n:ℝ)+1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hrR (n : ℕ) : r n ≤ R := (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).2 (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n])
  have htest (n : ℕ) := exists_normalized_annulus_test z (Nat.succ_pos n) (hr n)
    ((closedBall_subset_closedBall (hrR n)).trans hB)
  choose a ha harn φ hφS hφ0 hφM hφQ using htest
  refine ⟨φ,fun n w hw => ?_,hφ0,hφM,fun n A hAU K hKA hK hz hreach => ?_⟩
  · rw [mem_ball,dist_eq_norm]
    exact (hφS n hw).2
  · have hcross (s : ℝ) (hs : s ∈ Ioo (a n) (r n)) : ∃ w ∈ sphere z s, w ∉ (A : Set ℂ) := by
      obtain ⟨w,hw,hwK⟩ := exists_sphere_mem_of_connected hK hz hreach (ha n |>.le.trans hs.1.le) (hs.2.le.trans (hrR n))
      exact ⟨w,hw,hKA hwK⟩
    refine (ambient_cov_le_annulus hU hAU (φ n) (ha n) (hφS n) hcross).trans ?_
    unfold annulusVarianceBound
    have h := mul_le_mul_of_nonneg_left (hφQ n) (by positivity : 0 ≤ (2*Real.pi)^3)
    push_cast at h
    convert h using 1 <;> ring

end IGBlueprint.Lib.N30_2AnnulusSequence
