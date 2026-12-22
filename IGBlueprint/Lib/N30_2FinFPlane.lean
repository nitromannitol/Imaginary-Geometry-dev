import IGBlueprint.Lib.N30_2CommonSeedAnalytic
import IGBlueprint.Lib.N25_1FinPos
import IGBlueprint.Lib.N21_2FinModA

/-!
# Node 30.2, step F: the relative mark of two stubs in the plane

`cov_le`: an annular test of the plane has small Green variance off a compact connected set which crosses the annulus.
`recovers_plane`: the companion of `N30_2CommonSeedAnalytic.recovers_relative_mark_of_stubs` in the plane, where one turn
changes the mean by a constant.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped Real
open IGBlueprint QuantumZipper LQGMetric LQGMetric.MarkovZB InteractingSLE.GFF

namespace IGBlueprint.Lib.N30_2FinF

open N30_2AnnulusTests N30_2AnnulusPairing N30_2AnnulusSequence N30_2VarianceMoment N30_2CommonSeedLimit
open N22_1Fin (Anch gc_le gc_self rz_smul)

/-- The variance of an annular test off a set which crosses the annulus. -/
theorem cov_le {A : TopologicalSpace.Opens ℂ} (hA : Anch A) (hne : (A : Set ℂ).Nonempty) (φ : TestC) {z : ℂ} {a b : ℝ}
    (ha : 0 < a) (hφ : tsupport φ ⊆ {w : ℂ | ‖w - z‖ ∈ Ioo a b})
    (hcross : ∀ r ∈ Ioo a b, ∃ w ∈ sphere z r, w ∉ (A : Set ℂ)) :
    greenCov A φ φ ≤ (2 * π) ^ 3 * ∫ w, (φ w * ‖w - z‖) ^ 2 := by
  refine gc_le hA hne (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)) fun f => ?_
  have hf := f.2
  have h0 : ∀ r ∈ Ioo a b, ∃ w ∈ sphere z r, f.1 w = 0 := fun r hr => by
    obtain ⟨w, hw, hwA⟩ := hcross r hr
    exact ⟨w, hw, image_eq_zero_of_notMem_tsupport fun hs => hwA (hf.2.2 hs)⟩
  have h1 := annulus_pairing_sq φ φ.continuous φ.hasCompactSupport (hf.1.of_le (by simp)) hf.2.1 ha hφ h0
  have h2 : ∫ w, ‖fderiv ℝ f.1 w‖ ^ 2 = 2 * π * dirichletEnergyOn A f.1 := by
    rw [QuantumZipper.K3.energy_eq_of_tsupport_subset hf.2.2, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rw [h2] at h1
  refine h1.trans_eq ?_
  show _ = _ * dirichletEnergyOn A f.1
  ring

/-- **Annular tests of the plane.** -/
theorem exists_plane_tests (z : ℂ) {R : ℝ} (hR : 0 < R) :
    ∃ φ : ℕ → TestC, (∀ n, ∫ w, φ n w = 1) ∧ ∀ n (K : Set ℂ), IsCompact K → IsPreconnected K → z ∈ K →
      (∃ w ∈ K, R ≤ dist w z) → 0 ≤ greenCov Kᶜ (φ n) (φ n) ∧ greenCov Kᶜ (φ n) (φ n) ≤ annulusVarianceBound n ∧
        ∀ t : ℝ, greenCov Kᶜ (t • φ n : TestC) (t • φ n : TestC) = t ^ 2 * greenCov Kᶜ (φ n) (φ n) := by
  have htest (n : ℕ) := exists_normalized_annulus_test (U := ⊤) z (Nat.succ_pos n) hR (subset_univ _)
  choose a ha haR φ hφS hφ0 hφM hφQ using htest
  refine ⟨φ, hφM, fun n K hKc hK hz hreach => ?_⟩
  have hcl := hKc.isClosed
  let A : TopologicalSpace.Opens ℂ := ⟨Kᶜ, hcl.isOpen_compl⟩
  have hA : Anch A := by
    obtain ⟨w, hw, hd⟩ := hreach
    exact N25_1Fin.anch_compl_at hcl ⟨⟨z, hz⟩, hK⟩ hz ⟨w, hw, fun h => by rw [h, dist_self] at hd; linarith⟩
  have hne : (A : Set ℂ).Nonempty := by
    by_contra h
    have h1 : Kᶜ = ∅ := not_nonempty_iff_eq_empty.1 h
    rw [compl_empty_iff] at h1
    exact noncompact_univ ℂ (h1 ▸ hKc)
  refine ⟨N22_1Fin.gc_nonneg hA hne (φ n), ?_, fun t => ?_⟩
  · have hcross : ∀ s ∈ Ioo (a n) R, ∃ w ∈ sphere z s, w ∉ (A : Set ℂ) := fun s hs => by
      obtain ⟨w, hw, hwK⟩ := exists_sphere_mem_of_connected hK hz hreach ((ha n).le.trans hs.1.le) hs.2.le
      exact ⟨w, hw, fun h => h hwK⟩
    refine (cov_le hA hne (φ n) (ha n) (hφS n) hcross).trans ?_
    unfold annulusVarianceBound
    have h := mul_le_mul_of_nonneg_left (hφQ n) (by positivity : 0 ≤ (2 * π) ^ 3)
    push_cast at h
    convert h using 1
    ring
  · show greenCov A _ _ = _ * greenCov A _ _
    rw [gc_self hA, gc_self hA, rz_smul hA hne, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- The residual of the field at an observed stub vanishes along the annular tests. -/
theorem residual_tendsto {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {z : ℂ} {r : ℝ} {φ : ℕ → TestC} (hφV : ∀ n (K : Set ℂ), IsCompact K → IsPreconnected K →
      z ∈ K → (∃ w ∈ K, r ≤ dist w z) → 0 ≤ greenCov Kᶜ (φ n) (φ n) ∧ greenCov Kᶜ (φ n) (φ n) ≤ annulusVarianceBound n ∧
        ∀ t : ℝ, greenCov Kᶜ (t • φ n : TestC) (t • φ n : TestC) = t ^ 2 * greenCov Kᶜ (φ n) (φ n))
    {A : Ω → Window} {K : Ω → Set ℂ} (hgeo : ∀ᵐ ω ∂P, points (A ω) = (K ω)ᶜ ∧ IsCompact (K ω) ∧ IsPreconnected (K ω) ∧
      z ∈ K ω ∧ ∃ w ∈ K ω, r ≤ dist w z) {h M : Ω → Fld ⊤} (hh : AEMeasurable h P) (hM : AEMeasurable M P) (hG : G ≤ mΩ)
    (hc : GreenGiven P G (fun ω => h ω - M ω) (fun _ => 0) (points ∘ A)) :
    TendstoInMeasure P (fun n ω => (h ω - M ω) (φ n)) atTop fun _ => 0 := by
  have hYm (n : ℕ) : AEMeasurable (fun ω => (h ω - M ω) (φ n)) P :=
    ((measurable_distOn_apply (φ n)).comp_aemeasurable hh).sub ((measurable_distOn_apply (φ n)).comp_aemeasurable hM)
  have hmoment (n : ℕ) : Integrable (fun ω => ((h ω - M ω) (φ n)) ^ 2) P ∧
      (∫ ω, ((h ω - M ω) (φ n)) ^ 2 ∂P) ≤ annulusVarianceBound n := by
    refine sqMoment_le_of_condChar hG (hYm n) (V := fun ω => greenCov (points (A ω)) (φ n) (φ n)) ?_ fun t => ?_
    · filter_upwards [hgeo] with ω ⟨h1, h2, h3, h4, h5⟩
      rw [h1]
      exact ⟨(hφV n _ h2 h3 h4 h5).1, (hφV n _ h2 h3 h4 h5).2.1⟩
    · have he : (fun ω => Complex.exp (Complex.I * ((t * (h ω - M ω) (φ n) : ℝ) : ℂ))) =
          fun ω => cis ((h ω - M ω) (t • φ n)) := by
        funext ω
        rw [map_smul, smul_eq_mul]
        unfold cis
        rw [mul_comm]
      rw [he]
      filter_upwards [hc.2.2 (t • φ n), hgeo] with ω hω ⟨h1, h2, h3, h4, h5⟩
      rw [hω]
      show charGaussian 0 (greenCov (points (A ω)) (t • φ n : TestC) (t • φ n : TestC)) = _
      rw [h1, (hφV n _ h2 h3 h4 h5).2.2 t]
      unfold charGaussian
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring
  exact tendstoInMeasure_zero_of_sqMoment hYm tendsto_annulusVarianceBound (fun n => (hmoment n).1) fun n => (hmoment n).2

/-- **The relative mark of two stubs in the plane.** -/
theorem recovers_plane {Ω X : Type} {G₁ G₂ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω}
    [IsProbabilityMeasure P] {R : Ω → X} (hR : AEMeasurable R P) {p : ℝ} (hp : 0 < p) (z : ℂ) {r : ℝ} (hr : 0 < r)
    {h : Ω → Fld ⊤} (hh : AEMeasurable h P) {M₁ M₂ : Ω → Fld ⊤} (hM₁ : AEMeasurable M₁ P) (hM₂ : AEMeasurable M₂ P)
    (hG₁ : G₁ ≤ mΩ) (hG₂ : G₂ ≤ mΩ) {A₁ A₂ : Ω → Window} {K₁ K₂ : Ω → Set ℂ} {k₁ k₂ : Ω → ℤ}
    (hgeo₁ : ∀ᵐ ω ∂P, points (A₁ ω) = (K₁ ω)ᶜ ∧ IsCompact (K₁ ω) ∧ IsPreconnected (K₁ ω) ∧ z ∈ K₁ ω ∧
      ∃ w ∈ K₁ ω, r ≤ dist w z)
    (hgeo₂ : ∀ᵐ ω ∂P, points (A₂ ω) = (K₂ ω)ᶜ ∧ IsCompact (K₂ ω) ∧ IsPreconnected (K₂ ω) ∧ z ∈ K₂ ω ∧
      ∃ w ∈ K₂ ω, r ≤ dist w z)
    (hc₁ : GreenGiven P G₁ (fun ω => h ω - M₁ ω) (fun _ => 0) (points ∘ A₁))
    (hc₂ : GreenGiven P G₂ (fun ω => h ω - M₂ ω) (fun _ => 0) (points ∘ A₂))
    {m₁ m₂ : X → Fld ⊤} (hm₁ : Measurable m₁) (hm₂ : Measurable m₂)
    (hs₁ : ∀ᵐ ω ∂P, M₁ ω = m₁ (R ω) + (p * (k₁ ω : ℝ)) • regular ⊤ fun _ => 1)
    (hs₂ : ∀ᵐ ω ∂P, M₂ ω = m₂ (R ω) + (p * (k₂ ω : ℝ)) • regular ⊤ fun _ => 1) :
    Recovers P R fun ω => k₁ ω - k₂ ω := by
  obtain ⟨φ, hφM, hφV⟩ := exists_plane_tests z hr
  have hone : ∀ n, regular ⊤ (fun _ => 1) (φ n) = 1 := fun n => by
    rw [N21_2Fin.regular_const, one_mul]; exact hφM n
  refine recovers_relative_integer hR hp (residual_tendsto hφV hgeo₁ hh hM₁ hG₁ hc₁)
    (residual_tendsto hφV hgeo₂ hh hM₂ hG₂ hc₂)
    (U₁ := fun _ _ => 1) (U₂ := fun _ _ => 1) (ae_of_all _ fun _ => tendsto_const_nhds)
    (ae_of_all _ fun _ => tendsto_const_nhds) (F := fun n s => m₂ s (φ n) - m₁ s (φ n))
    (fun n => ((measurable_distOn_apply (φ n)).comp hm₂).sub ((measurable_distOn_apply (φ n)).comp hm₁)) fun n => ?_
  filter_upwards [hs₁, hs₂] with ω h₁ h₂
  show m₂ (R ω) (φ n) - m₁ (R ω) (φ n) = (h ω - M₁ ω) (φ n) - (h ω - M₂ ω) (φ n) + p * (k₁ ω : ℝ) * 1 - p * (k₂ ω : ℝ) * 1
  rw [h₁, h₂]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul,
    hone]
  ring

end IGBlueprint.Lib.N30_2FinF
