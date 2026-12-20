import IGBlueprint.Lib.N30_2AnnulusBumps

/-! Finite sums of separated smooth probability bumps, with all
cross terms zero by their disjoint annular supports. Normalizing the
mass gives shrinking tests of mass one and radial weighted square
norm bounded by a fixed constant divided by the number of bumps. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open QuantumZipper LQGMetric InteractingSLE.GFF

namespace IGBlueprint.Lib.N30_2AnnulusTests

open N30_2AnnulusBumps

/-- The weighted square of any fixed compact test is integrable. -/
theorem integrable_weighted_sq {U : TopologicalSpace.Opens ℂ} (z : ℂ) (φ : TestOn U) :
    Integrable fun w => (φ w*‖w-z‖)^2 := by
  let g : ℂ → ℝ := φ
  have hgK : HasCompactSupport g := φ.hasCompactSupport
  have hg : Continuous g := φ.continuous
  have hK : HasCompactSupport (fun w => g w*‖w-z‖) := hgK.mul_right
  have hcont : Continuous (fun w : ℂ => (g w*‖w-z‖)^2) := (hg.mul (continuous_id.sub continuous_const).norm).pow 2
  exact hcont.integrable_of_hasCompactSupport (hK.comp_left (g := fun t : ℝ => t^2) (by simp))

/-- A nonnegative sum of `n` disjoint separated bumps supported at
positive distance from the seed has mass `n` and weighted squared
integral at most a constant times `n`. -/
theorem exists_annulus_mass_tests {U : TopologicalSpace.Opens ℂ} (z : ℂ) (n : ℕ)
    {r : ℝ} (hr : 0 < r) (hB : closedBall z r ⊆ U) :
    ∃ a : ℝ, 0 < a ∧ a < r ∧ ∃ φ : TestOn U,
      tsupport φ ⊆ {w : ℂ | ‖w-z‖ ∈ Ioo a r} ∧ (∀ w, 0 ≤ φ w) ∧ (∫ w, φ w) = n ∧
      (∫ w, (φ w*‖w-z‖)^2) ≤ n*(64*expNegInvGlue 1/bumpMass) := by
  induction n generalizing r with
  | zero =>
    refine ⟨r/2,by positivity,by linarith,0,?_,?_,?_,?_⟩
    · simp
    · simp
    · simp
    · simp
  | succ n ih =>
    have hr₀ : 0 < r/4 := by positivity
    have hB₀ : closedBall z (r/4) ⊆ U := (closedBall_subset_closedBall (show r/4 ≤ r by linarith)).trans hB
    obtain ⟨a,ha,har,ψ,hψS,hψ0,hψM,hψQ⟩ := ih hr₀ hB₀
    have hB₁ : closedBall z (2*(r/2)) ⊆ U := by simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using hB
    let φ := annulusBump z (r/2) (by positivity) hB₁
    have hφS : tsupport φ ⊆ {w : ℂ | ‖w-z‖ ∈ Ioo ((r/2)/2) (2*(r/2))} := tsupport_annulusBump z _ _ _
    have hφ0 := annulusBump_nonneg z (r/2) (by positivity) hB₁
    have hφM := integral_annulusBump z (r/2) (by positivity) hB₁
    have hφQ := annulusBump_weighted_sq_le z (r/2) (by positivity) hB₁
    refine ⟨a,ha,by linarith,ψ+φ,?_,?_,?_,?_⟩
    · change tsupport (fun w => ψ w+φ w) ⊆ _
      refine (tsupport_add (f := ⇑ψ) (g := ⇑φ)).trans (union_subset ?_ ?_)
      · intro w hw
        have h := hψS hw
        exact ⟨h.1,h.2.trans (by linarith)⟩
      · intro w hw
        have h := hφS hw
        exact ⟨by linarith [h.1],by linarith [h.2]⟩
    · intro w
      change 0 ≤ ψ w+φ w
      exact add_nonneg (hψ0 _) (hφ0 _)
    · change (∫ w, ψ w+φ w) = (n+1:ℕ)
      rw [integral_add (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport)
        (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport),hψM,hφM]
      push_cast
      rfl
    · have hpoint (w : ℂ) : ((ψ w+φ w)*‖w-z‖)^2 = (ψ w*‖w-z‖)^2+(φ w*‖w-z‖)^2 := by
        by_cases hw : ψ w = 0
        · simp [hw]
        · have hψw := hψS (subset_tsupport _ hw)
          have hφw : φ w = 0 := image_eq_zero_of_notMem_tsupport fun hs => by
            have h := hφS hs
            linarith [hψw.2,h.1]
          simp [hφw]
      change (∫ w, ((ψ w+φ w)*‖w-z‖)^2) ≤ (n+1:ℕ)*_
      simp_rw [hpoint]
      rw [integral_add (integrable_weighted_sq z ψ) (integrable_weighted_sq z φ)]
      have h := add_le_add hψQ hφQ
      push_cast
      linarith

/-- Normalization of the separated bump sum. Every positive integer
number of bumps gives a smooth probability test in the prescribed
small annulus with weighted squared norm `O(1/n)`. -/
theorem exists_normalized_annulus_test {U : TopologicalSpace.Opens ℂ} (z : ℂ) {n : ℕ} (hn : 0 < n)
    {r : ℝ} (hr : 0 < r) (hB : closedBall z r ⊆ U) :
    ∃ a : ℝ, 0 < a ∧ a < r ∧ ∃ φ : TestOn U,
      tsupport φ ⊆ {w : ℂ | ‖w-z‖ ∈ Ioo a r} ∧ (∀ w, 0 ≤ φ w) ∧ (∫ w, φ w) = 1 ∧
      (∫ w, (φ w*‖w-z‖)^2) ≤ (64*expNegInvGlue 1/bumpMass)/(n:ℝ) := by
  obtain ⟨a,ha,har,T,hTS,hT0,hTM,hTQ⟩ := exists_annulus_mass_tests z n hr hB
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let φ : TestOn U := (n:ℝ)⁻¹ • T
  refine ⟨a,ha,har,φ,?_,?_,?_,?_⟩
  · exact (tsupport_smul_subset_right (fun _ : ℂ => (n:ℝ)⁻¹) (T : ℂ → ℝ)).trans hTS
  · intro w
    change 0 ≤ (n:ℝ)⁻¹*T w
    exact mul_nonneg (by positivity) (hT0 _)
  · change (∫ w, (n:ℝ)⁻¹*T w) = 1
    rw [integral_const_mul,hTM,inv_mul_cancel₀ hn'.ne']
  · change (∫ w, ((n:ℝ)⁻¹*T w*‖w-z‖)^2) ≤ _
    have he : ∀ w, ((n:ℝ)⁻¹*T w*‖w-z‖)^2 = (n:ℝ)⁻¹^2*(T w*‖w-z‖)^2 := fun w => by ring
    simp_rw [he]
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hTQ (sq_nonneg _)).trans_eq (by field_simp [hn'.ne'])

end IGBlueprint.Lib.N30_2AnnulusTests
