import IGBlueprint.Lib.N21_3SlopeExhaust

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex
open scoped Real
open LQGMetric
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N21_3 QuantumZipper.CA.Koebe

/-- Three radial modes in the reciprocal chart are supported outside
every trace contained in a fixed disk. The first-mode scale is strictly
positive. -/
theorem exists_exterior_mode_tests {R : ℝ} (hR : 0<R) :
    ∃ (a f g : TestOn puncPlane) (δ : ℝ),
      0<δ ∧ δ<R⁻¹ ∧ (∀ z,0≤a z) ∧ (∫ z,a z)=1 ∧
      (∀ z,δ<‖z‖→a z=0) ∧ (∀ (c : Circle) z,a (c*z)=a z) ∧
      (∀ z,f z=a z*z.re) ∧ (∀ z,g z=a z*z.im) ∧ 0<∫ z,a z*‖z‖^2 := by
  obtain ⟨ψ,δ,hψ0,hψ1,hδ0,hδ,hsupp,hrad⟩ :=
    exists_annulus_test (Real.log (R*koebeCovConst))
  have hδ' : δ<R⁻¹ := by
    rw [Real.exp_neg,Real.exp_log (mul_pos hR koebeCovConst_pos)] at hδ
    have he : koebeCovConst*(R*koebeCovConst)⁻¹=R⁻¹ := by field_simp [hR.ne',koebeCovConst_pos.ne']
    rwa [he] at hδ
  let C : ℝ := ∫ z,ψ z*‖z‖^2
  have hC : 0<C := by
    obtain ⟨z0,hz0⟩ : ∃ z0,ψ z0≠0 := by
      by_contra h
      push_neg at h
      simp [h] at hψ1
    have hz0' : z0≠0 := ψ.tsupport_subset (subset_tsupport _ hz0)
    exact (ψ.contDiff.continuous.mul (continuous_norm.pow 2)).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (ψ.hasCompactSupport.mul_right) (fun z=>mul_nonneg (hψ0 z) (by positivity)) (x:=z0)
      (mul_ne_zero hz0 (pow_ne_zero 2 (norm_ne_zero_iff.2 hz0')))
  let bR : TestOn puncPlane := ⟨fun z=>ψ z*z.re,ψ.contDiff.mul Complex.reCLM.contDiff,
    ψ.hasCompactSupport.mul_right,tsupport_mul_subset_left.trans ψ.tsupport_subset⟩
  let bI : TestOn puncPlane := ⟨fun z=>ψ z*z.im,ψ.contDiff.mul Complex.imCLM.contDiff,
    ψ.hasCompactSupport.mul_right,tsupport_mul_subset_left.trans ψ.tsupport_subset⟩
  have hδpos : 0 < δ := by
    obtain ⟨z,hz⟩ : ∃ z,ψ z≠0 := by
      by_contra hn
      push_neg at hn
      simp [hn] at hψ1
    have hz0 : z≠0 := ψ.tsupport_subset (subset_tsupport _ hz)
    exact (norm_pos_iff.mpr hz0).trans_le (le_of_not_gt (fun hh=>hz (hsupp z hh)))
  exact ⟨ψ,bR,bI,δ,hδpos,hδ',hψ0,hψ1,hsupp,hrad,fun _=>rfl,fun _=>rfl,hC⟩

end IGBlueprint.Lib.N22_1
