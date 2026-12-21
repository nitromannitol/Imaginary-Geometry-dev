import QuantumZipper.Proofs.LQG.GoodSample
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N76_1CircleRead
import IGBlueprint.Lib.N76_1TargetDensity

/-! Exact support, positivity and density-mass properties of the
conformally pushed source test. These use the original pullAdd witness
and its actual area Jacobian. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Topology QuantumZipper
open scoped ENNReal

namespace IGBlueprint.Lib.N76_1PushedTest

/-- The smooth density push of a source test has support in the actual
compact image of its support, and preserves positivity and mass. -/
theorem push_properties {U V : Window} {F : ℂ→ℂ}
    (hF : DifferentiableOn ℂ F (points V)) (hi : InjOn F (points V))
    (φ : Test V) (ψ : Test U) (hψ : tsupport (ψ:ℂ→ℝ)⊆F '' points V)
    (hJac : ∀ z∈points V,ψ (F z)*‖deriv F z‖^2=φ z)
    (hpush : ∀ b : ℂ→ℝ,(∫ w,b w*ψ w)=∫ z,b (F z)*φ z)
    (hφ0 : ∀ z,0≤φ z) (hφ1 : ∫ z,φ z=1) :
    tsupport (ψ:ℂ→ℝ)⊆F '' tsupport (φ:ℂ→ℝ) ∧ (∀ z,0≤ψ z) ∧ ∫ z,ψ z=1 := by
  have hK : IsCompact (F '' tsupport (φ:ℂ→ℝ)) :=
    ((show IsCompact (tsupport (φ:ℂ→ℝ)) from φ.hasCompactSupport).image_of_continuousOn (hF.continuousOn.mono φ.tsupport_subset))
  have hne (z : ℂ) (hz : z∈points V) : 0<‖deriv F z‖^2 :=
    pow_pos (norm_pos_iff.2 (CA.deriv_ne_zero_of_injOn V.isOpen hF hi hz)) _
  have hs : tsupport (ψ:ℂ→ℝ)⊆F '' tsupport (φ:ℂ→ℝ) := by
    apply closure_minimal _ hK.isClosed
    intro w hw
    obtain ⟨z,hz,rfl⟩ := hψ (subset_closure hw)
    refine ⟨z,?_ ,rfl⟩
    by_contra hz'
    apply hw
    have h0 : φ z=0 := image_eq_zero_of_notMem_tsupport hz'
    exact (mul_eq_zero.1 ((hJac z hz).trans h0)).resolve_right (hne z hz).ne'
  have hp (w : ℂ) : 0≤ψ w := by
    by_cases hw : w∈F '' points V
    · obtain ⟨z,hz,rfl⟩ := hw
      apply nonneg_of_mul_nonneg_right _ (hne z hz)
      rw [mul_comm,hJac z hz]
      exact hφ0 z
    · rw [image_eq_zero_of_notMem_tsupport (fun h=>hw (hψ h))]
  refine ⟨hs,hp,?_⟩
  simpa only [one_mul] using (hpush (fun _=>1)).trans (by simpa using hφ1)

/-- The push-forward identity applies to every bounded measurable test
function without any assumption on chart values off the source support. -/
theorem integral_push_density {U V : Window} {F : ℂ→ℂ} (φ : Test V) (ψ : Test U)
    (hφ0 : ∀ z,0≤φ z) (hψ0 : ∀ z,0≤ψ z)
    (hpush : ∀ b : ℂ→ℝ,(∫ w,b w*ψ w)=∫ z,b (F z)*φ z) (b : ℂ→ℝ) :
    (∫ w,b w∂weight volume ψ)=∫ z,b (F z)∂weight volume φ := by
  unfold weight
  rw [GoodSample.integral_withDensity_ofReal ψ.continuous.measurable hψ0,
    GoodSample.integral_withDensity_ofReal φ.continuous.measurable hφ0]
  simpa only [mul_comm] using hpush b

end IGBlueprint.Lib.N76_1PushedTest

#print axioms IGBlueprint.Lib.N76_1PushedTest.push_properties
#print axioms IGBlueprint.Lib.N76_1PushedTest.integral_push_density
