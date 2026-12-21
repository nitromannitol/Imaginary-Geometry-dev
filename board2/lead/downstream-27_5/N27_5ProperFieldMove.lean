import IGBlueprint.Lib.N4_1Pull
import IGBlueprint.Lib.N22_1ProperFieldMarginal
import IGBlueprint.Lib.N25_2TestIntegrable
import SupercriticalConformalCovariance.Reversal.Inverse
import IGBlueprint.RayFamilies

/-! The full regular field at a translated proper seed has the actual
centered GFF law, and its absolute field can be moved back by the
inverse map. This identifies the common physical field in the helper
family without requiring a path-field uniqueness theorem. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Function
open LQGMetric InteractingSLE.GFF SupercriticalConformalCovariance
open SupercriticalConformalCovariance.ZBConformal
open scoped ENNReal Real

namespace IGBlueprint.Lib.N27_5ProperFieldMove
open N25_2

/-- The literal frozen pull-add on a bijective chart equals conformal
distribution pullback plus its regular insertion. -/
theorem pullAdd_eq_bij {U V : Window} {f : ℂ→ℂ}
    (hf : IsConformalBijection f (points V) (points U))
    (hd0 : ∀ z∈points V,deriv f z≠0) {g : ℂ→ℝ}
    (hg : LocallyIntegrableOn g (points V)) (H : Fld U) :
    pullAdd V f g H=distPullback hf H+regular V g := by
  have hLeft : ∀ z∈points V,invFunOn f (points V) (f z)=z :=
    fun z hz=>hf.2.injOn.leftInvOn_invFunOn hz
  have hD (z : ℂ) (hz : z∈points V) :
      deriv (invFunOn f (points V)) (f z)=(deriv f z)⁻¹ := by
    have h := SmallGammaGeodesics.CC.hasDerivAt_leftInv V.isOpen hf.1 hf.2.injOn hLeft ⟨z,hz,rfl⟩
    rw [hLeft z hz] at h
    exact h.deriv
  have hs : PullAdd f g H (distPullback hf H+regular V g) := by
    intro φ
    refine ⟨confPushTest hf φ,?_,?_,?_⟩
    · rw [hf.2.image_eq]
      exact (confPushTest hf φ).tsupport_subset
    · intro z hz
      change (points U).indicator (fun y=>‖deriv (invFunOn f (points V)) y‖^2*φ (invFunOn f (points V) y)) (f z)*
        ‖deriv f z‖^2=φ z
      rw [indicator_of_mem (hf.2.mapsTo hz),hD z hz,hLeft z hz,norm_inv]
      field_simp [norm_ne_zero_iff.2 (hd0 z hz)]
    · change distPullback hf H φ+regular V g φ=_
      rw [distPullback_apply,regular_apply hg]
  have hspec : PullAdd f g H (pullAdd V f g H) := by
    unfold pullAdd
    exact Classical.epsilon_spec (p:=PullAdd f g H) ⟨_,hs⟩
  exact N4_1.pullAdd_unique hd0 hspec hs

/-- The pulled full field has its true transported mean and Green
covariance on the entire image domain. -/
theorem gff_pullAdd_bij {U V : Window} {f : ℂ→ℂ}
    (hf : IsConformalBijection f (points V) (points U))
    (hd0 : ∀ z∈points V,deriv f z≠0) {m g : ℂ→ℝ}
    (hm : ContinuousOn m (points U)) (hg : ContinuousOn g (points V))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {H : Ω→Fld U} (hG : GFF P H m) :
    GFF P (fun ω=>pullAdd V f g (H ω)) (fun z=>m (f z)+g z) := by
  have hmc := hm.comp hf.1.continuousOn hf.2.mapsTo
  have hmg := hmc.add hg
  have hml := hm.locallyIntegrableOn U.isOpen.measurableSet
  have hgl := hg.locallyIntegrableOn V.isOpen.measurableSet
  have hmgl := hmg.locallyIntegrableOn V.isOpen.measurableSet
  have hZ := ((gff_iff hml).1 hG).2.2
  have hPull := isZeroBoundaryGFF_distPullback hf hZ
  have hEq : (fun ω=>pullAdd V f g (H ω)-regular V (fun z=>m (f z)+g z))=
      fun ω=>distPullback hf (H ω-regular U m) := by
    funext ω
    apply fld_ext
    intro φ
    rw [pullAdd_eq_bij hf hd0 hgl]
    change H ω (confPushTest hf φ)+regular V g φ-regular V (fun z=>m (f z)+g z) φ =
      H ω (confPushTest hf φ)-regular U m (confPushTest hf φ)
    rw [regular_apply hgl,regular_apply hmgl,regular_apply hml,integral_mul_confPushTest]
    simp_rw [add_mul]
    rw [integral_add (integrable_mul_test hmc φ) (integrable_mul_test hg φ)]
    ring
  apply (gff_iff hmgl).2
  refine ⟨hG.1,?_,hEq.symm ▸ hPull⟩
  simp_rw [pullAdd_eq_bij hf hd0 hgl]
  exact (measurable_add_fld _).comp ((measurable_distPullback hf).comp hG.2.1)

/-- The two conformal push operations cancel, including the added
constant. The inverse reads the original full distribution. -/
theorem pullAdd_constant_inverse {U V : Window} {f : ℂ→ℂ}
    (hf : IsConformalBijection f (points V) (points U))
    (hd0 : ∀ z∈points V,deriv f z≠0)
    (hd1 : ∀ z∈points U,deriv (invFunOn f (points V)) z≠0)
    (c : ℝ) (H : Fld U) :
    pullAdd U (invFunOn f (points V)) (fun _=>-c) (pullAdd V f (fun _=>c) H)=H := by
  have hi := SupercriticalConformalCovariance.Reversal.inverse_conformal hf
  rw [pullAdd_eq_bij hi hd1 locallyIntegrableOn_const,pullAdd_eq_bij hf hd0 locallyIntegrableOn_const]
  apply fld_ext
  intro φ
  change H (confPushTest hf (confPushTest hi φ))+
    regular V (fun _=>c) (confPushTest hi φ)+regular U (fun _=>-c) φ=H φ
  rw [SupercriticalConformalCovariance.Reversal.confPushTest_inverse_right,
    regular_apply locallyIntegrableOn_const,regular_apply locallyIntegrableOn_const,
    integral_mul_confPushTest]
  simp_rw [neg_mul]
  rw [integral_neg]
  ring

/-- The other composition restores the centered distribution, with
the exact same positive constant insertion. -/
theorem pullAdd_constant_inverse_right {U V : Window} {f : ℂ→ℂ}
    (hf : IsConformalBijection f (points V) (points U))
    (hd0 : ∀ z∈points V,deriv f z≠0)
    (hd1 : ∀ z∈points U,deriv (invFunOn f (points V)) z≠0)
    (c : ℝ) (H : Fld V) :
    pullAdd V f (fun _=>c) (pullAdd U (invFunOn f (points V)) (fun _=>-c) H)=H := by
  have hi := SupercriticalConformalCovariance.Reversal.inverse_conformal hf
  rw [pullAdd_eq_bij hf hd0 locallyIntegrableOn_const,pullAdd_eq_bij hi hd1 locallyIntegrableOn_const]
  apply fld_ext
  intro φ
  change H (confPushTest hi (confPushTest hf φ))+
    regular U (fun _=>-c) (confPushTest hf φ)+regular V (fun _=>c) φ=H φ
  rw [SupercriticalConformalCovariance.Reversal.confPushTest_inverse_left,
    regular_apply locallyIntegrableOn_const,regular_apply locallyIntegrableOn_const,
    integral_mul_confPushTest]
  simp_rw [neg_mul]
  rw [integral_neg]
  ring

/-- The exact proper window obtained by moving its center to a seed. -/
theorem points_around_eq {U : Window} (hU : U≠⊤) (z : ℂ) :
    points (around U z)=(fun w=>w+z) ⁻¹' points U := by
  have hOpen : IsOpen ((fun w : ℂ=>w+z) ⁻¹' points U) := U.isOpen.preimage (continuous_id.add continuous_const)
  simp only [around,hU,if_false,points,win]
  exact hOpen.interior_eq

theorem around_translate_bij {U : Window} (hU : U≠⊤) (z : ℂ) :
    IsConformalBijection (fun w=>w+z) (points (around U z)) (points U) := by
  refine ⟨(differentiable_id.add_const z).differentiableOn,?_,?_,?_⟩
  · rw [points_around_eq hU z]
    exact fun w hw=>hw
  · exact fun a ha b hb he=>add_right_cancel he
  · intro w hw
    refine ⟨w-z,?_,by ring⟩
    rw [points_around_eq hU z]
    simpa using hw

/-- Moving the regular field to one fixed proper seed has the
specified centered GFF law with the actual angle insertion. -/
theorem map_moveField_law {U : Window} (hU : U≠⊤)
    (hZU : ZBAdmissible U) (z : ℂ) (hZV : ZBAdmissible (around U z))
    {m : ℂ→ℝ} (hm : ContinuousOn m (points U)) (c : ℝ) :
    (gffLaw U m).map (moveField (around U z) z c)=gffLaw (around U z) (fun w=>m (w+z)+c) := by
  have hf := around_translate_bij hU z
  have hd0 : ∀ w∈points (around U z),deriv (fun w : ℂ=>w+z) w≠0 := by
    intro w hw
    simp [deriv_add_const,deriv_id'']
  have hG := gff_gffLaw hZU (hm.locallyIntegrableOn U.isOpen.measurableSet)
  have hPull := gff_pullAdd_bij hf hd0 hm continuousOn_const hG
  have hm' := (hm.comp hf.1.continuousOn hf.2.mapsTo).add continuousOn_const
  exact N22_1.proper_field_marginal (hm'.locallyIntegrableOn (around U z).isOpen.measurableSet) hZV hPull

end IGBlueprint.Lib.N27_5ProperFieldMove

#print axioms IGBlueprint.Lib.N27_5ProperFieldMove.pullAdd_eq_bij
#print axioms IGBlueprint.Lib.N27_5ProperFieldMove.gff_pullAdd_bij
#print axioms IGBlueprint.Lib.N27_5ProperFieldMove.pullAdd_constant_inverse
#print axioms IGBlueprint.Lib.N27_5ProperFieldMove.around_translate_bij
#print axioms IGBlueprint.Lib.N27_5ProperFieldMove.map_moveField_law

#print axioms IGBlueprint.Lib.N27_5ProperFieldMove.pullAdd_constant_inverse_right
