import IGBlueprint.Lib.N24_3Field
import IGBlueprint.Lib.N9_5PullMeas
import IGBlueprint.Lib.N4_1NoiseTransport
import SupercriticalConformalCovariance.ZBConformal.GFFLaw

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
namespace IGBlueprint.Lib.N24_3
open IGBlueprint SupercriticalConformalCovariance ZBConformal

/-- In the actual coordinate transformation of a whole ambient field,
the pushed test is the standard conformal push on the target window. -/
theorem chart_write_apply {c : InteriorChart} (hc : c.good) (k : ℝ) (h : Fld c.U)
    (φ : Test c.V) :
    c.write k h φ=h (confPushTest (chart_bijections hc).2 φ)+∫ z,(-chi k*c.a z)*φ z := by
  have hg := (chart_bijections hc).2
  let b := fun z : ℂ=> -chi k*c.a z
  have hb : ContinuousOn b (points c.V) := continuousOn_const.mul hc.2.2.2.2.2.2.1
  obtain ⟨Q,hQs,hQe,hQi,hQj⟩ := N4_6FieldCompose.pullAdd_rule hg.1 hg.2.injOn hg.2.mapsTo hb
  have hi (z : ℂ) (hz : z∈points c.V) : deriv c.g z≠0 :=
    QuantumZipper.CA.deriv_ne_zero_of_injOn c.V.isOpen hg.1 hg.2.injOn hz
  have hj (z : ℂ) (hz : z∈points c.V) :
      confPushTest hg φ (c.g z)*‖deriv c.g z‖^2=φ z := by
    let inv := Function.invFunOn c.g (points c.V)
    have hI : ∀ w∈points c.V,inv (c.g w)=w := fun w hw=>hg.2.injOn.leftInvOn_invFunOn hw
    have hderiv : deriv inv (c.g z)=(deriv c.g z)⁻¹ := by
      have hh := SmallGammaGeodesics.CC.hasDerivAt_leftInv c.V.isOpen hg.1 hg.2.injOn hI ⟨z,hz,rfl⟩
      rw [hI z hz] at hh
      exact hh.deriv
    change (points c.U).indicator (fun w=>‖deriv inv w‖^2*φ (inv w)) (c.g z)*‖deriv c.g z‖^2=φ z
    rw [indicator_of_mem (hg.2.mapsTo hz),hderiv,hI z hz,norm_inv]
    field_simp [norm_ne_zero_iff.2 (hi z hz)]
  have hs : tsupport (confPushTest hg φ)⊆c.g '' points c.V := by
    rw [hg.2.image_eq]
    exact (confPushTest hg φ).tsupport_subset
  have he := N9_5.push_unique hi φ (hQs φ) hs (hQj φ) hj
  change pullAdd c.V c.g b h φ=_
  rw [hQe,he]

/-- The actual regular Gaussian field law is transported with the
prescribed harmonic mean and exact conformal covariance. -/
theorem chart_write_GFF {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {c : InteriorChart} (hc : c.good) (k : ℝ) {m : ℂ → ℝ}
    (hm : Harmonic (points c.U) m) {h : Ω→Fld c.U} (hG : GFF P h m) :
    GFF P (fun ω=>c.write k (h ω)) (c.imageMean k m) := by
  have hg := (chart_bijections hc).2
  have hb : ContinuousOn (fun z=> -chi k*c.a z) (points c.V) :=
    continuousOn_const.mul hc.2.2.2.2.2.2.1
  have hm' : ContinuousOn (fun z=>m (c.g z)) (points c.V) :=
    hm.continuousOn.comp hg.1.continuousOn hg.2.mapsTo
  refine ⟨hG.1,(measurable_chart_write hc k).comp hG.2.1,?_⟩
  have hproc := isZBGFFProcess_pullProcess hg hG.2.2
  convert hproc using 2 with φ
  funext ω
  change _=h ω (confPushTest hg φ)-∫ z,m z*confPushTest hg φ z
  rw [chart_write_apply hc k,integral_mul_confPushTest hg φ m]
  have h1 := N4_6FieldCompose.integrable_mul_test hm' φ
  have h2 := N4_6FieldCompose.integrable_mul_test hb φ
  have he : (fun z=>c.imageMean k m z*φ z)=
      fun z=>m (c.g z)*φ z+(-chi k*c.a z)*φ z := by funext z; unfold InteriorChart.imageMean; ring
  rw [he,integral_add h1 h2]
  ring

end IGBlueprint.Lib.N24_3
