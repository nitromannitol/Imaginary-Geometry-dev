import IGBlueprint.Lib.N4_1Meas
import QuantumZipper.Proofs.Analysis.Pushforward

/-! The exact conformal test pairing also transfers integrability of
the tested physical function, including noncontinuous active reads. -/
set_option autoImplicit false
noncomputable section
open Set Topology MeasureTheory
namespace IGBlueprint.Lib.N4_1

theorem ambient_test_pairing_integrable {U : Window} {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (points U)) (hi : InjOn f (points U))
    (hH : MapsTo f (points U) H) (φ : Test U) (ξ : HTest)
    (hpair : ∀ u, against u ξ=against (u ∘ f) φ)
    {u : ℂ → ℝ} (hu : Integrable (fun z => u z*ξ z)) :
    Integrable (fun z => u (f z)*φ z) := by
  obtain ⟨P,hP,_,hp,hjac⟩ := N4_6FieldCompose.pullAdd_rule (U:=hWin) hd hi hH
    (continuousOn_const (c:=(0:ℝ)))
  let g (z : ℂ) := ξ z-P φ z
  have hgc : Continuous g := ξ.continuous.sub (P φ).continuous
  have hgK : HasCompactSupport g := ξ.hasCompactSupport.sub (P φ).hasCompactSupport
  have h1 : Integrable (fun z => g z*ξ z) :=
    (hgc.mul ξ.continuous).integrable_of_hasCompactSupport hgK.mul_right
  have h2 : Integrable (fun z => g z*P φ z) :=
    (hgc.mul (P φ).continuous).integrable_of_hasCompactSupport hgK.mul_right
  have hzero : ∫ z,g z^2=0 := by
    have he : (fun z => g z^2)=fun z => g z*ξ z-g z*P φ z := funext fun z => by
      unfold g
      ring
    rw [he,integral_sub h1 h2]
    exact sub_eq_zero.2 ((hpair g).trans (hp g φ).symm)
  have hi₂ : Integrable (fun z => g z^2) := by
    have hh : Integrable (g*g) := (hgc.mul hgc).integrable_of_hasCompactSupport hgK.mul_right
    convert hh using 1
    funext z
    simp [pow_two]
  have hae := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg (g z)) hi₂).1 hzero
  have hξ : (ξ:ℂ → ℝ)=(P φ:ℂ → ℝ) :=
    (ξ.continuous.ae_eq_iff_eq volume (P φ).continuous).1 (hae.mono fun z hz => sub_eq_zero.1 (sq_eq_zero_iff.1 hz))
  have hJ (z : ℂ) (hz : z∈points U) : ξ (f z)*‖deriv f z‖^2=φ z := by
    rw [hξ]
    exact hjac φ z hz
  have hU := U.isOpen
  have hf (z : ℂ) (hz : z∈points U) : HasFDerivWithinAt f (fderiv ℝ f z) (points U) z :=
    ((hd.differentiableAt (hU.mem_nhds hz)).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have hI := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hU.measurableSet hf hi
    (fun z => u z*ξ z)).1 hu.integrableOn
  have hI' : IntegrableOn (fun z => u (f z)*φ z) (points U) := by
    refine hI.congr_fun (fun z hz => ?_) hU.measurableSet
    change |(fderiv ℝ f z).det| • (u (f z)*ξ (f z))=u (f z)*φ z
    rw [QuantumZipper.abs_det_fderiv_eq_normSq (hd.differentiableAt (hU.mem_nhds hz)),smul_eq_mul,←hJ z hz]
    ring
  exact hI'.integrable_of_forall_notMem_eq_zero fun z hz => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hz (φ.tsupport_subset h)),mul_zero]

end IGBlueprint.Lib.N4_1
