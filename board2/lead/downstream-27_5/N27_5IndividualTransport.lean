import IGBlueprint.Lib.N27_5ProperFieldMove
import IGBlueprint.Lib.N4_1NoiseTransport
import IGBlueprint.Lib.N25_5BankKernelBound
import IGBlueprint.Lib.N21_2Anchor
import LQGMetric.Complex.HarmonicComp

/-! Bring an individual centered absolute conditional field back to
the single physical field of a proper ordinary reference experiment.
The transported covariance holds for all ambient tests, even tests
meeting the deleted trace. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical Real
open LQGMetric SupercriticalConformalCovariance
open SupercriticalConformalCovariance.ZBConformal

namespace IGBlueprint.Lib.N27_5IndividualTransport
open N27_5ProperFieldMove N25_2

/-- The exact affine shift and conformal push of every conditional
character preserve GreenGiven on the common observation sigma
algebra. The image condition is required on the actual survivor. -/
theorem greenGiven_pullAdd_const {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {G : MeasurableSpace Ω}
    {U V : Window} {f : ℂ→ℂ} (hf : IsConformalBijection f (points V) (points U))
    (hd : ∀ z∈points V,deriv f z≠0) (c : ℝ)
    {H M : Ω→Fld U} {A B : Ω→Set ℂ}
    (hAB : ∀ᵐ ω∂P,IsOpen (B ω) ∧ B ω⊆points V ∧
      IsOpen (A ω) ∧ f '' B ω=A ω)
    (hLaw : GreenGiven P G H M A) :
    GreenGiven P G (pullAdd V f (fun _=>c)∘H)
      (pullAdd V f (fun _=>c)∘M) B := by
  let F := pullAdd V f (fun _=>c) : Fld U→Fld V
  have hF : Measurable F := by
    unfold F
    simp_rw [pullAdd_eq_bij hf hd locallyIntegrableOn_const]
    exact (measurable_add_fld _).comp (measurable_distPullback hf)
  have heval (T : Fld U) (φ : Test V) :
      F T φ = T (confPushTest hf φ)+regular V (fun _=>c) φ := by
    unfold F
    rw [pullAdd_eq_bij hf hd locallyIntegrableOn_const]
    rfl
  refine ⟨hF.comp_aemeasurable hLaw.1,fun D hD=>hLaw.2.1 _ (hF hD),?_⟩
  intro φ
  let ψ := confPushTest hf φ
  let r := regular V (fun _=>c) φ
  let a := cis r
  let g (x : Ω) := cis (H x ψ)
  have hFun : (fun x=>cis (F (H x) φ))=a • g := by
    funext x
    rw [heval,N21_2.cis_add,mul_comm]
    rfl
  change condExp G P (fun x=>cis (F (H x) φ))=ᵐ[P] _
  rw [hFun]
  refine (condExp_smul a g G).trans ?_
  filter_upwards [hLaw.2.2 ψ,hAB] with x hC hB
  have hCov := N4_1.greenCov_subdomain_transport hf hB.2.1 hB.1 hB.2.2.1 hB.2.2.2 φ φ
  change a*condExp G P g x=charGaussian (F (M x) φ) (greenCov (B x) φ φ)
  change condExp G P g x=charGaussian (M x ψ) (greenCov (A x) ψ ψ) at hC
  rw [hC,heval,←hCov]
  unfold a charGaussian cis
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Harmonicity of the literal transported mean on the common physical
survivor, with its actual constant insertion. -/
theorem harmonicDist_pullAdd_const {U V : Window} {f : ℂ→ℂ}
    (hf : IsConformalBijection f (points V) (points U))
    (hd : ∀ z∈points V,deriv f z≠0) (c : ℝ)
    {A B : Set ℂ} (hA : IsOpen A) (hB : IsOpen B) (hBV : B⊆points V)
    (hAB : f '' B=A) {M : Fld U} (hM : HarmonicDist M A) :
    HarmonicDist (pullAdd V f (fun _=>c) M) B := by
  obtain ⟨g,hg,hRep⟩ := hM
  have hmap : MapsTo f B A := fun z hz=>hAB ▸ ⟨z,hz,rfl⟩
  have hH := harmonicOnNhd_comp_holo hA hB hg (hf.1.mono hBV) hmap
  refine ⟨fun z=>g (f z)+c,fun z hz=>(hH z hz).add (InnerProductSpace.harmonicAt_const c),?_⟩
  intro φ hφ
  have hsup : tsupport (confPushTest hf φ)⊆A := by
    rw [←hAB]
    exact (N25_5BankKernelBound.tsupport_push_subset hf φ).trans (image_mono hφ)
  rw [pullAdd_eq_bij hf hd locallyIntegrableOn_const]
  change M (confPushTest hf φ)+regular V (fun _=>c) φ=_
  rw [hRep _ hsup,integral_mul_confPushTest hf φ g,regular_apply locallyIntegrableOn_const]
  have hgC : ContinuousOn (g∘f) (tsupport φ) :=
    ((N22_1.continuousOn_of_harmonic hg).comp (hf.1.continuousOn.mono hBV) hmap).mono hφ
  have hi : Integrable (fun z=>g (f z)*φ z) :=
    ((hgC.mul φ.continuous.continuousOn).integrableOn_compact φ.hasCompactSupport.isCompact).integrable_of_forall_notMem_eq_zero
      (fun z hz=>by rw [image_eq_zero_of_notMem_tsupport hz,mul_zero])
  have hc : Integrable (fun z=>c*φ z) := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport |>.const_mul c
  simp_rw [add_mul]
  exact (integral_add hi hc).symm

end IGBlueprint.Lib.N27_5IndividualTransport

#print axioms IGBlueprint.Lib.N27_5IndividualTransport.greenGiven_pullAdd_const
#print axioms IGBlueprint.Lib.N27_5IndividualTransport.harmonicDist_pullAdd_const
