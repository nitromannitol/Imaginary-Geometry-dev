import IGBlueprint.Lib.N22_1PlaneTwistReaders
import IGBlueprint.Lib.N22_1TransferRayAE
import IGBlueprint.Lib.N22_1TwistedDifference
import IGBlueprint.Lib.N22_1MarkedRecord

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped NNReal ENNReal Real
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 LQGMetric

/-- Common ray marginals identify the mixed covariance and the center
characteristic factor in both conditional field laws. -/
theorem common_plane_twist_read {P Q : Measure (PlaneRay×PlaneField)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hCont : ∀ᵐ x∂P,x.1∈planeCont)
    (hLaw : P.map Prod.fst=Q.map Prod.fst)
    {A : PlaneRay→MarkedHistory} (hA : Measurable A)
    (V : PlaneRay→Window)
    (hVP : ∀ᵐ x∂P,ZBAdmissible (V x.1) ∧ (points (V x.1)).Nonempty)
    (hVQ : ∀ᵐ x∂Q,ZBAdmissible (V x.1) ∧ (points (V x.1)).Nonempty)
    (K L : Kernel MarkedHistory PlaneField) [IsMarkovKernel K] [IsMarkovKernel L]
    (hK : Given P (A∘Prod.fst) Prod.snd K) (hL : Given Q (A∘Prod.fst) Prod.snd L)
    {M N : MarkedHistory→PlaneField} (hM : Measurable M) (hN : Measurable N)
    (hP : ∀ ζ : PlaneTest,∀ᵐ x∂P,(K (A x.1)).map (fun g=>g ζ)=
      gaussianReal (M (A x.1) ζ) (greenCov (points (V x.1)) ζ ζ).toNNReal)
    (hQ : ∀ ζ : PlaneTest,∀ᵐ x∂Q,(L (A x.1)).map (fun g=>g ζ)=
      gaussianReal (N (A x.1) ζ) (greenCov (points (V x.1)) ζ ζ).toNNReal)
    (φ α : PlaneTest) (hiP : Integrable (fun x=>x.2 φ) P) (hiQ : Integrable (fun x=>x.2 φ) Q)
    (C v : PlaneRay→ℝ)
    (hMP : ∀ᵐ x∂P,M (A x.1) α=C x.1)
    (hMQ : ∀ᵐ x∂Q,N (A x.1) α=C x.1)
    (hvar : ∀ᵐ x∂P,greenCov (points (V x.1)) α α=v x.1)
    (a : ℝ) :
    ∃ (z : MarkedHistory→ℂ) (c : MarkedHistory→ℝ),Measurable z ∧ Measurable c ∧
      (∀ᵐ x∂P,z (A x.1)=cis (a*C x.1)*(Real.exp (-(a^2*v x.1)/2):ℂ)) ∧
      P[fun x=>cis (a*x.2 α)*(I*(x.2 φ:ℂ))|readSigma P (A∘Prod.fst)]=ᵐ[P]
        (fun x=>z (A x.1)*(I*(M (A x.1) φ:ℂ)-(c (A x.1):ℂ))) ∧
      Q[fun x=>cis (a*x.2 α)*(I*(x.2 φ:ℂ))|readSigma Q (A∘Prod.fst)]=ᵐ[Q]
        fun x=>z (A x.1)*(I*(N (A x.1) φ:ℂ)-(c (A x.1):ℂ)) := by
  let z (h : MarkedHistory) := charGaussian (a*M h α) (a^2*kernelEvalCov K M α α h)
  let c (h : MarkedHistory) := a*kernelEvalCov K M φ α h
  let z' (h : MarkedHistory) := charGaussian (a*N h α) (a^2*kernelEvalCov L N α α h)
  let c' (h : MarkedHistory) := a*kernelEvalCov L N φ α h
  obtain ⟨hz,hc,hzP,hcP,hTwP⟩ := plane_twist_readers (hA.comp measurable_fst) measurable_snd K hK hM
    (V∘Prod.fst) hVP hP φ α hiP a
  obtain ⟨hz',hc',hzQ,hcQ,hTwQ⟩ := plane_twist_readers (hA.comp measurable_fst) measurable_snd L hL hN
    (V∘Prod.fst) hVQ hQ φ α hiQ a
  have hEqualP : ∀ᵐ x∂P,z (A x.1)=charGaussian (a*C x.1) (a^2*greenCov (points (V x.1)) α α) := by
    filter_upwards [hzP,hMP] with x hx hm
    change z (A x.1)=_ at hx
    refine hx.trans ?_
    change charGaussian (a*M (A x.1) α) (a^2*greenCov (points (V x.1)) α α)=_
    rw [hm]
  have hEqualQ := ae_transfer_ray_predicate hCont hLaw
    (A:=fun e=>z (A e)=charGaussian (a*C e) (a^2*greenCov (points (V e)) α α)) hEqualP
  have hcP' : ∀ᵐ x∂P,c (A x.1)=a*greenCov (points (V x.1)) φ α := hcP
  have hcQ' := ae_transfer_ray_predicate hCont hLaw (A:=fun e=>c (A e)=a*greenCov (points (V e)) φ α) hcP'
  refine ⟨z,c,hz,hc,?_,hTwP,?_⟩
  · filter_upwards [hEqualP,hvar] with x hx hv
    rw [hx,hv]
    unfold charGaussian cis
    rw [Complex.ofReal_exp,←Complex.exp_add]
    congr 1
    push_cast
    ring
  · filter_upwards [hTwQ,hEqualQ,hcQ',hzQ,hcQ,hMQ] with x ht hz₁ hc₁ hz₂ hc₂ hm
    rw [ht]
    change z' (A x.1)*(I*(N (A x.1) φ:ℂ)-(c' (A x.1):ℂ))=_
    rw [show z' (A x.1)=z (A x.1) from by
      change z' (A x.1)=charGaussian (a*N (A x.1) α) (a^2*greenCov (points (V x.1)) α α) at hz₂
      rw [hz₂,hm,hz₁],
      show c' (A x.1)=c (A x.1) from hc₂.trans hc₁.symm]

end IGBlueprint.Lib.N22_1
