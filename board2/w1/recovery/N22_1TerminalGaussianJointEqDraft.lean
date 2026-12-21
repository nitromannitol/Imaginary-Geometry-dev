import IGBlueprint.Lib.N22_1GivenIntensity
import IGBlueprint.Lib.N22_1PlaneAmbientLawCountable

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N25_2 N21_2 LQGMetric

/-- Equal scalar conditional Gaussian laws on the countable determining
family identify the entire terminal joint law when the terminal
observation reads the stopped ray. -/
theorem terminal_gaussian_joint_eq {H : Type} [MeasurableSpace H]
    {J J' : Measure (PlaneRay×PlaneField)}
    {R R' : PlaneRay×PlaneField→H} (hR : Measurable R) (hR' : Measurable R')
    [SigmaFinite (J.map R)] (hLaw : J.map R=J'.map R')
    {K L : Kernel H PlaneField} [IsMarkovKernel K] [IsMarkovKernel L]
    (hK : Given J R Prod.snd K) (hL : Given J' R' Prod.snd L)
    (hScalar : ∀ c : CoordJ,∀ᵐ x∂J,(K (R x)).map (fun g=>g (comb ⊤ c))=
      (L (R x)).map (fun g=>g (comb ⊤ c)))
    {g : H→PlaneRay} (hg : Measurable g)
    (hRead : ∀ᵐ x∂J,g (R x)=x.1) (hRead' : ∀ᵐ x∂J',g (R' x)=x.1) :
    J=J' := by
  haveI : SigmaFinite (J'.map R') := hLaw ▸ inferInstance
  have hKae : ∀ᵐ x∂J,K (R x)=L (R x) := by
    filter_upwards [ae_all_iff.2 hScalar] with x hx
    apply fld_measure_eq_of_comb_char
    intro c
    have hm : Measurable (fun g : PlaneField=>g (comb ⊤ c)) := measurable_distOn_apply _
    rw [←integral_map hm.aemeasurable continuous_cis.aestronglyMeasurable,
      ←integral_map hm.aemeasurable continuous_cis.aestronglyMeasurable,hx c]
  have hP := given_sigmaFinite_pair hR measurable_snd hK
  have hQ := given_sigmaFinite_pair hR' measurable_snd hL
  have hEq : J.map (fun x=>(R x,x.2))=J'.map (fun x=>(R' x,x.2)) := by
    rw [hP,hQ,←hLaw]
    apply Measure.ext_prod
    intro A B hA hB
    rw [Measure.compProd_apply_prod hA hB,Measure.compProd_apply_prod hA hB,
      setLIntegral_map hA (K.measurable_coe hB) hR,setLIntegral_map hA (L.measurable_coe hB) hR]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae hKae] with x hx
    rw [hx]
  let f (z : H×PlaneField) := (g z.1,z.2)
  have hf : Measurable f := (hg.comp measurable_fst).prodMk measurable_snd
  have h₁ : (J.map (fun x=>(R x,x.2))).map f=J := by
    rw [Measure.map_map hf (hR.prodMk measurable_snd),←Measure.map_id]
    exact Measure.map_congr (hRead.mono fun z hz=>Prod.ext hz rfl)
  have h₂ : (J'.map (fun x=>(R' x,x.2))).map f=J' := by
    rw [Measure.map_map hf (hR'.prodMk measurable_snd),←Measure.map_id]
    exact Measure.map_congr (hRead'.mono fun z hz=>Prod.ext hz rfl)
  exact h₁.symm.trans ((congrArg (fun μ : Measure (H×PlaneField)=>μ.map f) hEq).trans h₂)

end IGBlueprint.Lib.N22_1
