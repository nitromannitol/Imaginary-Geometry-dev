import IGBlueprint.Lib.N22_1GivenIntensity
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- A sigma-finite observation marginal admits an actual Markov
disintegration into any nonempty standard Borel field space. Weighting
the observation to finite mass leaves the kernel itself unchanged. -/
theorem exists_given_sigmaFinite {Ω H Y : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {P : Measure Ω} {A : Ω→H} {F : Ω→Y} (hA : Measurable A) (hF : Measurable F)
    [SigmaFinite (P.map A)] :
    ∃ K : Kernel H Y,∃ _ : IsMarkovKernel K,Given P A F K := by
  let J := P.map (fun x=>(A x,F x))
  let μ := P.map A
  have hJ : J.fst=μ := Measure.map_map measurable_fst (hA.prodMk hF)
  let d := μ.toFinite.rnDeriv μ
  have hd : Measurable d := Measure.measurable_rnDeriv _ _
  have hd0 : ∀ᵐ x∂μ,d x≠0 := (Measure.rnDeriv_pos' (MeasureTheory.absolutelyContinuous_toFinite μ)).mono fun _ h=>h.ne'
  have hdt : ∀ᵐ x∂μ,d x≠∞ := (Measure.rnDeriv_lt_top _ _).mono fun _ h=>h.ne
  have hμ : μ.withDensity d=μ.toFinite := Measure.withDensity_rnDeriv_eq _ _ (MeasureTheory.toFinite_absolutelyContinuous μ)
  let R := J.withDensity (d∘Prod.fst)
  have hR : R.fst=μ.toFinite := by
    rw [←hμ]
    ext S hS
    rw [Measure.fst_apply hS,withDensity_apply _ (measurable_fst hS),withDensity_apply _ hS]
    rw [←hJ,Measure.fst,setLIntegral_map hS hd measurable_fst]
    rfl
  haveI : IsFiniteMeasure R := ⟨by rw [←Measure.fst_univ,hR];exact measure_lt_top _ _⟩
  let K := R.condKernel
  have hK : IsMarkovKernel K := inferInstance
  have hpair : R=μ.toFinite ⊗ₘ K := by rw [←hR,Measure.disintegrate]
  have hdf : Measurable (d ∘ (Prod.fst : H×Y→H)) := hd.comp measurable_fst
  have hd0' : ∀ᵐ z∂J,d z.1≠0 := ae_of_ae_map measurable_fst.aemeasurable (hJ.symm ▸ hd0)
  have hdt' : ∀ᵐ z∂J,d z.1≠∞ := ae_of_ae_map measurable_fst.aemeasurable (hJ.symm ▸ hdt)
  have hrec : R.withDensity (fun z=>(d z.1)⁻¹)=J :=
    withDensity_inv_same₀ hdf.aemeasurable hd0' hdt'
  have hrecμ : μ.toFinite.withDensity (fun x=>(d x)⁻¹)=μ := by
    rw [←hμ]
    exact withDensity_inv_same₀ hd.aemeasurable hd0 hdt
  have hcomp : J=μ ⊗ₘ K := by
    rw [←hrec,hpair]
    change ((μ.toFinite ⊗ₘ K).withDensity (fun z=>d⁻¹ z.1))=μ ⊗ₘ K
    rw [←Measure.withDensity_compProd hd.inv]
    change (μ.toFinite.withDensity (fun x=>(d x)⁻¹)) ⊗ₘ K=μ ⊗ₘ K
    rw [hrecμ]
  refine ⟨K,hK,hA.aemeasurable,hF.aemeasurable,K.measurable.aemeasurable,ae_of_all _ fun _=>inferInstance,?_⟩
  intro S T hS hT
  have he := congrArg (fun L : Measure (H×Y)=>L (S×ˢT)) hcomp
  rw [Measure.map_apply (hA.prodMk hF) (hS.prod hT),Measure.compProd_apply_prod hS hT,setLIntegral_map hS (K.measurable_coe hT) hA] at he
  exact he

end IGBlueprint.Lib.N22_1
