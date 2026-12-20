import IGBlueprint.Lib.N25_5BankResidual

/-! Nonnegative integration through the actual conditional distribution,
for an arbitrary observation sigma algebra (which need not be countably
generated). This transfers moment bounds without an ambient integrability
assumption. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
open IGBlueprint LQGMetric

namespace IGBlueprint.Lib.N25_5BankKernelIntegral

/-- The actual residual conditional measure, indexed by points of the
original experiment carrying the specified observation sigma algebra. -/
def residualMeasure {Ω : Type} (mΩ G : MeasurableSpace Ω) (P : @Measure Ω mΩ)
    [IsProbabilityMeasure P] {U : Window} (Y : Ω → Fld U) : Ω → Measure (Fld U) :=
  @Kernel.toFun Ω (Fld U) G inferInstance (@condDistrib Ω Ω (Fld U) _ _ _ mΩ G Y id P _)

/-- Nonnegative joint integrals are the integrals of the conditional
fiber integrals. The source distribution only needs an a.e. measurable
version. -/
theorem lintegral_residualMeasure {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : MeasurableSpace Ω} (hG : G ≤ mΩ)
    {U : Window} {Y : Ω → Fld U} (hY : AEMeasurable Y P)
    {F : Ω × Fld U → ℝ≥0∞} (hF : Measurable[(G.prod inferInstance)] F) :
    (∫⁻ ω, F (ω,Y ω) ∂P) = ∫⁻ ω, ∫⁻ T, F (ω,T) ∂residualMeasure mΩ G P Y ω ∂P := by
  letI := mΩ
  have hid : Measurable[mΩ,G] (id : Ω → Ω) := measurable_id.mono hG le_rfl
  let k : Kernel[G] Ω (Fld U) := @condDistrib Ω Ω (Fld U) _ _ _ mΩ G Y id P _
  let ν : @Measure Ω G := @Measure.map Ω Ω mΩ G id P
  let J : @Measure (Ω × Fld U) (G.prod inferInstance) := @Measure.map Ω (Ω × Fld U) mΩ (G.prod inferInstance) (fun ω => (ω,Y ω)) P
  have hidAE : @AEMeasurable Ω Ω G mΩ id P := ⟨id,hid,ae_eq_refl _⟩
  have hpair : @AEMeasurable Ω (Ω × Fld U) (G.prod inferInstance) mΩ (fun ω => (ω,Y ω)) P :=
    @AEMeasurable.prodMk Ω Ω (Fld U) mΩ G inferInstance P id Y hidAE hY
  have hFAE : @AEMeasurable (Ω × Fld U) ℝ≥0∞ inferInstance (G.prod inferInstance) F J :=
    ⟨F,hF,ae_eq_refl _⟩
  have hmap : (∫⁻ ω, F (ω,Y ω) ∂P) = @lintegral (Ω × Fld U) (G.prod inferInstance) J F := by
    exact (@lintegral_map' Ω (Ω × Fld U) mΩ (G.prod inferInstance) P F (fun ω => (ω,Y ω)) hFAE hpair).symm
  haveI hν : @IsProbabilityMeasure Ω G ν := (@Measure.isProbabilityMeasure_map_iff Ω Ω mΩ G P id hidAE).2 inferInstance
  have hJ : @lintegral (Ω × Fld U) (G.prod inferInstance) J F =
      @lintegral Ω G ν (fun ω => ∫⁻ T, F (ω,T) ∂residualMeasure mΩ G P Y ω) := by
    have hprod := compProd_map_condDistrib (mβ := G) (X := id) hidAE hY
    letI := G
    letI : IsMarkovKernel k := by dsimp [k]; infer_instance
    change (∫⁻ p, F p ∂J) = ∫⁻ ω, ∫⁻ T, F (ω,T) ∂k ω ∂ν
    change ν ⊗ₘ k = J at hprod
    rw [← hprod,Measure.lintegral_compProd hF]
  have hm : Measurable[G] (fun ω => ∫⁻ T, F (ω,T) ∂residualMeasure mΩ G P Y ω) := by
    letI := G
    letI : IsMarkovKernel k := by dsimp [k]; infer_instance
    change Measurable fun ω => ∫⁻ T, F (ω,T) ∂k ω
    exact hF.lintegral_kernel_prod_right'
  exact hmap.trans (hJ.trans (@lintegral_map Ω Ω mΩ G P _ id hm hid))

end IGBlueprint.Lib.N25_5BankKernelIntegral
