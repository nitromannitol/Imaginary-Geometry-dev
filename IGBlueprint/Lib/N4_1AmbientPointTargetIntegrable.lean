import IGBlueprint.Lib.N4_1AmbientTestedDifference

/-! Integrability of the actual terminal point means on almost every
spatial section follows from the bounded stochastic discrepancy
integral and the integrable finite drift. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito
variable {Ω Z : Type} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]
    {P ν : Measure Ω} [IsProbabilityMeasure P] [IsFiniteMeasure ν]
    {Q : Measure Z} [IsProbabilityMeasure Q] {F : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0∞}

theorem ambient_point_target_integrable (hν : ν≤P)
    (hX : IsSqMart F P X (clockA τ)) (hτ : Measurable τ)
    {g : Ω × Z → ℝ → ℝ} {K : ℝ}
    (hg : IsIntegrand (WholeField.prodFiltration F (⊤ : Filtration ℝ≥0 mZ)) g K)
    (hgs : ∀ z, IsIntegrand F (fun ω => g (ω,z)) K)
    {m : Z → ℝ} (hm : Integrable m Q) (hmm : Measurable m)
    {V d : Ω × Z → ℝ} (hVm : Measurable V) (hdm : Measurable d)
    (hVi : ∀ᵐ ω ∂ν, Integrable (fun z => V (ω,z)) Q)
    (hpoint : ∀ᵐ z ∂Q, TendstoInMeasure ν (predSum X (fun ω => g (ω,z))) atTop
      (fun ω => d (ω,z)-m z+V (ω,z))) :
    ∀ᵐ ω ∂ν, Integrable (fun z => d (ω,z)) Q := by
  obtain ⟨R,hRm,hR,hpointR,_⟩ := exists_ambient_block_integral hX hτ
    (ambient_sqMart_prod_fst (Q:=Q) hX) hg hgs
  have hRpoint : ∀ᵐ z ∂Q, ∀ᵐ ω ∂ν, R (ω,z)=d (ω,z)-m z+V (ω,z) := by
    filter_upwards [hpoint,hpointR] with z h1 h2
    exact tendstoInMeasure_ae_unique (ambient_tendstoInMeasure_of_le hν h2) h1
  have hmeas : Measurable (fun p : Ω × Z => d p-m p.2+V p) :=
    (hdm.sub (hmm.comp measurable_snd)).add hVm
  have hprod : ∀ᵐ p ∂(ν.prod Q), R p=d p-m p.2+V p := by
    have hs : MeasurableSet {p : Z × Ω | R (p.2,p.1)=d (p.2,p.1)-m p.1+V (p.2,p.1)} :=
      measurableSet_eq_fun (hRm.comp measurable_swap) (hmeas.comp measurable_swap)
    exact (Measure.measurePreserving_swap (μ:=ν) (ν:=Q)).quasiMeasurePreserving.ae
      ((Measure.ae_prod_iff_ae_ae hs).2 hRpoint)
  have hRint : Integrable R (ν.prod Q) :=
    (hR.integrable one_le_two).mono_measure (Measure.prod_mono hν le_rfl)
  filter_upwards [hRint.prod_right_ae,Measure.ae_ae_of_ae_prod hprod,hVi] with ω h1 h2 hv
  refine ((h1.add hm).sub hv).congr ?_
  filter_upwards [h2] with z hz
  change R (ω,z)+m z-V (ω,z)=d (ω,z)
  rw [hz]
  ring

end IGBlueprint.Lib.N4_1
