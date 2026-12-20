import IGBlueprint.Lib.N4_1AmbientProductMartingale
import IGBlueprint.Lib.N4_1AmbientBlockFubini
import IGBlueprint.Lib.N4_1AmbientMeanClock

/-! A pointwise common-clock correction, including the value after
loss, gives the same spatially tested mean difference as the exact
conditional field martingales. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito

variable {Ω Z : Type} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]
  {P : Measure Ω} {Q : Measure Z} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {F : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0∞}

/-- Convergence in measure persists under domination of the sample measure. -/
theorem ambient_tendstoInMeasure_of_le {ν μ : Measure Ω} (hν : ν ≤ μ)
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} (h : TendstoInMeasure μ f atTop g) :
    TendstoInMeasure ν f atTop g := by
  intro ε hε
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h ε hε)
    (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun _ => hν _)

/-- Spatial averaging of the genuine block integrals preserves the
terminal correction on a dominated sample measure. -/
theorem ambient_tested_point_difference_of_le {ν : Measure Ω} [IsFiniteMeasure ν] (hν : ν ≤ P) (hX : IsSqMart F P X (clockA τ)) (hτ : Measurable τ)
    {g : Ω × Z → ℝ → ℝ} {K L : ℝ}
    (hg : IsIntegrand (WholeField.prodFiltration F (⊤ : Filtration ℝ≥0 mZ)) g K)
    (hgs : ∀ z, IsIntegrand F (fun ω => g (ω,z)) K)
    (hgm : ∀ ω, Measurable fun p : ℝ × Z => g (ω,p.2) p.1)
    (hgb : ∀ p u, |g p u| ≤ L)
    {J : Ω → ℝ}
    (hJ : TendstoInMeasure ν (predSum X (fun ω u => ∫ z,g (ω,z) u ∂Q)) atTop J)
    {m : Z → ℝ} (hm : Integrable m Q) (hmm : Measurable m)
    {V d : Ω × Z → ℝ} (hVm : Measurable V) (hdm : Measurable d)
    (hVi : ∀ᵐ ω ∂ν, Integrable (fun z => V (ω,z)) Q)
    (hdi : ∀ᵐ ω ∂ν, Integrable (fun z => d (ω,z)) Q)
    (hpoint : ∀ᵐ z ∂Q, TendstoInMeasure ν (predSum X (fun ω => g (ω,z))) atTop
      (fun ω => d (ω,z)-m z+V (ω,z))) :
    (fun ω => (∫ z,m z ∂Q)+J ω-(∫ z,V (ω,z) ∂Q)) =ᵐ[ν]
      fun ω => ∫ z,d (ω,z) ∂Q := by
  obtain ⟨R,hRm,hR,hpointR,havg⟩ := exists_ambient_block_integral hX hτ
    (ambient_sqMart_prod_fst (Q := Q) hX) hg hgs
  have havg' : TendstoInMeasure P (predSum X (fun ω u => ∫ z,g (ω,z) u ∂Q))
      atTop (fun ω => ∫ z,R (ω,z) ∂Q) := by
    refine havg.congr_left fun n => ae_of_all _ fun ω => ?_
    exact (ambient_predSum_spatial_integral g hgm hgb n ω).symm
  have hJR := tendstoInMeasure_ae_unique hJ (ambient_tendstoInMeasure_of_le hν havg')
  have hRpoint : ∀ᵐ z ∂Q, ∀ᵐ ω ∂ν, R (ω,z) = d (ω,z)-m z+V (ω,z) := by
    filter_upwards [hpoint,hpointR] with z h1 h2
    exact tendstoInMeasure_ae_unique (ambient_tendstoInMeasure_of_le hν h2) h1
  have hmeas : Measurable (fun p : Ω × Z => d p-m p.2+V p) :=
    (hdm.sub (hmm.comp measurable_snd)).add hVm
  have hprod : ∀ᵐ p ∂(ν.prod Q), R p = d p-m p.2+V p := by
    have hs : MeasurableSet {p : Z × Ω | R (p.2,p.1) = d (p.2,p.1)-m p.1+V (p.2,p.1)} :=
      measurableSet_eq_fun (hRm.comp measurable_swap) (hmeas.comp measurable_swap)
    have hswap := (Measure.measurePreserving_swap (μ := ν) (ν := Q)).quasiMeasurePreserving
    exact hswap.ae ((Measure.ae_prod_iff_ae_ae hs).2 hRpoint)
  filter_upwards [hJR,Measure.ae_ae_of_ae_prod hprod,hVi,hdi] with ω h1 h2 hv hd
  rw [h1,integral_congr_ae h2]
  change (∫ z,m z ∂Q)+(∫ z,((fun z => d (ω,z))-m) z+V (ω,z) ∂Q)-(∫ z,V (ω,z) ∂Q) = _
  have he : (∫ z,((fun z => d (ω,z))-m) z ∂Q) = (∫ z,d (ω,z) ∂Q)-(∫ z,m z ∂Q) :=
    integral_sub hd hm
  rw [integral_add (hd.sub hm) hv,he]
  ring

/-- Full-probability case of spatial averaging. -/
theorem ambient_tested_point_difference (hX : IsSqMart F P X (clockA τ)) (hτ : Measurable τ)
    {g : Ω × Z → ℝ → ℝ} {K L : ℝ}
    (hg : IsIntegrand (WholeField.prodFiltration F (⊤ : Filtration ℝ≥0 mZ)) g K)
    (hgs : ∀ z, IsIntegrand F (fun ω => g (ω,z)) K)
    (hgm : ∀ ω, Measurable fun p : ℝ × Z => g (ω,p.2) p.1)
    (hgb : ∀ p u, |g p u| ≤ L)
    {J : Ω → ℝ}
    (hJ : TendstoInMeasure P (predSum X (fun ω u => ∫ z,g (ω,z) u ∂Q)) atTop J)
    {m : Z → ℝ} (hm : Integrable m Q) (hmm : Measurable m)
    {V d : Ω × Z → ℝ} (hVm : Measurable V) (hdm : Measurable d)
    (hVi : ∀ᵐ ω ∂P, Integrable (fun z => V (ω,z)) Q)
    (hdi : ∀ᵐ ω ∂P, Integrable (fun z => d (ω,z)) Q)
    (hpoint : ∀ᵐ z ∂Q, TendstoInMeasure P (predSum X (fun ω => g (ω,z))) atTop
      (fun ω => d (ω,z)-m z+V (ω,z))) :
    (fun ω => (∫ z,m z ∂Q)+J ω-(∫ z,V (ω,z) ∂Q)) =ᵐ[P]
      fun ω => ∫ z,d (ω,z) ∂Q :=
  ambient_tested_point_difference_of_le (ν:=P) le_rfl hX hτ hg hgs hgm hgb hJ hm hmm hVm hdm hVi hdi hpoint

end IGBlueprint.Lib.N4_1
