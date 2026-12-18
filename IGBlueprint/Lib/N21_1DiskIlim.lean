import IGBlueprint.Lib.N21_1DiskLinear

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N2_2Ito
open IGBlueprint.Lib.N2_2Integrand (filt)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {X : Ω → Radial} {q μ : ℝ} {a : CircleWord} {B : ℝ≥0 → Ω → ℝ}

/-- A measurable version of each stochastic integral at an arbitrary
augmented stopping time. -/
theorem exists_diskIlim (hq : 0<q) (ha : a.ordered)
    (hs : RadialSDE q μ a P F X B) (hLaw : P.map X=radial q μ a)
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i)) (hBc : ∀ ω,Continuous (B · ω))
    {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime (filt F P) τ) :
    ∃ J : DiskTest → Ω → ℝ,∀ φ,Measurable (J φ) ∧ MemLp (J φ) 2 P ∧
      TendstoInMeasure P (predSum (stoppedProcess B τ) (diskIntegrand a.data.length X φ)) atTop (J φ) := by
  have hh (φ : DiskTest) : ∃ I : Ω → ℝ,Measurable I ∧ MemLp I 2 P ∧
      TendstoInMeasure P (predSum (stoppedProcess B τ) (diskIntegrand a.data.length X φ)) atTop I := by
    obtain ⟨I,hI,_,hlim⟩ := exists_radial_predSum_limit hq ha hs hLaw hc hBc hτ φ
    exact ⟨hI.1.mk I,hI.1.stronglyMeasurable_mk.measurable,(memLp_congr_ae hI.1.ae_eq_mk).1 hI,hlim.congr_right hI.1.ae_eq_mk⟩
  choose J hJ using hh
  exact ⟨J,hJ⟩

variable {J : DiskTest → Ω → ℝ} {τ : Ω → ℝ≥0∞}

/-- The stochastic integral is additive in the test, using common
subsequences of the three convergences in probability. -/
theorem ae_diskIlim_add (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (hInt : ∀ ω φ,MemLp (diskIntegrand a.data.length X φ ω) 2 (volume.restrict (Ioi 0)))
    (hJ : ∀ φ,TendstoInMeasure P (predSum (stoppedProcess B τ) (diskIntegrand a.data.length X φ)) atTop (J φ))
    (φ ψ : DiskTest) : J (φ+ψ)=ᵐ[P] J φ+J ψ := by
  obtain ⟨n,hn,h1⟩ := (hJ (φ+ψ)).exists_seq_tendsto_ae
  obtain ⟨m,hm,h2⟩ := ((hJ φ).comp hn.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨k,hk,h3⟩ := ((hJ ψ).comp (hn.tendsto_atTop.comp hm.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [h1,h2,h3] with ω h1 h2 h3
  have hh1 := h1.comp (hm.tendsto_atTop.comp hk.tendsto_atTop)
  have hh2 := h2.comp hk.tendsto_atTop
  have hsum := hh2.add h3
  refine tendsto_nhds_unique hh1 (hsum.congr fun i => ?_)
  simp only [Function.comp_apply]
  rw [disk_predSum_add hc hInt]
  rfl

theorem ae_diskIlim_smul (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (hInt : ∀ ω φ,MemLp (diskIntegrand a.data.length X φ ω) 2 (volume.restrict (Ioi 0)))
    (hJ : ∀ φ,TendstoInMeasure P (predSum (stoppedProcess B τ) (diskIntegrand a.data.length X φ)) atTop (J φ))
    (c : ℝ) (φ : DiskTest) : J (c • φ)=ᵐ[P] c • J φ := by
  obtain ⟨n,hn,h1⟩ := (hJ (c • φ)).exists_seq_tendsto_ae
  obtain ⟨m,hm,h2⟩ := ((hJ φ).comp hn.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [h1,h2] with ω h1 h2
  have hh1 := h1.comp hm.tendsto_atTop
  have hh2 := h2.const_mul c
  refine tendsto_nhds_unique hh1 (hh2.congr fun i => ?_)
  simp only [Function.comp_apply,smul_eq_mul]
  rw [disk_predSum_smul hc hInt]
  rfl

theorem ae_diskIlim_sum (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (hInt : ∀ ω φ,MemLp (diskIntegrand a.data.length X φ ω) 2 (volume.restrict (Ioi 0)))
    (hJ : ∀ φ,TendstoInMeasure P (predSum (stoppedProcess B τ) (diskIntegrand a.data.length X φ)) atTop (J φ))
    {ι : Type*} (S : Finset ι) (c : ι → ℝ) (φ : ι → DiskTest) :
    J (∑ i∈S,c i • φ i)=ᵐ[P] fun ω => ∑ i∈S,c i*J (φ i) ω := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change J 0=ᵐ[P] (0:Ω → ℝ)
    simpa using ae_diskIlim_smul hc hInt hJ 0 (0:DiskTest)
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [ae_diskIlim_add hc hInt hJ (c i • φ i) (∑ j∈S,c j • φ j),
      ae_diskIlim_smul hc hInt hJ (c i) (φ i),ih] with ω h1 h2 h3
    rw [h1,Pi.add_apply,h2,Pi.smul_apply,smul_eq_mul,h3,Finset.sum_insert hi]

end IGBlueprint.Lib.N21_1Pair
