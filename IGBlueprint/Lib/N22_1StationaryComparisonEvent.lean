import IGBlueprint.Lib.N22_1StationaryGapKernel

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N20_0 OneRad OneLaw RadTransfer RMk QuantumZipper.RS

/-- Under a product center/Wiener intensity, an independent stationary
starting gap has the actual canonical strong-solution certificate. -/
theorem stationary_comparison_event {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [SigmaFinite P] {C : Ω→ℝ} {H : Ω→CPath}
    (hC : Measurable C) (hH : Measurable H)
    {q ρ μ : ℝ} (hq : 0<q) (hρ : -2<ρ)
    {W : Measure CPath} [IsProbabilityMeasure W] (hW : IsBrownianReal canonBM0 W)
    (hJoint : P.map (fun z=>(C z,H z))=volume.prod W) :
    ∀ᵐ z∂P.prod (gapLaw q ρ μ),(z.2,H z.1)∈canonicalGapEvent q ρ μ := by
  let π₀ := gapLaw q ρ μ
  letI : IsProbabilityMeasure π₀ := (gapLaw_probability hq hρ).1
  have hRange : ∀ᵐ z∂π₀,z∈Icc 0 (2*π) := by
    have h := (gapLaw_probability (μ:=μ) hq hρ).2
    exact (ae_iff.2 h).mono fun z hz=>Ioo_subset_Icc_self hz
  let E : Set (Ω×ℝ) := {z|(z.2,H z.1)∈canonicalGapEvent q ρ μ}
  have hE : MeasurableSet E :=
    (measurable_snd.prodMk (hH.comp measurable_fst))
      (measurableSet_canonicalGapEvent (μ:=μ) hq hρ)
  apply (Measure.ae_prod_mem_iff_ae_ae_mem hE).2
  apply (Measure.ae_ae_comm (μ:=P) (ν:=π₀) hE).2
  filter_upwards [hRange] with z hz
  have hw : ∀ᵐ w∂W,(z,w)∈canonicalGapEvent q ρ μ := by
    filter_upwards [ae_fin_eq (q:=q) (μ:=μ) hW measurable_canonBM0 continuous_canonBM0 hρ hz] with w hw
    have hh := goodGap_gapPath continuous_canonBM0 hρ hw.1 hw.2
    exact ⟨hw.1,fun r=>hh.2.2.2 (r:ℝ).toNNReal⟩
  have hj : ∀ᵐ y∂(volume : Measure ℝ).prod W,(z,y.2)∈canonicalGapEvent q ρ μ :=
    (Measure.quasiMeasurePreserving_snd (μ:=volume) (ν:=W)).ae hw
  rw [←hJoint] at hj
  have he := ae_of_ae_map (hC.prodMk hH).aemeasurable hj
  exact he

end IGBlueprint.Lib.N22_1
