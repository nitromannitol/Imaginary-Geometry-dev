import IGBlueprint.Lib.N20_0RandomGap

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N20_0 OneRad OneLaw RadTransfer RMk QuantumZipper.RS

/-- The canonical continuation from a random initial gap is usable at
sigma-finite absolute intensity. The product condition is an exact
joint measure identity, avoiding a probability normalization. -/
theorem ae_goodGap_of_product {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [SigmaFinite P] {q ρ μ : ℝ} (hq : 0<q) (hρ : -2<ρ)
    {Z : Ω→ℝ} {H : Ω→CPath} (hZm : Measurable Z) (hHm : Measurable H)
    {W : Measure CPath} [IsProbabilityMeasure W]
    (hprod : P.map (fun x=>(Z x,H x))=(P.map Z).prod W)
    (hZ : ∀ᵐ x∂P,Z x∈Icc 0 (2*π)) (hB : IsBrownianReal canonBM0 W) :
    ∀ᵐ x∂P,GoodGap q ρ μ (Z x) (fun t=>canonBM0 t (H x))
      (gapPath q ρ μ (Z x) canonBM0 (H x)) := by
  have hs := measurableSet_canonicalGapEvent (μ:=μ) hq hρ
  have hz : ∀ᵐ z∂P.map Z,z∈Icc 0 (2*π) :=
    (ae_map_iff hZm.aemeasurable measurableSet_Icc).2 hZ
  have hp : ∀ᵐ p∂P.map (fun ω=>(Z ω,H ω)),p∈canonicalGapEvent q ρ μ := by
    rw [hprod,Measure.ae_prod_mem_iff_ae_ae_mem hs]
    filter_upwards [hz] with z hzi
    filter_upwards [ae_fin_eq (q:=q) (μ:=μ) hB measurable_canonBM0 continuous_canonBM0 hρ hzi]
      with ω hω
    have hg := goodGap_gapPath continuous_canonBM0 hρ hω.1 hω.2
    exact ⟨hω.1,fun r=>hg.2.2.2 (r:ℝ).toNNReal⟩
  exact ((ae_map_iff (hZm.prodMk hHm).aemeasurable hs).1 hp).mono
    fun _ hx=>goodGap_of_canonicalGapEvent hρ hx

end IGBlueprint.Lib.N22_1
