import IGBlueprint.Lib.N22_1CenterIntensity

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- On a sigma-finite entrance intensity, forgetting a stopped history
while retaining its conditional Gaussian center preserves that
Gaussian kernel. No finite disintegration hypothesis is needed. -/
theorem center_given_coarsen {Ω H : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    {P : Measure Ω} {A : Ω→H} {F N : Ω→ℝ}
    (K : Kernel H ℝ) [IsMarkovKernel K] (hG : Given P A F K)
    {T : H→ℝ} (hT : Measurable T) (hN : N=ᵐ[P] T∘A) {v : ℝ≥0}
    (hK : ∀ᵐ x∂P,K (A x)=gaussianReal (N x) v) :
    Given P N F (fun n=>gaussianReal n v) := by
  have hNm : AEMeasurable N P := (hT.comp_aemeasurable hG.1).congr hN.symm
  have hφ : Measurable (fun n : ℝ=>gaussianReal n v) := by
    exact measurable_gaussianReal.comp (measurable_id.prodMk measurable_const)
  refine ⟨hNm,hG.2.1,hφ.aemeasurable,ae_of_all _ fun _=>inferInstance,?_⟩
  intro B C hB hC
  have hRect := hG.2.2.2.2 (T⁻¹' B) C (hT hB) hC
  have he : {x|N x∈B ∧ F x∈C}=ᵐ[P] {x|A x∈T⁻¹' B ∧ F x∈C} := by
    filter_upwards [hN] with x hx
    apply propext
    change N x=T (A x) at hx
    change (N x∈B ∧ F x∈C)↔(T (A x)∈B ∧ F x∈C)
    rw [hx]
  rw [measure_congr he,hRect]
  have hr : N⁻¹' B=ᵐ[P] A⁻¹' (T⁻¹' B) := hN.mono fun x hx=>by apply propext;change N x=T (A x) at hx;change N x∈B↔T (A x)∈B;rw [hx]
  rw [Measure.restrict_congr_set hr]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hK] with x hx
  rw [hx]

end IGBlueprint.Lib.N22_1
