import IGBlueprint.Lib.N21_2GaussianLimit
import IGBlueprint.Lib.N21_2GivenCondDistrib
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem centered_gaussian_tendstoInMeasure {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℕ→Ω→ℝ} (hf : ∀ n,AEMeasurable (f n) P) {v : ℕ→ℝ} (hv : ∀ n,0≤v n)
    (hG : ∀ n,P.map (f n)=gaussianReal 0 (v n).toNNReal) (hV : Tendsto v atTop (𝓝 0)) :
    TendstoInMeasure P f atTop 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hT : Tendsto (fun n=>ENNReal.ofReal (v n/ε^2)) atTop (𝓝 0) := by
    have h : Tendsto (fun n=>v n/ε^2) atTop (𝓝 0) := by simpa using hV.div_const (ε^2)
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto (0:ℝ)).comp h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT (fun _=>bot_le) (fun n=>?_)
  · have hmem : MemLp (f n) 2 P := by
      have h := memLp_id_gaussianReal (μ:=0) (v:=(v n).toNNReal) 2
      rw [← hG n] at h
      exact (memLp_map_measure_iff aestronglyMeasurable_id (hf n)).1 h
    have hmean : ∫ x,f n x∂P=0 := by
      change (∫ x,id (f n x)∂P)=0
      rw [← integral_map (hf n) stronglyMeasurable_id.aestronglyMeasurable,hG]
      exact integral_id_gaussianReal
    have hvar : variance (f n) P=v n := by
      rw [← variance_id_map (hf n),hG,variance_id_gaussianReal,Real.coe_toNNReal _ (hv n)]
    simpa [Pi.zero_apply,sub_zero,Real.norm_eq_abs,hmean,hvar] using meas_ge_le_variance_div_sq hmem hε

theorem given_ae_fiber {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [Nonempty Y]
    {P : Measure Ω} [IsFiniteMeasure P] {H : Ω→X} {F : Ω→Y}
    {K : Kernel X Y} [IsMarkovKernel K] (hK : Given P H F K)
    {S : Set Y} (hS : MeasurableSet S) (h : ∀ᵐ x∂P,F x∈S) :
    ∀ᵐ x∂P,∀ᵐ y∂K (H x),y∈S := by
  obtain ⟨κ,hκ,hκK,hFG⟩ := N1_1.map_pair_eq_compProd hK
  letI := hκ
  have he : P.map H ⊗ₘ K=P.map (fun x=>(H x,F x)) := by
    rw [← Measure.compProd_congr hκK,← hFG]
  have hMeas : AEMeasurable (fun x=>(H x,F x)) P := hK.1.prodMk hK.2.1
  have hh : ∀ᵐ z∂P.map (fun x=>(H x,F x)),z.2∈S := (ae_map_iff hMeas (measurable_snd hS)).2 h
  rw [← he] at hh
  exact ae_of_ae_map hK.1 (Measure.ae_ae_of_ae_compProd hh)

end IGBlueprint.Lib.N21_2
