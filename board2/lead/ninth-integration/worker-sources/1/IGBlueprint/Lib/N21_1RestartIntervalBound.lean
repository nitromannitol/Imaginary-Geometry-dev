import IGBlueprint.Lib.N21_1RestartIntervalSq

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N2_2Ito IGBlueprint.Lib.N2_2Avg

/-- Finite random stopped intervals obey the energy bound from the
deterministic-grid stochastic integral, by rounding and Fatou. -/
theorem restartIntervalSum_energy_le {Ω ι : Type} [Fintype ι] [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {Y : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0∞} (hY : IsSqMart F P Y (clockA τ)) (hτ : Measurable τ)
    (hYc : ∀ ω,Continuous (Y · ω)) {s t : ι → Ω → ℝ≥0} {c : ι → Ω → ℝ}
    (hs : ∀ i,IsStoppingTime F (fun ω => (s i ω:WithTop ℝ≥0)))
    (ht : ∀ i,IsStoppingTime F (fun ω => (t i ω:WithTop ℝ≥0)))
    (hc : ∀ i,Measurable[(hs i).measurableSpace] (c i))
    (hst : ∀ i ω,s i ω ≤ t i ω) {W C : ℝ} (hW : 0 ≤ W) (hC : 0 ≤ C)
    (hw : ∀ i ω,(t i ω:ℝ)-(s i ω:ℝ) ≤ W) (hcb : ∀ i ω,|c i ω| ≤ C) :
    MemLp (restartIntervalSum Y s t c) 2 P ∧
      (∫ ω,(restartIntervalSum Y s t c ω)^2 ∂P) ≤ 
        ∫ ω,(∫ u in below τ ω,(restartIntervalStep s t c ω u)^2) ∂P := by
  let Z := restartIntervalSum Y s t c
  let Zₙ (n : ℕ) := elemSum Y n (restartIntervalCoef s t c n)
  let A := ∫ ω,(∫ u in below τ ω,(restartIntervalStep s t c ω u)^2) ∂P
  have hSm (i : ι) : Measurable (s i) := measurable_coe_nnreal_ennreal_iff.1 (hs i).measurable'
  have hTm (i : ι) : Measurable (t i) := measurable_coe_nnreal_ennreal_iff.1 (ht i).measurable'
  have hcm (i : ι) : Measurable (c i) := (hc i).mono (hs i).measurableSpace_le le_rfl
  have hcoeff (n j : ℕ) := restartIntervalCoef_adapted hs ht hc hC hcb n j
  have hn (n : ℕ) : MemLp (Zₙ n) 2 P := hY.memLp_elemSum (fun j => (hcoeff n j).1) (fun j => (hcoeff n j).2)
  have hpoint (ω : Ω) : Tendsto (fun n => Zₙ n ω) atTop (𝓝 (Z ω)) := tendsto_restartIntervalSum Y hYc s t c hst ω
  have hconv : TendstoInMeasure P Zₙ atTop Z := tendstoInMeasure_of_tendsto_ae (fun n => (hn n).1) (ae_of_all _ hpoint)
  have hZm := hconv.aestronglyMeasurable (fun n => (hn n).1)
  have hE (n : ℕ) : (∫ ω,(Zₙ n ω)^2 ∂P)=∫ ω,(∫ u in below τ ω,(stepC n (fun j => restartIntervalCoef s t c n j ω) u)^2) ∂P := by
    simp only [Zₙ,pow_two]
    exact hY.integral_elemSum_mul_eq hτ (fun j => (hcoeff n j).1) (fun j => (hcoeff n j).1) (fun j => (hcoeff n j).2) (fun j => (hcoeff n j).2)
  have hlim : Tendsto (fun n => ∫ ω,(Zₙ n ω)^2 ∂P) atTop (𝓝 A) := by
    simpa only [hE,A] using tendsto_restartIntervalStep_energy (P := P) hτ hSm hTm hcm hst hW hC hw hcb
  have hf : ∀ n, AEMeasurable (fun ω => ENNReal.ofReal ((Zₙ n ω)^2)) P := fun n =>
    (ENNReal.measurable_ofReal.comp_aemeasurable ((hn n).1.aemeasurable.pow_const 2))
  have hFatou := lintegral_liminf_le' (u := atTop) hf
  have heq : ∀ᵐ ω ∂P,liminf (fun n => ENNReal.ofReal ((Zₙ n ω)^2)) atTop=ENNReal.ofReal ((Z ω)^2) := by
    exact ae_of_all _ fun ω => ((ENNReal.continuous_ofReal.tendsto _).comp ((hpoint ω).pow 2)).liminf_eq
  have hN (n : ℕ) : (∫⁻ ω,ENNReal.ofReal ((Zₙ n ω)^2) ∂P)=ENNReal.ofReal (∫ ω,(Zₙ n ω)^2 ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal (hn n).integrable_sq (ae_of_all _ fun _ => sq_nonneg _)).symm
  rw [lintegral_congr_ae heq] at hFatou
  simp_rw [hN] at hFatou
  have hlimOf : Tendsto (fun n => ENNReal.ofReal (∫ ω,(Zₙ n ω)^2 ∂P)) atTop (𝓝 (ENNReal.ofReal A)) :=
    (ENNReal.continuous_ofReal.tendsto _).comp hlim
  rw [hlimOf.liminf_eq] at hFatou
  have hZ2 : MemLp Z 2 P := (memLp_two_iff_integrable_sq hZm).2 ⟨hZm.pow 2,by
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => sq_nonneg (Z ω))]
    exact hFatou.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hZ2,?_⟩
  have hA : 0 ≤ A := integral_nonneg fun ω => integral_nonneg fun _ => sq_nonneg _
  rw [← ofReal_integral_eq_lintegral_ofReal hZ2.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)] at hFatou
  exact (ENNReal.ofReal_le_ofReal_iff hA).1 hFatou

end IGBlueprint.Lib.N21_1Pair
