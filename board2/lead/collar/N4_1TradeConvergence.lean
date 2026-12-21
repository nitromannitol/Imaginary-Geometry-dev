import IGBlueprint.Lib.N4_1ItoCube
import IGBlueprint.Lib.N4_1ItoGrid
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! The Taylor remainder converges in probability even when the cubic
coefficient and total-variation bounds depend on the sample. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open Semimart
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {M Q D H G : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0}

theorem trade_measurable (hm : StronglyAdapted 𝓕 M) (hd : StronglyAdapted 𝓕 D) (n : ℕ) :
    Measurable (trade M D s t n) := by
  have hM (u) := ((hm u).mono (𝓕.le u)).measurable
  have hD (u) := ((hd u).mono (𝓕.le u)).measurable
  unfold trade
  exact Finset.measurable_sum _ fun i _ => (hD _).mul ((hM _).sub (hM _))

theorem trade_error_in_measure {α : ℝ → Ω → ℝ} {K : ℝ}
    (hm : Martingale M 𝓕 P) (hk : ∀ t ω, |M t ω| ≤ K) (hc : ∀ ω, Continuous (M · ω))
    (hQ : Q = fun t ω => M t ω ^ 2 - ∫ u in (0 : ℝ)..t, α u ω)
    (hq : Martingale Q 𝓕 P) (hα0 : ∀ u ω, 0 ≤ α u ω) (hαK : ∀ u ω, α u ω ≤ K)
    (hαm : ∀ ω, Measurable (α · ω)) (hd : StronglyAdapted 𝓕 D)
    (hh : StronglyAdapted 𝓕 H) (hg : StronglyAdapted 𝓕 G) (hst : s ≤ t)
    (h : ∀ᵐ ω ∂P, ∃ C B, 0 ≤ C ∧ 0 ≤ B ∧ ControlledTrades M Q D H G C B ω) :
    TendstoInMeasure P (fun n ω => G t ω-G s ω-(trade M D s t n ω+trade Q H s t n ω))
      atTop (fun _ => 0) := by
  let E := fun n ω => G t ω-G s ω-(trade M D s t n ω+trade Q H s t n ω)
  let U := cubeSum (fun _ : Unit => M) s t ()
  have hUn (n ω) : 0 ≤ U n ω := Finset.sum_nonneg fun i _ => pow_nonneg (abs_nonneg _) _
  obtain ⟨hi,hl⟩ := scalar_cube hm hk hc (hQ ▸ hq) hα0 hαK hαm hst 1
  simp only [one_mul] at hi hl
  have hu : TendstoInMeasure P U atTop (fun _ => 0) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero (fun n => (hi n).aestronglyMeasurable)
      aestronglyMeasurable_const ?_
    have ht := ENNReal.tendsto_ofReal hl
    rw [ENNReal.ofReal_zero] at ht
    refine ht.congr fun n => ?_
    rw [show (fun _ : Ω => (0:ℝ)) = 0 from rfl,sub_zero,eLpNorm_one_eq_lintegral_enorm,ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ (hUn n))]
    congr 1
    funext ω
    rw [Real.enorm_eq_ofReal_abs,abs_of_nonneg (hUn n ω)]
  have he (n) : Measurable (E n) :=
    (((hg t).mono (𝓕.le t)).measurable.sub ((hg s).mono (𝓕.le s)).measurable).sub
      ((trade_measurable hm.stronglyAdapted hd n).add (trade_measurable hq.stronglyAdapted hh n))
  refine (exists_seq_tendstoInMeasure_atTop_iff (fun n => (he n).aestronglyMeasurable)).2 ?_
  intro ns hns
  obtain ⟨r,hr,hr'⟩ := (hu.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨r,hr,?_⟩
  filter_upwards [hr',h] with ω hw hω
  obtain ⟨C,B,hC,hB,hω⟩ := hω
  have hp := grid_trade_limit hB hst hω
  have hlim := hw.const_mul C
  rw [mul_zero] at hlim
  apply tendsto_zero_iff_norm_tendsto_zero.2
  refine tendsto_order.2 ⟨fun y hy => Eventually.of_forall fun i => hy.trans_le (norm_nonneg _),?_⟩
  intro e he
  filter_upwards [(hns.tendsto_atTop.comp hr.tendsto_atTop).eventually (hp (e/2) (half_pos he)),
    hlim.eventually (gt_mem_nhds (half_pos he))] with i hi' hj
  rw [Real.norm_eq_abs]
  change |E (ns (r i)) ω| < e
  dsimp [E] at hi' ⊢
  change C * U (ns (r i)) ω < e/2 at hj
  change |G t ω-G s ω-(trade M D s t (ns (r i)) ω+trade Q H s t (ns (r i)) ω)| ≤ C * U (ns (r i)) ω + e/2 at hi'
  linarith

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.trade_error_in_measure
