import IGBlueprint.Lib.N78_MhdDef

/-!
# Node 78.1, `held_diff`: a function read in cells is locally integrable

`cells_locallyIntegrable`, `ae_chart`: taken over from `MeansFlowRoot.lean` (commit 4cd8a48a) of the other group with their proofs, text unchanged.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mhd

open IGBlueprint IGBlueprint.E3

/-- A function which in every cell is read from the piece of the moving path through a kernel with bounded second
moments, and vanishes off the cells, is almost surely locally integrable. -/
theorem cells_locallyIntegrable {q : ℝ} {V : Set ℂ} {W : Curve → Set ℂ} {ν : Measure Curve}
    [IsProbabilityMeasure ν] (C : Cells q V W ν) (f : Curve → ℂ → ℝ) (N : C.ι → Curve × ℂ → ℝ)
    (hN : ∀ i, Measurable (N i)) (K : ℝ≥0)
    (hK : ∀ i, ∀ z ∈ QuantumZipper.H, ∫⁻ c, ENNReal.ofReal (N i (c, z) ^ 2) ∂ν.map (C.X i) ≤ K)
    (hf : ∀ᵐ B ∂ν, (∀ i, ∀ᵐ x ∂volume.restrict (C.U i), f B x = N i (C.X i B, C.g i x)) ∧
      ∀ᵐ x ∂(volume : Measure ℂ), x ∉ ⋃ i, C.U i → f B x = 0) :
    ∀ᵐ B ∂ν, LocallyIntegrable (f B) := by
  have := C.countable
  have hg : ∀ i, Measurable ((C.U i).indicator (C.g i)) := fun i => by
    rw [← Set.piecewise_eq_indicator]
    exact ContinuousOn.measurable_piecewise (C.hg i).diffOn.continuousOn continuousOn_const
      (C.isOpen i).measurableSet
  set F : C.ι → Curve × ℂ → ℝ := fun i => (Prod.snd ⁻¹' C.U i).indicator
    fun a => N i (C.X i a.1, (C.U i).indicator (C.g i) a.2) with hFdef
  have hF : ∀ i, Measurable (F i) := fun i =>
    ((hN i).comp (((C.meas i).comp measurable_fst).prodMk ((hg i).comp measurable_snd))).indicator
      (measurable_snd (C.isOpen i).measurableSet)
  set G : Curve × ℂ → ℝ := fun a =>
    (∑' i, ENNReal.ofReal (F i a)).toReal - (∑' i, ENNReal.ofReal (-F i a)).toReal with hGdef
  have hG : Measurable G :=
    (Measurable.ennreal_tsum fun i => (hF i).ennreal_ofReal).ennreal_toReal.sub
      (Measurable.ennreal_tsum fun i => (hF i).neg.ennreal_ofReal).ennreal_toReal
  have hin : ∀ i (B : Curve) (x : ℂ), x ∈ C.U i → G (B, x) = N i (C.X i B, C.g i x) ∧
      ∑' k, ENNReal.ofReal (F k (B, x) ^ 2) = ENNReal.ofReal (N i (C.X i B, C.g i x) ^ 2) := by
    intro i B x hx
    have h0 : ∀ k, k ≠ i → F k (B, x) = 0 := fun k hk =>
      indicator_of_notMem (show (B, x) ∉ Prod.snd ⁻¹' C.U k from
        fun h => Set.disjoint_left.1 (C.disj hk) h hx) _
    have h1 : F i (B, x) = N i (C.X i B, C.g i x) := by
      simp only [hFdef]
      rw [indicator_of_mem (show (B, x) ∈ Prod.snd ⁻¹' C.U i from hx), indicator_of_mem hx]
    refine ⟨?_, ?_⟩
    · simp only [hGdef]
      rw [tsum_eq_single i fun k hk => by rw [h0 k hk, ENNReal.ofReal_zero],
        tsum_eq_single i fun k hk => by rw [h0 k hk, neg_zero, ENNReal.ofReal_zero], h1,
        ENNReal.toReal_ofReal', ENNReal.toReal_ofReal', max_zero_sub_eq_self]
    · rw [tsum_eq_single i fun k hk => by rw [h0 k hk]; simp, h1]
  have hout : ∀ (B : Curve) (x : ℂ), x ∉ ⋃ i, C.U i → G (B, x) = 0 ∧
      ∑' k, ENNReal.ofReal (F k (B, x) ^ 2) = 0 := by
    intro B x hx
    have h0 : ∀ k, F k (B, x) = 0 := fun k =>
      indicator_of_notMem (show (B, x) ∉ Prod.snd ⁻¹' C.U k from fun h => hx (mem_iUnion.2 ⟨k, h⟩)) _
    exact ⟨by simp [hGdef, h0], by simp [h0]⟩
  have hsq : ∀ a : Curve × ℂ, ENNReal.ofReal (G a ^ 2) = ∑' k, ENNReal.ofReal (F k a ^ 2) := by
    rintro ⟨B, x⟩
    by_cases hx : x ∈ ⋃ i, C.U i
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      rw [(hin i B x hi).1, (hin i B x hi).2]
    · rw [(hout B x hx).1, (hout B x hx).2]
      simp
  have hbound : ∀ x : ℂ, ∫⁻ B, ENNReal.ofReal (G (B, x) ^ 2) ∂ν ≤ K := by
    intro x
    by_cases hx : x ∈ ⋃ i, C.U i
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      have hgx : C.g i x ∈ QuantumZipper.H := (C.hg i).image_eq ▸ mem_image_of_mem _ hi
      simp_rw [(hin i _ x hi).1]
      rw [← lintegral_map (f := fun c => ENNReal.ofReal (N i (c, C.g i x) ^ 2))
        ((hN i).comp (measurable_id.prodMk measurable_const) |>.pow_const 2).ennreal_ofReal (C.meas i)]
      exact hK i _ hgx
    · simp [fun B => (hout B x hx).1]
  have hfin : ∀ n : ℕ, ∀ᵐ B ∂ν,
      ∫⁻ x in Metric.closedBall (0 : ℂ) n, ENNReal.ofReal (G (B, x) ^ 2) < ∞ := by
    intro n
    have hm : Measurable fun a : Curve × ℂ => ENNReal.ofReal (G a ^ 2) := (hG.pow_const 2).ennreal_ofReal
    refine ae_lt_top hm.lintegral_prod_right' (ne_of_lt ?_)
    rw [lintegral_lintegral_swap hm.aemeasurable]
    calc ∫⁻ x in Metric.closedBall (0 : ℂ) n, ∫⁻ B, ENNReal.ofReal (G (B, x) ^ 2) ∂ν
        ≤ ∫⁻ _ in Metric.closedBall (0 : ℂ) n, (K : ℝ≥0∞) := lintegral_mono fun x => hbound x
      _ < ∞ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top ENNReal.coe_lt_top measure_closedBall_lt_top
  filter_upwards [ae_all_iff.2 hfin, hf] with B hB hfB
  have hfG : f B =ᵐ[volume] fun x => G (B, x) := by
    have h1 : ∀ᵐ x ∂(volume : Measure ℂ), ∀ i, x ∈ C.U i → f B x = N i (C.X i B, C.g i x) :=
      ae_all_iff.2 fun i => (ae_restrict_iff' (C.isOpen i).measurableSet).1 (hfB.1 i)
    filter_upwards [h1, hfB.2] with x h1x h2x
    by_cases hx : x ∈ ⋃ i, C.U i
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      rw [h1x i hi, (hin i B x hi).1]
    · rw [h2x hx, (hout B x hx).1]
  have hGB : Measurable fun x => G (B, x) := hG.comp measurable_prodMk_left
  refine locallyIntegrable_iff.2 fun k hk => ?_
  obtain ⟨R, hR⟩ := hk.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨n, hn⟩ := exists_nat_ge R
  refine IntegrableOn.mono_set ?_ (hR.trans (Metric.closedBall_subset_closedBall hn))
  refine Integrable.congr ?_ (ae_restrict_of_ae hfG.symm)
  have : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : ℂ) n)) :=
    isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  have h2 : Integrable (fun x => G (B, x) ^ 2) (volume.restrict (Metric.closedBall (0 : ℂ) n)) :=
    ⟨(hGB.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => sq_nonneg _)).2 (hB n)⟩
  refine ((integrable_const (1 : ℝ)).add h2).mono' hGB.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  change ‖G (B, x)‖ ≤ 1 + G (B, x) ^ 2
  rw [Real.norm_eq_abs]
  nlinarith [sq_nonneg (|G (B, x)| - 1), sq_abs (G (B, x))]

/-- A property of almost every point of the half plane holds at the chart of almost every point of a cell. -/
theorem ae_chart {q : ℝ} {V : Set ℂ} {W : Curve → Set ℂ} {ν : Measure Curve} (C : Cells q V W ν) (i : C.ι)
    (P : ℂ → Prop) (h : ∀ᵐ z ∂volume.restrict QuantumZipper.H, P z) :
    ∀ᵐ x ∂volume.restrict (C.U i), P (C.g i x) := by
  have hH : MeasurableSet QuantumZipper.H := (isOpen_lt continuous_const Complex.continuous_im).measurableSet
  rw [ae_restrict_iff' hH, ae_iff] at h
  rw [ae_restrict_iff' (C.isOpen i).measurableSet, ae_iff]
  refine measure_mono_null (t := C.f i '' {z | ¬ (z ∈ QuantumZipper.H → P z)}) (fun x hx => ?_) ?_
  · obtain ⟨hxU, hxP⟩ := Classical.not_imp.1 hx
    exact ⟨C.g i x, fun h' => hxP (h' ((C.hg i).image_eq ▸ mem_image_of_mem _ hxU)), C.fg i x hxU⟩
  · refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_ h
    exact ((C.hf i).diffOn.restrictScalars ℝ).mono fun z hz => (Classical.not_imp.1 hz).1

end IGBlueprint.Lib.N78_Mhd
