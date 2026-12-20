import IGBlueprint.Lib.N21_1PairEntranceCauchy

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

/-- The positive-width entrance approximations converge uniformly almost
surely on the original finite horizon. The limit has a continuous
adapted version with the prescribed double-corner initial state. -/
theorem exists_entrance_limit {Ω : Type} {ι : Type*} [Fintype ι] [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {q μ l r : ℝ} (hq : 0 < q) (hl : -2 < l) (hr : -2 < r)
    {R : ℝ → ℝ} (dr : MarkedPairDrifts ι) (hR : LipschitzWith 51 R) (hRb : ∀ x, |R x| ≤ 5)
    (hRp : ∀ x > 0, 1/x ≤ 2/x+R x)
    {z : ℝ × (ι → ℝ)} (U : ∀ n : ℕ, IterPaths F (fun _ => entranceStart z n))
    (hnull : ∀ S : Set Ω, MeasurableSet S → P S=0 → MeasurableSet[F 0] S)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredBrownianReal F B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hB₀ : ∀ ω, B 0 ω=0)
    (T : ℝ≥0)
    (hU : ∀ n, ∀ᵐ ω ∂P, MarkedPairPath q μ l r R dr (B · ω) ((U n).1 · ω) T) :
    ∃ V : IterPaths F (fun _ => (0,(0,z))), ∀ᵐ ω ∂P,
      ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ t ≤ T, ‖(U n).1 t ω - V.1 t ω‖ < ε := by
  let K := Icc (0:ℝ≥0) T
  letI : CompactSpace K := isCompact_iff_compactSpace.1 isCompact_Icc
  let clip (t : ℝ≥0) : K := ⟨min t T,zero_le,min_le_right _ _⟩
  have hclip : Continuous clip := (continuous_id.min continuous_const).subtype_mk _
  have hclipS : Function.Surjective clip := fun t => ⟨t.val,Subtype.ext (min_eq_left t.2.2)⟩
  let d (v : ℚ) : K := clip (v:ℝ).toNNReal
  have hd₀ : DenseRange (fun v : ℚ => (v:ℝ).toNNReal) :=
    (show Function.Surjective Real.toNNReal from fun u => ⟨u,Real.toNNReal_coe⟩).denseRange.comp
      Rat.denseRange_cast continuous_real_toNNReal
  have hd : DenseRange d := hclipS.denseRange.comp hd₀ hclip
  let f (n : ℕ) (ω : Ω) : C(K,MarkedPairState ι) :=
    ⟨fun t => (U n).1 t.val ω,((U n).2.2.1 ω).comp continuous_subtype_val⟩
  have hc (v : ℚ) : ∀ᵐ ω ∂P, CauchySeq (fun n => f n ω (d v)) :=
    entrance_state_cauchy hq hl hr dr hR hRb hRp U hnull hB hBc hB₀ (d v).2.2 hU
  have hC : ∀ᵐ ω ∂P, CauchySeq (fun n => f n ω) := by
    filter_upwards [ae_all_iff.2 hc,ae_all_iff.2 hU] with ω hω hpaths
    apply continuousMap_cauchy_of_dense hd _ hω
    intro ε hε
    obtain ⟨δ,hδ,hmod⟩ := marked_path_common_modulus hq hl hr dr hR.continuous hRb (hBc ω) T ε hε
    refine ⟨δ,hδ,fun n s t hst => hmod ((U n).2.2.1 ω) (hpaths n) s.val t.val s.2.2 t.2.2 hst⟩
  let E := (toMeasurable P {ω | ¬ CauchySeq (fun n => f n ω)})ᶜ
  have hEm : MeasurableSet E := (measurableSet_toMeasurable _ _).compl
  have hEa : ∀ᵐ ω ∂P, ω ∈ E := by
    rw [ae_iff,show {ω | ω ∉ E}=toMeasurable P {ω | ¬ CauchySeq (fun n => f n ω)} from by ext ω; simp [E],
      measure_toMeasurable]
    exact ae_iff.1 hC
  have hE0 : MeasurableSet[F 0] E := by
    simpa only [compl_compl] using (hnull Eᶜ hEm.compl (ae_iff.1 hEa)).compl
  have hEg (ω : Ω) (hω : ω ∈ E) : CauchySeq (fun n => f n ω) := by
    by_contra h
    exact hω (subset_toMeasurable P _ h)
  let z₀ : MarkedPairState ι := (0,(0,z))
  let L (ω : Ω) : C(K,MarkedPairState ι) :=
    if h : ω ∈ E then Classical.choose (cauchySeq_tendsto_of_complete (hEg ω h))
    else ContinuousMap.const K z₀
  have hL (ω : Ω) (hω : ω ∈ E) : Tendsto (fun n => f n ω) atTop (𝓝 (L ω)) := by
    simp only [L,dif_pos hω]
    exact Classical.choose_spec (cauchySeq_tendsto_of_complete (hEg ω hω))
  let V (t : ℝ≥0) (ω : Ω) := L ω (clip t)
  have hVc (ω : Ω) : Continuous (V · ω) := (L ω).continuous.comp hclip
  have hVmeas (t : ℝ≥0) : Measurable[F t] (V t) := by
    letI : MeasurableSpace Ω := F t
    let G (n : ℕ) (ω : Ω) := if ω ∈ E then (U n).1 (min t T) ω else z₀
    have hG (n : ℕ) : Measurable (G n) := Measurable.ite (F.mono zero_le _ hE0)
      (((U n).2.1 (min t T)).mono (F.mono (min_le_left _ _)) le_rfl) measurable_const
    apply measurable_of_tendsto_metrizable hG
    apply tendsto_pi_nhds.2
    intro ω
    by_cases hω : ω ∈ E
    · have he := (continuous_eval_const (clip t)).continuousAt.tendsto.comp (hL ω hω)
      change Tendsto (fun n => (U n).1 (min t T) ω) atTop (𝓝 (V t ω)) at he
      simpa only [G,hω,if_true] using he
    · simp only [G,hω,if_false,V,L,dif_neg,ContinuousMap.const_apply]
      exact tendsto_const_nhds
  have hz : Tendsto (fun n => entranceStart z n) atTop (𝓝 z₀) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)<1)
    exact h.prodMk_nhds (h.prodMk_nhds tendsto_const_nhds)
  have hV0 (ω : Ω) : V 0 ω=z₀ := by
    by_cases hω : ω ∈ E
    · have he := (continuous_eval_const (clip 0)).continuousAt.tendsto.comp (hL ω hω)
      have heU : (fun n => (U n).1 0 ω)=fun n => entranceStart z n :=
        funext fun n => (U n).2.2.2 ω
      have he' : Tendsto (fun n => entranceStart z n) atTop (𝓝 (V 0 ω)) := by
        rw [← heU]
        change Tendsto (fun n => (U n).1 (min 0 T) ω) atTop (𝓝 (V 0 ω)) at he
        simpa only [zero_min] using he
      exact tendsto_nhds_unique he' hz
    · simp [V,L,hω]
  refine ⟨⟨V,hVmeas,hVc,hV0⟩,?_⟩
  filter_upwards [hEa] with ω hω ε hε
  have hev := (Metric.tendsto_nhds.1 (hL ω hω) ε hε)
  filter_upwards [hev] with n hn t ht
  have hh := (ContinuousMap.dist_apply_le_dist (f := f n ω) (g := L ω) (clip t)).trans_lt hn
  simpa only [dist_eq_norm,clip,f,V,min_eq_left ht,ContinuousMap.coe_mk] using hh

end IGBlueprint.Lib.N21_1Pair
