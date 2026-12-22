import IGBlueprint.Lib.N28_4FinMerge
import IGBlueprint.Lib.N28_4FinTrial
import IGBlueprint.Lib.N28_4FinContact

/-!
# Node 28.4: two plane rays of one angle merge almost surely

Every ray merges with the ray of a rational seed (`ae_merge_rational`), so a label is attached to
almost every seed; labels of close seeds agree with high probability, and the probability of merging
is invariant under translations and dilations. Hence it is one for all seeds (`ae_mrg`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal symmDiff

namespace IGBlueprint.Lib.N28_4Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin

/-- Labels of close points of the plane agree outside a set of small measure. -/
theorem tendsto_label {B : ℕ → Set ℂ} (hB : ∀ n, MeasurableSet (B n))
    (hc : ∀ᵐ z : ℂ, ∃ n, z ∈ B n) {v : ℕ → ℂ} (hv : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun j => volume (Metric.ball (0 : ℂ) 1 ∩ {z | ∀ n, ¬ (z ∈ B n ∧ z + v j ∈ B n)}))
      atTop (𝓝 0) := by
  set A := Metric.ball (0 : ℂ) 1 with hA
  have hAf : volume A ≠ ∞ := measure_ball_lt_top.ne
  let D : ℕ → Set ℂ := fun M => A \ ⋃ n < M, B n
  have hDm : ∀ M, NullMeasurableSet (D M) volume := fun M =>
    (Metric.isOpen_ball.measurableSet.diff
      (MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => hB n)).nullMeasurableSet
  have hDa : Antitone D := fun M N hMN z hz =>
    ⟨hz.1, fun h => hz.2 (by
      simp only [mem_iUnion] at h ⊢
      obtain ⟨n, hn, h⟩ := h
      exact ⟨n, hn.trans_le hMN, h⟩)⟩
  have hD0 : volume (⋂ M, D M) = 0 := by
    refine measure_mono_null (fun z hz => ?_) (ae_iff.1 hc)
    rintro ⟨n, hn⟩
    refine ((mem_iInter.1 hz) (n + 1)).2 ?_
    simp only [mem_iUnion]
    exact ⟨n, Nat.lt_succ_self n, hn⟩
  have hDt : Tendsto (fun M => volume (D M)) atTop (𝓝 0) := by
    rw [← hD0]
    exact tendsto_measure_iInter_atTop hDm hDa ⟨0, ne_top_of_le_ne_top hAf (measure_mono sdiff_subset)⟩
  let S : ℕ → Set ℂ := fun n => B n ∩ Metric.ball 0 2
  have hS : ∀ n, Tendsto (fun j => volume (((fun z => z + v j) ⁻¹' S n) ∆ S n)) atTop (𝓝 0) := by
    intro n
    let f : ℕ → C(ℂ, ℂ) := fun j => ⟨fun z => z + v j, by fun_prop⟩
    have hf : Tendsto f atTop (𝓝 (ContinuousMap.id ℂ)) := by
      have h1 : Continuous fun w : ℂ => (⟨fun z => z + w, by fun_prop⟩ : C(ℂ, ℂ)) := by
        refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
        exact continuous_snd.add continuous_fst
      have h2 := (h1.tendsto 0).comp hv
      have h4 : (⟨fun z => z + 0, by fun_prop⟩ : C(ℂ, ℂ)) = ContinuousMap.id ℂ := by
        ext z; simp
      rw [h4] at h2
      exact h2
    have h3 := tendsto_measure_symmDiff_preimage_nhds_zero (μ := (volume : Measure ℂ)) (ν := volume)
      hf (Eventually.of_forall fun j => measurePreserving_add_right volume (v j))
      (MeasurePreserving.id volume)
      ((hB n).inter Metric.isOpen_ball.measurableSet).nullMeasurableSet
      (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono (inter_subset_right (s := B n)
        (t := Metric.ball (0 : ℂ) 2))))
    exact h3
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨M, hM⟩ := ((ENNReal.tendsto_nhds_zero.1 hDt) _ hε2).exists
  have hsum : Tendsto (fun j => ∑ n ∈ Finset.range M,
      volume (((fun z => z + v j) ⁻¹' S n) ∆ S n)) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.range M) fun n _ => hS n
    simpa using this
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 hsum) _ hε2] with j hj
  have hsub : A ∩ {z | ∀ n, ¬ (z ∈ B n ∧ z + v j ∈ B n)} ⊆
      D M ∪ ⋃ n ∈ Finset.range M, ((fun z => z + v j) ⁻¹' S n) ∆ S n := by
    rintro z ⟨hz, hz'⟩
    by_cases h : ∃ n < M, z ∈ B n
    · obtain ⟨n, hn, hzn⟩ := h
      refine Or.inr (mem_iUnion₂.2 ⟨n, Finset.mem_range.2 hn, Or.inr ⟨⟨hzn, ?_⟩, fun h => ?_⟩⟩)
      · exact Metric.ball_subset_ball (by norm_num) hz
      · exact hz' n ⟨hzn, h.1⟩
    · refine Or.inl ⟨hz, fun h' => h ?_⟩
      simp only [mem_iUnion] at h'
      obtain ⟨n, hn, h'⟩ := h'
      exact ⟨n, hn, h'⟩
  calc volume _ ≤ volume (D M) + ∑ n ∈ Finset.range M, _ :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add_right (measure_biUnion_finset_le _ _) _))
    _ ≤ ε / 2 + ε / 2 := add_le_add hM hj
    _ = ε := ENNReal.add_halves ε

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay}

theorem measurableSet_mg_sec (hF : PlaneVersion (sd k) F) (θ : ℝ) (z w : ℂ) :
    MeasurableSet {h | ((z, w), h) ∈ mg F θ} :=
  measurable_prodMk_left (measurableSet_mg hF.1 θ)

theorem measurableSet_mg_sec' (hF : PlaneVersion (sd k) F) (θ : ℝ) (z w : ℂ) :
    MeasurableSet {h | ((z, w), h) ∉ mg F θ} := (measurableSet_mg_sec hF θ z w).compl

theorem mg_move (hk : flowing k) (hF : PlaneVersion (sd k) F) (θ : ℝ) (z u : ℂ) :
    plaw (sd k) {h | ((z, u + z), h) ∉ mg F θ} = plaw (sd k) {h | ((0, u), h) ∉ mg F θ} := by
  have hm : Measurable fun h : PlaneField => (nf (sd k).r z 0 h).rep :=
    (N21_2.measurable_rep (N21_2.seed_r_pos (good hk))).comp (measurable_nf _ _ _)
  have hp : MeasurePreserving (fun h : PlaneField => (nf (sd k).r z 0 h).rep) (plaw (sd k))
      (plaw (sd k)) := ⟨hm, law_rep_nf (good hk) z 0⟩
  rw [← hp.measure_preimage (measurableSet_mg_sec' hF θ 0 u).nullMeasurableSet]
  refine measure_congr ?_
  filter_upwards [ae_mg hk hF θ z (u + z), hp.quasiMeasurePreserving.ae (ae_mg hk hF θ 0 u)]
    with h h1 h2
  refine propext (not_congr ?_)
  refine h1.trans (Iff.trans ?_ h2.symm)
  have e1 : (fun w => w + z) ∘ ln F θ 0 (nf (sd k).r z 0 h).rep = ln F θ z h :=
    funext fun r => (ln_move hk θ z 0 h r).trans (by rw [zero_add])
  have e2 : (fun w => w + z) ∘ ln F θ u (nf (sd k).r z 0 h).rep = ln F θ (u + z) h :=
    funext fun r => ln_move hk θ z u h r
  rw [← e1, ← e2]
  exact mrg_map (add_left_injective z)

theorem mg_dil (hk : flowing k) (hF : PlaneVersion (sd k) F) (θ d : ℝ) (z w : ℂ) :
    plaw (sd k) {h | ((Real.exp d * z, Real.exp d * w), h) ∉ mg F θ} =
      plaw (sd k) {h | ((z, w), h) ∉ mg F θ} := by
  have hp := dilP_law hk d
  rw [← hp.measure_preimage (measurableSet_mg_sec' hF θ z w).nullMeasurableSet]
  refine measure_congr ?_
  filter_upwards [ae_mg hk hF θ (Real.exp d * z) (Real.exp d * w),
    hp.quasiMeasurePreserving.ae (ae_mg hk hF θ z w), ln_dil hk hF θ d z, ln_dil hk hF θ d w]
    with h h1 h2 h3 h4
  refine propext (not_congr ?_)
  refine h1.trans (Iff.trans ?_ h2.symm)
  have e1 : (fun u => (Real.exp d : ℂ) * u) ∘ ln F θ z (dilP k d h) =
      fun t => ln F θ (Real.exp d * z) h (t + d) := funext h3
  have e2 : (fun u => (Real.exp d : ℂ) * u) ∘ ln F θ w (dilP k d h) =
      fun t => ln F θ (Real.exp d * w) h (t + d) := funext h4
  rw [← mrg_map (x := ln F θ z (dilP k d h)) (f := fun u => (Real.exp d : ℂ) * u)
    (mul_right_injective₀ (exp_ne d)), e1, e2]
  exact (mrg_shift d).symm

/-- **Any two rays of one angle merge almost surely.** -/
theorem ae_mrg (h1 : Frozen27_1) (h27 : Frozen27_5) (h28 : Frozen28_2) (hk : flowing k)
    (hG : PlaneGraph (sd k)) (hF : PlaneVersion (sd k) F) (θ : ℝ) (z w : ℂ) :
    ∀ᵐ h ∂plaw (sd k), Mrg (ln F θ z h) (ln F θ w h) := by
  have hprob := isProb_plaw (good hk)
  -- labels
  let B : ℕ → Set (ℂ × PlaneField) := fun n => {p | ((p.1, qs n), p.2) ∈ mg F θ}
  have hB : ∀ n, MeasurableSet (B n) := fun n =>
    ((measurable_fst.prodMk measurable_const).prodMk measurable_snd) (measurableSet_mg hF.1 θ)
  have hlab : ∀ u : ℂ, ∀ᵐ h ∂plaw (sd k), ∃ n, (u, h) ∈ B n := fun u => by
    filter_upwards [ae_merge_rational h1 h27 hk hF θ u,
      ae_all_iff.2 fun n => ae_contact h27 h28 hk hG hF θ u (qs n),
      ae_all_iff.2 fun n => ae_mg hk hF θ u (qs n), ae_ray hk hF θ u,
      ae_all_iff.2 fun n => ae_ray hk hF θ (qs n)] with h ⟨n, s, t, hst⟩ h3 h4 h5 h6
    exact ⟨n, (h4 n).2 ⟨s, t, mat_of_rule (h5.ridge u) ((h6 n).ridge (qs n))
      (fun a b hab => (h3 n a b hab).1) hst⟩⟩
  have hlab' : ∀ᵐ h ∂plaw (sd k), ∀ᵐ u : ℂ, ∃ n, (u, h) ∈ B n := by
    have hm : MeasurableSet {p : ℂ × PlaneField | ∃ n, (p.1, p.2) ∈ B n} := by
      have : {p : ℂ × PlaneField | ∃ n, (p.1, p.2) ∈ B n} = ⋃ n, B n := by
        ext p; simp
      rw [this]; exact MeasurableSet.iUnion hB
    exact (Measure.ae_ae_comm (μ := (volume : Measure ℂ)) (ν := plaw (sd k)) hm).1
      (ae_of_all _ hlab)
  -- a disjointed family is not needed: one common label suffices
  set u := w - z with hu
  let v : ℕ → ℂ := fun j => Real.exp (-(j : ℝ)) * u
  have hv : Tendsto v atTop (𝓝 0) := by
    have h2 : Tendsto (fun j : ℕ => Real.exp (-(j : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
    have h3 := ((Complex.continuous_ofReal.tendsto 0).comp h2).mul_const u
    rw [Complex.ofReal_zero, zero_mul] at h3
    exact h3
  set β := plaw (sd k) {h | ((0, u), h) ∉ mg F θ} with hβ
  have hscale : ∀ j, plaw (sd k) {h | ((0, v j), h) ∉ mg F θ} = β := fun j => by
    have := mg_dil hk hF θ (-(j : ℝ)) 0 u
    rwa [mul_zero] at this
  let ν : Measure ℂ := volume.restrict (Metric.ball 0 1)
  have hνf : IsFiniteMeasure ν := ⟨by
    show volume.restrict _ univ < ∞
    rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  let E : ℕ → Set (ℂ × PlaneField) := fun j => {p | ∀ n, ¬ (p ∈ B n ∧ (p.1 + v j, p.2) ∈ B n)}
  have hE : ∀ j, MeasurableSet (E j) := fun j => by
    have : E j = ⋂ n, (B n ∩ (fun p : ℂ × PlaneField => (p.1 + v j, p.2)) ⁻¹' B n)ᶜ := by
      ext p; simp only [E, mem_iInter, mem_compl_iff]; rfl
    rw [this]
    exact MeasurableSet.iInter fun n => ((hB n).inter
      (((measurable_fst.add_const _).prodMk measurable_snd) (hB n))).compl
  -- the first order of integration
  have hlow : ∀ j, ν univ * β ≤ (ν.prod (plaw (sd k))) (E j) := fun j => by
    rw [Measure.prod_apply (hE j), mul_comm, ← lintegral_const]
    refine lintegral_mono fun y => ?_
    rw [← hscale j, ← mg_move hk hF θ y (v j)]
    refine measure_mono_ae ?_
    filter_upwards [ae_mg hk hF θ y (v j + y), ae_all_iff.2 fun n => ae_mg hk hF θ y (qs n),
      ae_all_iff.2 fun n => ae_mg hk hF θ (v j + y) (qs n)] with h h3 h4 h5 h6
    refine fun n hn => h6 (h3.2 ?_)
    have h7 : ((v j + y, qs n), h) ∈ mg F θ := by
      have := hn.2
      show ((v j + y, qs n), h) ∈ mg F θ
      rw [add_comm]; exact this
    exact ((h4 n).1 hn.1).trans ((h5 n).1 h7).symm
  -- the second order
  have hlim : Tendsto (fun j => (ν.prod (plaw (sd k))) (E j)) atTop (𝓝 0) := by
    have h2 : ∀ j, (ν.prod (plaw (sd k))) (E j) =
        ∫⁻ h, ν ((fun y => (y, h)) ⁻¹' E j) ∂plaw (sd k) := fun j =>
      Measure.prod_apply_symm (hE j)
    simp_rw [h2]
    have h3 : (0 : ℝ≥0∞) = ∫⁻ _, 0 ∂plaw (sd k) := by rw [lintegral_zero]
    rw [h3]
    refine tendsto_lintegral_of_dominated_convergence (fun _ => ν univ)
      (fun j => measurable_measure_prodMk_right (hE j)) (fun j => ae_of_all _ fun h =>
        measure_mono (subset_univ _)) ?_ ?_
    · rw [lintegral_const]
      exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
    · filter_upwards [hlab'] with h h4
      have h5 := tendsto_label (B := fun n => (fun y => (y, h)) ⁻¹' B n)
        (fun n => measurable_prodMk_right (hB n)) h4 hv
      refine h5.congr fun j => ?_
      show _ = volume.restrict _ _
      rw [Measure.restrict_apply (measurable_prodMk_right (hE j)), inter_comm]
      rfl
  have hzero : ν univ * β = 0 :=
    le_antisymm (ge_of_tendsto' hlim hlow) zero_le
  have hβ0 : β = 0 := by
    rcases mul_eq_zero.1 hzero with h2 | h2
    · refine absurd h2 ?_
      show volume.restrict (Metric.ball (0 : ℂ) 1) univ ≠ 0
      rw [Measure.restrict_apply_univ]
      exact (Metric.measure_ball_pos _ _ one_pos).ne'
    · exact h2
  have h2 : plaw (sd k) {h | ((z, w), h) ∉ mg F θ} = 0 := by
    have := mg_move hk hF θ z u
    rw [hu, sub_add_cancel] at this
    rw [this]; exact hβ0
  filter_upwards [ae_iff.2 h2, ae_mg hk hF θ z w] with h h3 h4 using h4.1 h3

end IGBlueprint.Lib.N28_4Fin
