import IGBlueprint.Lib.N61_4FinDefs
import InteractingSLE.Foundations.Brownian.Harmonic

/-!
# Node 61.4: a nonnegative harmonic function does not blow up along planar Brownian motion

`ae_not_blow`: for a planar Brownian motion with any initial law, almost surely there is no time before which the path stays in the
open set `D` and at which the nonnegative harmonic function `v` of `D` tends to infinity along the path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N61_4Fin

/-- The function `v` tends to infinity along the path at the end of a stay in `D`. -/
def Blow (D : Set ℂ) (v : ℂ → ℝ) (γ : ℝ≥0 → ℂ) : Prop :=
  ∃ t > 0, (∀ s < t, γ s ∈ D) ∧ Tendsto (fun s => v (γ s)) (𝓝[<] t) atTop

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {Z : ℝ≥0 → Ω → ℂ} {D U : Set ℂ}
  {v : ℂ → ℝ} {m l : ℝ}

/-- The part of `U` below the level `l`. -/
def below (U : Set ℂ) (v : ℂ → ℝ) (l : ℝ) : Set ℂ := U ∩ {w | v w < l}

theorem below_open (hU : IsOpen U) (hUD : closure U ⊆ D) (hv : InnerProductSpace.HarmonicOnNhd v D) (l : ℝ) :
    IsOpen (below U v l) :=
  (hv.continuousOn.mono (subset_closure.trans hUD)).isOpen_inter_preimage hU isOpen_Iio

/-- The exit time from `below`, cut at `T`. -/
def stopAt (U : Set ℂ) (v : ℂ → ℝ) (l : ℝ) (Z : ℝ≥0 → Ω → ℂ) (T : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  (min (exitTime (below U v l) (Z · ω)) T).toNNReal

theorem stopAt_mem (hZ : IsPlanarBrownian 𝓕 Z P) {ω : Ω} (h0 : Z 0 ω ∈ below U v l) (T : ℝ≥0) :
    (∀ r < stopAt U v l Z T ω, Z r ω ∈ below U v l) ∧ Z (stopAt U v l Z T ω) ω ∈ closure (below U v l) := by
  have hle : min (exitTime (below U v l) (Z · ω)) (T : ℝ≥0∞) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _)
  have h1 : ∀ r < stopAt U v l Z T ω, Z r ω ∈ below U v l := fun r hr => by
    refine mem_of_lt_exitTime (γ := (Z · ω)) (lt_of_lt_of_le ?_ (min_le_left _ (T : ℝ≥0∞)))
    rw [← ENNReal.coe_toNNReal hle]
    exact_mod_cast hr
  refine ⟨h1, ?_⟩
  rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ stopAt U v l Z T ω) with h2 | h2
  · rw [← h2]; exact subset_closure h0
  · have : (𝓝[<] (stopAt U v l Z T ω)).NeBot := by
      rw [← nhdsWithin_Ioo_eq_nhdsLT h2]
      exact mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioo h2.ne]; exact right_mem_Icc.2 h2.le)
    refine mem_closure_of_tendsto (((hZ.continuous ω).tendsto (stopAt U v l Z T ω)).mono_left nhdsWithin_le_nhds) (b := 𝓝[<] (stopAt U v l Z T ω)) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr using h1 r hr

/-- **The maximal inequality.** -/
theorem level_le (hZ : IsPlanarBrownian 𝓕 Z P) (hv : InnerProductSpace.HarmonicOnNhd v D) (hv0 : ∀ w ∈ D, 0 ≤ v w)
    (hU : IsOpen U) (hUc : IsCompact (closure U)) (hUD : closure U ⊆ D) (hm : ∀ ω, Z 0 ω ∈ U ∧ v (Z 0 ω) ≤ m) (hl0 : 0 < l)
    (hml : m < l) (T : ℝ≥0) : P {ω | l ≤ v (Z (stopAt U v l Z T ω) ω)} ≤ ENNReal.ofReal (m / l) := by
  have hP := hZ.isProbabilityMeasure
  obtain ⟨F, hF, hFc, hFv, hFg⟩ := exists_cutoff_harmonic hUc (hv.mono hUD)
  obtain ⟨C, B, hD, hB⟩ := exists_bounds_of_hasCompactSupport hF hFc
  have hV := below_open hU hUD hv l
  have h0 : ∀ ω, Z 0 ω ∈ below U v l := fun ω => ⟨(hm ω).1, (hm ω).2.trans_lt hml⟩
  have hsub : closure (below U v l) ⊆ closure U := closure_mono inter_subset_left
  have hst := isStoppingTime_exitTime hZ.measurable hZ.continuous hV
  have h1 := hZ.integral_dynkin_stopped hF hD hB hst T
  have h2 : ∀ ω, (∫ r in (0 : ℝ)..((min (exitTime (below U v l) (Z · ω)) (T : ℝ≥0∞)).toNNReal : ℝ), planarGen F (Z r.toNNReal ω)) = 0 := by
    intro ω
    refine intervalIntegral.integral_zero_ae ((Measure.ae_ne volume (stopAt U v l Z T ω : ℝ)).mono fun r hr1 hr => ?_)
    rw [uIoc_of_le (NNReal.coe_nonneg _)] at hr
    refine hFg _ (subset_closure ((stopAt_mem hZ (h0 ω) T).1 _ ?_).1)
    rw [Real.toNNReal_lt_iff_lt_coe hr.1.le]
    exact lt_of_le_of_ne hr.2 hr1
  simp only [h2, integral_zero, add_zero] at h1
  set Y : Ω → ℝ := fun ω => F (Z (stopAt U v l Z T ω) ω) with hY
  have hYv : ∀ ω, Y ω = v (Z (stopAt U v l Z T ω) ω) := fun ω => hFv _ (hsub (stopAt_mem hZ (h0 ω) T).2)
  have hY0 : ∀ ω, 0 ≤ Y ω := fun ω => by rw [hYv]; exact hv0 _ (hUD (hsub (stopAt_mem hZ (h0 ω) T).2))
  have hσm : Measurable (stopAt U v l Z T) := ((hst.min_const T).measurable').ennreal_toNNReal
  have hYm : Measurable Y := hF.continuous.measurable.comp (hZ.measurable_comp_time hσm)
  have hYi : Integrable Y P := Integrable.of_bound hYm.aestronglyMeasurable B
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hB _)
  have h3 : ∫ ω, Y ω ∂P ≤ m := by
    change ∫ ω, Y ω ∂P = _ at h1
    rw [h1]
    calc ∫ ω, F (Z 0 ω) ∂P ≤ ∫ _, m ∂P := by
          refine integral_mono (Integrable.of_bound (hF.continuous.measurable.comp (hZ.measurable' 0)).aestronglyMeasurable B
            (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hB _)) (integrable_const _) fun ω => ?_
          show F (Z 0 ω) ≤ m
          rw [hFv _ (subset_closure (hm ω).1)]; exact (hm ω).2
      _ = m := by simp
  have h4 := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hY0) hYi l
  have h5 : {ω | l ≤ v (Z (stopAt U v l Z T ω) ω)} = {ω | l ≤ Y ω} := by ext ω; simp only [mem_ofPred_eq, hYv]
  rw [h5, ← ofReal_measureReal (measure_ne_top _ _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ hl0]; linarith

/-- **No blow-up**, from an initial value in a compact set. -/
theorem ae_not_blow_of (hZ : IsPlanarBrownian 𝓕 Z P) (hD : IsOpen D) (hv : InnerProductSpace.HarmonicOnNhd v D)
    (hv0 : ∀ w ∈ D, 0 ≤ v w) {K : Set ℂ} (hK : IsCompact K) (hKD : K ⊆ D) (h0 : ∀ ω, Z 0 ω ∈ K) :
    ∀ᵐ ω ∂P, ¬ Blow D v (Z · ω) := by
  have : LocallyCompactSpace D := hD.locallyCompactSpace
  let E : CompactExhaustion D := default
  obtain ⟨m, hm⟩ : ∃ m, ∀ w ∈ K, v w ≤ m := by
    obtain ⟨m, hm⟩ := (hK.image_of_continuousOn (hv.continuousOn.mono hKD)).bddAbove
    exact ⟨m, fun w hw => hm ⟨w, hw, rfl⟩⟩
  have hU : ∀ n, IsOpen (((↑) : D → ℂ) '' interior (E n)) := fun n => hD.isOpenMap_subtype_val _ isOpen_interior
  have hEc : ∀ n, IsCompact (((↑) : D → ℂ) '' E n) := fun n => (E.isCompact n).image continuous_subtype_val
  have hcl : ∀ n, closure (((↑) : D → ℂ) '' interior (E n)) ⊆ ((↑) : D → ℂ) '' E n := fun n =>
    closure_minimal (image_mono interior_subset) (hEc n).isClosed
  have hUD : ∀ n, closure (((↑) : D → ℂ) '' interior (E n)) ⊆ D := fun n => (hcl n).trans (by rintro _ ⟨w, -, rfl⟩; exact w.2)
  have hex : ∀ L : Set ℂ, IsCompact L → L ⊆ D → ∃ N, ∀ n ≥ N, L ⊆ ((↑) : D → ℂ) '' interior (E n) := fun L hL hLD => by
    have h1 : IsCompact (((↑) : D → ℂ) ⁻¹' L) := by
      refine Topology.IsInducing.subtypeVal.isCompact_iff.2 ?_
      rwa [Subtype.image_preimage_coe, inter_eq_right.2 hLD]
    obtain ⟨N, hN⟩ := E.exists_superset_of_isCompact h1
    exact ⟨N + 1, fun n hn w hw => ⟨⟨w, hLD hw⟩, interior_mono (E.subset hn) (E.subset_interior_succ N (hN hw)), rfl⟩⟩
  obtain ⟨N₀, hN₀⟩ := hex K hK hKD
  -- the bound for one level and one horizon
  have key : ∀ (T : ℕ) (l : ℝ), 0 < l → m < l →
      P {ω | ∃ t > 0, t ≤ (T : ℝ≥0) ∧ (∀ s < t, Z s ω ∈ D) ∧ Tendsto (fun s => v (Z s ω)) (𝓝[<] t) atTop} ≤
        ENNReal.ofReal (m / l) := by
    intro T l hl0 hml
    set G : ℕ → Set Ω := fun n => {ω | l ≤ v (Z (stopAt (((↑) : D → ℂ) '' interior (E n)) v l Z T ω) ω)} with hG
    have hGle : ∀ n ≥ N₀, P (G n) ≤ ENNReal.ofReal (m / l) := fun n hn =>
      level_le hZ hv hv0 (hU n) ((hEc n).of_isClosed_subset isClosed_closure (hcl n)) (hUD n)
        (fun ω => ⟨hN₀ n hn (h0 ω), hm _ (h0 ω)⟩) hl0 hml T
    have hmono : Monotone fun N => ⋂ n ≥ N, G n := fun a b hab => biInter_mono (fun n hn => hab.trans hn) fun _ _ => Subset.rfl
    calc _ ≤ P (⋃ N, ⋂ n ≥ N, G n) := measure_mono ?_
      _ = ⨆ N, P (⋂ n ≥ N, G n) := hmono.measure_iUnion
      _ ≤ _ := iSup_le fun N => (measure_mono (biInter_subset_of_mem (show max N N₀ ≥ N from le_max_left _ _))).trans
          (hGle _ (le_max_right _ _))
    rintro ω ⟨t, ht, htT, h1, h2⟩
    have hne : (𝓝[<] t).NeBot := by
      rw [← nhdsWithin_Ioo_eq_nhdsLT ht]
      exact mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioo ht.ne]; exact right_mem_Icc.2 ht.le)
    obtain ⟨s, hs1, hs2⟩ := ((h2.eventually (eventually_ge_atTop l)).and self_mem_nhdsWithin).exists
    have hst : s < t := hs2
    obtain ⟨N, hN⟩ := hex ((Z · ω) '' Icc 0 s) (isCompact_Icc.image (hZ.continuous ω))
      (by rintro _ ⟨r, hr, rfl⟩; exact h1 r (hr.2.trans_lt hst))
    refine mem_iUnion.2 ⟨max N N₀, mem_iInter₂.2 fun n hn => ?_⟩
    set V := below (((↑) : D → ℂ) '' interior (E n)) v l with hV
    have hVo : IsOpen V := below_open (hU n) (hUD n) hv l
    have h3 : exitTime V (Z · ω) ≤ s := exitTime_le_of_not_mem fun h => absurd h.2 (not_lt.2 hs1)
    have h4 : exitTime V (Z · ω) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top h3
    have h5 : min (exitTime V (Z · ω)) ((T : ℝ≥0) : ℝ≥0∞) = exitTime V (Z · ω) :=
      min_eq_left (h3.trans (ENNReal.coe_le_coe.2 (hst.le.trans htT)))
    have h6 : Z (exitTime V (Z · ω)).toNNReal ω ∉ V := exitPoint_not_mem hVo (hZ.continuous ω) h4
    show l ≤ v (Z (min (exitTime V (Z · ω)) ((T : ℝ≥0) : ℝ≥0∞)).toNNReal ω)
    rw [h5]
    by_contra h7
    refine h6 ⟨hN n ((le_max_left _ _).trans hn) ⟨_, ⟨bot_le, ?_⟩, rfl⟩, not_le.1 h7⟩
    rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal h4]; exact h3
  -- all levels and all horizons
  have h7 : ∀ T : ℕ, P {ω | ∃ t > 0, t ≤ (T : ℝ≥0) ∧ (∀ s < t, Z s ω ∈ D) ∧ Tendsto (fun s => v (Z s ω)) (𝓝[<] t) atTop} = 0 := by
    intro T
    have h8 : Tendsto (fun l : ℝ => ENNReal.ofReal (m / l)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_const_nhds.div_atTop tendsto_id)
    refine le_antisymm (ge_of_tendsto h8 ?_) bot_le
    filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop m] with l hl hml using key T l hl hml
  have h9 := ae_all_iff.2 fun T : ℕ => (measure_eq_zero_iff_ae_notMem.1 (h7 T))
  filter_upwards [h9] with ω hω
  rintro ⟨t, ht, h1, h2⟩
  obtain ⟨T, hT⟩ := exists_nat_ge t
  exact hω T ⟨t, ht, hT, h1, h2⟩

/-- **No blow-up.** -/
theorem ae_not_blow (hZ : IsPlanarBrownian 𝓕 Z P) (hD : IsOpen D) (hv : InnerProductSpace.HarmonicOnNhd v D)
    (hv0 : ∀ w ∈ D, 0 ≤ v w) : ∀ᵐ ω ∂P, ¬ Blow D v (Z · ω) := by
  have : LocallyCompactSpace D := hD.locallyCompactSpace
  let E : CompactExhaustion D := default
  have h1 : ∀ (n : ℕ), ∀ᵐ ω ∂P, Z 0 ω ∈ ((↑) : D → ℂ) '' E n → ¬ Blow D v (Z · ω) := fun n => by
    rcases (((↑) : D → ℂ) '' E n).eq_empty_or_nonempty with he | ⟨z₀, hz₀⟩
    · exact ae_of_all _ fun ω h => by rw [he] at h; exact h.elim
    set K := ((↑) : D → ℂ) '' E n with hK
    have hKc : IsCompact K := (E.isCompact n).image continuous_subtype_val
    set W : ℝ≥0 → Ω → ℂ := fun t ω => (if Z 0 ω ∈ K then Z 0 ω else z₀) + (Z t ω - Z 0 ω) with hW
    have hWZ : IsPlanarBrownian 𝓕 W P := by
      have hinc : ∀ s t, (fun ω => W t ω - W s ω) = fun ω => Z t ω - Z s ω := fun s t => by
        funext ω; simp only [hW]; ring
      refine ⟨fun t => ?_, fun ω => continuous_const.add ((hZ.continuous ω).sub continuous_const), fun s t hst => ?_, fun s t hst => ?_⟩
      · have h2 : Measurable[𝓕 t] (Z 0) := (hZ.measurable 0).mono (𝓕.mono bot_le) le_rfl
        exact (Measurable.ite (h2 hKc.measurableSet) h2 measurable_const).add ((hZ.measurable t).sub h2)
      · rw [hinc]; exact hZ.indep s t hst
      · rw [hinc]; exact hZ.map_sub s t hst
    have h2 := ae_not_blow_of hWZ hD hv hv0 hKc (by rintro _ ⟨w, -, rfl⟩; exact w.2) fun ω => by
      show (if Z 0 ω ∈ K then Z 0 ω else z₀) + (Z 0 ω - Z 0 ω) ∈ K
      rw [sub_self, add_zero]; split_ifs with h; exacts [h, hz₀]
    filter_upwards [h2] with ω hω h3
    have h4 : (fun t => W t ω) = fun t => Z t ω := by
      funext t; simp only [hW, ite_eq_left h3]; ring
    rwa [h4] at hω
  filter_upwards [ae_all_iff.2 h1] with ω hω h2
  obtain ⟨t, ht, h3, h4⟩ := h2
  have h5 : Z 0 ω ∈ D := h3 0 ht
  obtain ⟨n, hn⟩ := E.exists_mem ⟨_, h5⟩
  exact hω n ⟨_, hn, rfl⟩ ⟨t, ht, h3, h4⟩

end IGBlueprint.Lib.N61_4Fin
