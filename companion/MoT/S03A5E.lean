import MoT.S03A5D

/-!
# A5, part E: the mean of the limit measure (abstract)

The means of the approximants converge, and the moments above one give uniform integrability.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper.CameronMartin
open scoped NNReal ENNReal Real

namespace MoT.S03A5

open MoT.S03A2

/-- Averages over scales which go to infinity converge to the limit. -/
theorem kap_tendsto {g : ℝ → ℝ≥0∞} {L : ℝ≥0∞} (h : Tendsto g atTop (𝓝 L)) : Tendsto (fun j => ∫⁻ s, g s ∂kap j) atTop (𝓝 L) := by
  have hp : Tendsto (fun j : ℕ => (2 : ℝ) ^ j) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨a', h1, h2⟩ := exists_between ha
    obtain ⟨T, hT⟩ := eventually_atTop.1 (h.eventually (lt_mem_nhds h2))
    filter_upwards [hp.eventually_ge_atTop T] with j hj
    refine h1.trans_le ?_
    calc a' = ∫⁻ _, a' ∂kap j := by rw [lintegral_const, measure_univ, mul_one]
      _ ≤ _ := lintegral_mono_ae ((kap_ae j).mono fun s hs => (hT s (hj.trans hs)).le)
  · obtain ⟨a', h1, h2⟩ := exists_between ha
    obtain ⟨T, hT⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds h1))
    filter_upwards [hp.eventually_ge_atTop T] with j hj
    refine lt_of_le_of_lt ?_ h2
    calc _ ≤ ∫⁻ _, a' ∂kap j := lintegral_mono_ae ((kap_ae j).mono fun s hs => (hT s (hj.trans hs)).le)
      _ = a' := by rw [lintegral_const, measure_univ, mul_one]

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Type} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  {dens : Ω → ℝ → X → ℝ} {A : Set X} {ν : Measure X} [IsLocallyFiniteMeasure ν] {R : X → ℝ} {b d : ℝ}

theorem Kit.test (H : Kit P dens A ν R b d) (hdm : ∀ ω t, Measurable fun s => dens ω s t) (hd0 : ∀ ω s t, 0 ≤ dens ω s t)
    {M : Ω → Measure X} (hM : Lim P dens A ν M) {f : X → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hfA : tsupport f ⊆ A)
    (hf0 : ∀ x, 0 ≤ f x) :
    ∫⁻ ω, ∫⁻ x, ENNReal.ofReal (f x) ∂M ω ∂P = ∫⁻ t in tsupport f, ENNReal.ofReal (f t) * ENNReal.ofReal (R t) ∂ν := by
  have hP := H.prob
  set K := tsupport f with hKd
  have hK : IsCompact K := hfc
  have hKm : MeasurableSet K := (isClosed_tsupport f).measurableSet
  have hνK : ν K < ⊤ := hK.measure_lt_top
  obtain ⟨δ, hδ, hδA⟩ := hK.exists_cthickening_subset_open H.openA hfA
  obtain ⟨Y, m, s₀, C, hY, hm, hmC, hd, hmR⟩ := H.loc _ hδA hK.cthickening
  have hKK : K ⊆ Metric.cthickening δ K := Metric.self_subset_cthickening K
  set q := (1 + qmax b d) / 2 with hq
  have hq1 : 1 < q := by have := H.qmax_gt; rw [hq]; linarith
  have hq2 : q ∈ Ioo 0 (qmax b d) := ⟨by linarith, by have := H.qmax_gt; rw [hq]; linarith⟩
  obtain ⟨C', hC', hmom⟩ := H.moment hq2 hY hm hmC
  obtain ⟨Cf, hCf⟩ := hfc.exists_bound_of_continuous hf
  have hCf' : ∀ x, f x ≤ Cf := fun x => (le_abs_self _).trans (hCf x)
  -- the scale of the cover
  set ρ := max (s₀ + 1) (-Real.log δ) with hρ
  have hρδ : Real.exp (-ρ) ≤ δ := by
    rw [← Real.exp_log hδ, Real.exp_le_exp]
    linarith [le_max_right (s₀ + 1) (-Real.log δ)]
  obtain ⟨I, hIK, hIc⟩ := hK.elim_nhds_subcover (fun z => Metric.ball z (Real.exp (-ρ))) fun z _ => Metric.ball_mem_nhds z (Real.exp_pos _)
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ℕ, ∀ j ≥ j₀, ρ ≤ 2 ^ j := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ρ (one_lt_two : (1 : ℝ) < 2)
    exact ⟨n, fun j hj => hn.le.trans (pow_le_pow_right₀ one_le_two hj)⟩
  have hs : ∀ j, s₀ ≤ 2 ^ (j + j₀) := fun j => by linarith [hj₀ (j + j₀) (by omega), le_max_left (s₀ + 1) (-Real.log δ)]
  set F : ℕ → Ω → ℝ≥0∞ := fun j ω => ∫⁻ t in K, ENNReal.ofReal (f t) * avd Y m P (j + j₀) ω t ∂ν with hF
  have mG : ∀ j, Measurable fun p : Ω × X => ENNReal.ofReal (f p.2) * avd Y m P (j + j₀) p.1 p.2 := fun j =>
    (hf.measurable.comp measurable_snd).ennreal_ofReal.mul (hY.meas_avd hm _)
  have mF : ∀ j, Measurable (F j) := fun j => (mG j).lintegral_prod_right'
  -- bound by the masses of the balls
  have bF : ∀ j ω, F j ω ≤ ENNReal.ofReal Cf * ∑ z ∈ I, mass Y m P ν (kap (j + j₀)) (Metric.ball z (Real.exp (-ρ))) ω := fun j ω => by
    calc F j ω ≤ ∫⁻ t in K, ENNReal.ofReal Cf * avd Y m P (j + j₀) ω t ∂ν :=
          lintegral_mono fun t => mul_le_mul' (ENNReal.ofReal_le_ofReal (hCf' t)) le_rfl
      _ = ENNReal.ofReal Cf * ∫⁻ t in K, avd Y m P (j + j₀) ω t ∂ν := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by
          refine mul_le_mul' le_rfl ((lintegral_mono_set hIc).trans ?_)
          simp only [hY.mass_avd hm]
          have e : (⋃ z ∈ I, Metric.ball z (Real.exp (-ρ))) = ⋃ z : I, Metric.ball (z : X) (Real.exp (-ρ)) := by
            ext x; simp
          rw [e]
          refine (lintegral_iUnion_le _ _).trans ?_
          rw [tsum_fintype, Finset.sum_coe_sort I fun z => ∫⁻ t in Metric.ball z (Real.exp (-ρ)), avd Y m P (j + j₀) ω t ∂ν]
  have mom : ∀ j, ∫⁻ ω, F j ω ^ q ∂P ≤ ENNReal.ofReal Cf ^ q * ((I.card : ℝ≥0∞) ^ (q - 1) *
      ∑ z ∈ I, ENNReal.ofReal (C' * Real.exp (-ρ) ^ expo b d q)) := fun j => by
    have hq0 : 0 ≤ q := by linarith
    calc _ ≤ ∫⁻ ω, ENNReal.ofReal Cf ^ q * ((I.card : ℝ≥0∞) ^ (q - 1) *
          ∑ z ∈ I, mass Y m P ν (kap (j + j₀)) (Metric.ball z (Real.exp (-ρ))) ω ^ q) ∂P := by
          refine lintegral_mono fun ω => (ENNReal.rpow_le_rpow (bF j ω) hq0).trans ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq0]
          exact mul_le_mul' le_rfl (ENNReal.rpow_sum_le_const_mul_sum_rpow _ _ hq1.le)
      _ = ENNReal.ofReal Cf ^ q * ((I.card : ℝ≥0∞) ^ (q - 1) *
          ∑ z ∈ I, ∫⁻ ω, mass Y m P ν (kap (j + j₀)) (Metric.ball z (Real.exp (-ρ))) ω ^ q ∂P) := by
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0 ENNReal.ofReal_ne_top),
            lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.natCast_ne_top _)),
            lintegral_finsetSum _ fun z _ => (hY.meas_mass hm _ _).pow_const q]
      _ ≤ _ := by
          refine mul_le_mul' le_rfl (mul_le_mul' le_rfl (Finset.sum_le_sum fun z hz => ?_))
          refine hmom ρ (le_max_left _ _) z ?_ _ inferInstance ((kap_ae _).mono fun s hs => (hj₀ _ (by omega)).trans hs)
          exact fun y hy => Metric.mem_cthickening_of_dist_le y z δ _ (hIK z hz) ((Metric.mem_closedBall.1 hy).trans hρδ)
  have cst : ENNReal.ofReal Cf ^ q * ((I.card : ℝ≥0∞) ^ (q - 1) * ∑ z ∈ I, ENNReal.ofReal (C' * Real.exp (-ρ) ^ expo b d q)) ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.natCast_ne_top _)) ?_)
    exact (ENNReal.sum_lt_top.2 fun _ _ => ENNReal.ofReal_lt_top).ne
  -- the means
  have hmean : ∀ j t, ∫⁻ ω, avd Y m P (j + j₀) ω t ∂P = ∫⁻ s, ENNReal.ofReal (m (s, t)) ∂kap (j + j₀) := fun j t => by
    unfold avd
    rw [lintegral_lintegral_swap ((hm.comp (measurable_snd.prodMk measurable_const)).ennreal_ofReal.mul
      (hY.meas_wk.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))).aemeasurable]
    refine lintegral_congr fun s => ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_wk hY.gauss hY.cent, mul_one]
  have eF : ∀ j, ∫⁻ ω, F j ω ∂P = ∫⁻ t in K, ENNReal.ofReal (f t) * ∫⁻ s, ENNReal.ofReal (m (s, t)) ∂kap (j + j₀) ∂ν := fun j => by
    rw [hF, lintegral_lintegral_swap (mG j).aemeasurable]
    refine lintegral_congr fun t => ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hmean]
  have lF : Tendsto (fun j => ∫⁻ ω, F j ω ∂P) atTop (𝓝 (∫⁻ t in K, ENNReal.ofReal (f t) * ENNReal.ofReal (R t) ∂ν)) := by
    simp only [eF]
    refine tendsto_lintegral_of_dominated_convergence' (fun _ => ENNReal.ofReal Cf * ENNReal.ofReal C) (fun j => ?_) (fun j => ?_) ?_ ?_
    · refine (hf.measurable.ennreal_ofReal.mul ?_).aemeasurable
      exact (hm.comp measurable_swap).ennreal_ofReal.lintegral_prod_right' (ν := kap (j + j₀))
    · refine ae_of_all _ fun t => mul_le_mul' (ENNReal.ofReal_le_ofReal (hCf' t)) ?_
      calc _ ≤ ∫⁻ _, ENNReal.ofReal C ∂kap (j + j₀) := lintegral_mono fun s => ENNReal.ofReal_le_ofReal (hmC _).2
        _ = _ := by rw [lintegral_const, measure_univ, mul_one]
    · rw [setLIntegral_const]
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hνK.ne
    · refine ae_restrict_of_forall_mem hKm fun t ht => ?_
      refine ENNReal.Tendsto.const_mul ?_ (Or.inr ENNReal.ofReal_ne_top)
      exact (tendsto_add_atTop_iff_nat j₀).2 (kap_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp (hmR t (hKK ht))))
  -- almost sure convergence
  obtain ⟨seq, h1, h2⟩ := hM
  have fin : ∀ᵐ ω ∂P, ∀ j, ∫⁻ t in K, avd Y m P (j + j₀) ω t ∂ν < ⊤ := by
    refine ae_all_iff.2 fun j => ae_lt_top ((hY.meas_avd hm _).lintegral_prod_right') ?_
    rw [lintegral_lintegral_swap (hY.meas_avd hm _).aemeasurable]
    simp only [hmean]
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono (g := fun _ => ENNReal.ofReal C) fun t => ?_) ?_)
    · calc _ ≤ ∫⁻ _, ENNReal.ofReal C ∂kap (j + j₀) := lintegral_mono fun s => ENNReal.ofReal_le_ofReal (hmC _).2
        _ = _ := by rw [lintegral_const, measure_univ, mul_one]
    · rw [setLIntegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hνK
  have conv : ∀ᵐ ω ∂P, Tendsto (fun j => F j ω) atTop (𝓝 (∫⁻ x, ENNReal.ofReal (f x) ∂M ω)) := by
    filter_upwards [h2, fin] with ω hω hfin
    have hlim := (ENNReal.continuous_ofReal.tendsto _).comp ((tendsto_add_atTop_iff_nat j₀).2 (hω.2.2 f hf hfc hfA))
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_cc hf hfc subset_rfl (hω.2.1 K hK hfA)) (ae_of_all _ hf0)]
    refine hlim.congr fun j => ?_
    have mA : Measurable fun t => avd Y m P (j + j₀) ω t := (hY.meas_avd hm _).comp measurable_prodMk_left
    have e1 : (seq ω (j + j₀)).restrict K = (ν.restrict K).withDensity (avd Y m P (j + j₀) ω) := by
      rw [h1 ω (j + j₀) K hfA hKm]
      refine withDensity_congr_ae ?_
      filter_upwards [ae_lt_top mA (hfin j).ne, ae_restrict_mem hKm] with t h3 h4
      exact (avg_eq hY hm (fun i => (hmC i).1) hd (hs j) (hKK h4) ω hdm hd0).2 h3.ne
    have hfi : IsFiniteMeasure ((seq ω (j + j₀)).restrict K) := ⟨by
      rw [e1, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact hfin j⟩
    show ENNReal.ofReal (∫ x, f x ∂(seq ω (j + j₀))) = F j ω
    rw [← integral_restrict_tsupport (K := K) subset_rfl,
      ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound hf.aestronglyMeasurable Cf (ae_of_all _ hCf)) (ae_of_all _ hf0), e1,
      lintegral_withDensity_eq_lintegral_mul _ mA hf.measurable.ennreal_ofReal]
    exact lintegral_congr fun t => mul_comm _ _
  exact lim_mean (fun j => (mF j).aemeasurable) conv lF hq1 cst mom

/-- **The mean.** -/
theorem Kit.mean_eq (H : Kit P dens A ν R b d) (hdm : ∀ ω t, Measurable fun s => dens ω s t) (hd0 : ∀ ω s t, 0 ≤ dens ω s t)
    (hR : ContinuousOn R A) {M : Ω → Measure X} (hM : Lim P dens A ν M) (hMm : AEMeasurable M P) {B : Set X} (hBA : B ⊆ A)
    (hB : MeasurableSet B) : ∫⁻ ω, M ω B ∂P = ∫⁻ t in B, ENNReal.ofReal (R t) ∂ν := by
  have hAm := H.openA.measurableSet
  set N' := (ν.restrict A).withDensity fun t => ENNReal.ofReal (R t) with hN'
  set N := (P.bind M).restrict A with hN
  have mR : AEMeasurable (fun t => ENNReal.ofReal (R t)) (ν.restrict A) := (hR.aemeasurable hAm).ennreal_ofReal
  have tst : ∀ f : X → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ A → (∀ x, 0 ≤ f x) →
      ∫⁻ x, ENNReal.ofReal (f x) ∂N = ∫⁻ x, ENNReal.ofReal (f x) ∂N' := by
    intro f hf hfc hfA hf0
    have z : ∀ x, x ∉ tsupport f → ENNReal.ofReal (f x) = 0 := fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx, ENNReal.ofReal_zero]
    have e1 : ∫⁻ x, ENNReal.ofReal (f x) ∂N = ∫⁻ x, ENNReal.ofReal (f x) ∂(P.bind M) :=
      setLIntegral_eq_of_support_subset fun x hx => hfA (by by_contra h; exact hx (z x h))
    rw [e1, Measure.lintegral_bind hMm hf.measurable.ennreal_ofReal.aemeasurable, H.test hdm hd0 hM hf hfc hfA hf0, hN',
      lintegral_withDensity_eq_lintegral_mul₀ mR hf.measurable.ennreal_ofReal.aemeasurable]
    rw [← setLIntegral_eq_of_support_subset (μ := ν.restrict A) (s := tsupport f), Measure.restrict_restrict (isClosed_tsupport f).measurableSet,
      inter_eq_left.2 hfA]
    · exact lintegral_congr fun t => mul_comm _ _
    · intro x hx
      by_contra h
      exact hx (by simp only [Pi.mul_apply, z x h, mul_zero])
  have fin' : ∀ K, IsCompact K → K ⊆ A → N' K < ⊤ := fun K hK hKA => by
    obtain ⟨c, hc⟩ := hK.exists_bound_of_continuousOn (hR.mono hKA)
    rw [hN', withDensity_apply _ hK.measurableSet, Measure.restrict_restrict hK.measurableSet, inter_eq_left.2 hKA]
    refine (setLIntegral_mono measurable_const fun x hx => ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hc x hx))).trans_lt ?_
    rw [setLIntegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top
  have fin : ∀ K, IsCompact K → K ⊆ A → N K < ⊤ := fun K hK hKA => by
    obtain ⟨δ, hδ, hδA⟩ := hK.exists_cthickening_subset_open H.openA hKA
    obtain ⟨f, hf1, hf0, hfc, hf⟩ := exists_continuous_one_zero_of_isCompact hK (Metric.isOpen_thickening (δ := δ) (E := K)).isClosed_compl
      (disjoint_compl_right_iff_subset.2 (Metric.self_subset_thickening hδ K))
    have hfA : tsupport f ⊆ Metric.cthickening δ K := closure_minimal (fun x hx => Metric.thickening_subset_cthickening _ _ (by
      by_contra h; exact hx (hf0 h))) Metric.isClosed_cthickening
    calc N K ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂N := by
          rw [← lintegral_indicator_one hK.measurableSet]
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ K
          · rw [indicator_of_mem hx, hf1 hx]; simp
          · rw [indicator_of_notMem hx]; exact zero_le
      _ = ∫⁻ x, ENNReal.ofReal (f x) ∂N' := tst f f.continuous hfc (hfA.trans hδA) fun x => (hf x).1
      _ = ∫⁻ x in Metric.cthickening δ K, ENNReal.ofReal (f x) ∂N' :=
          (setLIntegral_eq_of_support_subset fun x hx => hfA (subset_tsupport _ fun h => hx (by simp [h]))).symm
      _ ≤ ∫⁻ _ in Metric.cthickening δ K, 1 ∂N' := lintegral_mono fun x => by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hf x).2
      _ < ⊤ := by rw [setLIntegral_const, one_mul]; exact fin' _ hK.cthickening hδA
  have v1 : Vg A (fun _ => N') N' := ⟨withDensity_absolutelyContinuous _ _ (by rw [Measure.restrict_apply hAm.compl]; simp), fin',
    fun f _ _ _ => tendsto_const_nhds⟩
  have v2 : Vg A (fun _ => N') N := by
    refine ⟨by rw [hN, Measure.restrict_apply hAm.compl]; simp, fin, fun f hf hfc hfA => ?_⟩
    have hp : ∀ g : ℝ → ℝ, Continuous g → g 0 = 0 → HasCompactSupport (fun x => max (g (f x)) 0) ∧ tsupport (fun x => max (g (f x)) 0) ⊆ A := by
      intro g _ hg0
      have hs : tsupport (fun x => max (g (f x)) 0) ⊆ tsupport f := closure_mono fun x hx h => hx (by
        have : f x = 0 := h
        simp [this, hg0])
      exact ⟨hfc.isCompact.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans hfA⟩
    have hof : ∀ x : ℝ, ENNReal.ofReal x = ENNReal.ofReal (max x 0) := fun x => by rw [ENNReal.ofReal_max, ENNReal.ofReal_zero]; simp
    have e : ∫ x, f x ∂N = ∫ x, f x ∂N' := by
      rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (integrable_cc hf hfc subset_rfl (fin _ hfc hfA)),
        integral_eq_lintegral_pos_part_sub_lintegral_neg_part (integrable_cc hf hfc subset_rfl (fin' _ hfc hfA))]
      obtain ⟨a1, a2⟩ := hp id continuous_id rfl
      obtain ⟨b1, b2⟩ := hp (fun x => -x) continuous_neg neg_zero
      have k1 := tst _ (hf.max continuous_const) a1 a2 fun x => le_max_right _ _
      have k2 := tst _ (hf.neg.max continuous_const) b1 b2 fun x => le_max_right _ _
      simp only [id, ← hof] at k1 k2
      simp only [Pi.neg_apply, ← hof] at k2
      rw [k1, k2]
    rw [e]; exact tendsto_const_nhds
  have e := v2.unique H.openA v1
  have e2 := congrArg (fun μ : Measure X => μ B) e
  simp only [hN, hN', Measure.restrict_apply hB, inter_eq_left.2 hBA, withDensity_apply _ hB, Measure.restrict_restrict hB,
    Measure.bind_apply hB hMm] at e2
  exact e2

end MoT.S03A5
