import IGBlueprint.Lib.N25_6WindowReadMeas

/-!
# B1, part A: four general facts on processes

* `isPreBrownianReal_of_tendsto`: a pointwise limit of Brownian motions is a Brownian motion;
* `exists_good_version`: a version with all paths continuous and all values measurable;
* `martingale_mul_integral`: `N_t ∫₀ᵗ ρ - ∫₀ᵗ N ρ` is a martingale;
* `martingale_prod_mul`: the product of martingales on the two factors of a product space.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction

namespace MoT.S04B1

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

theorem isPreBrownianReal_of_tendsto [IsProbabilityMeasure P] {Xs : ℕ → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hXs : ∀ n, IsPreBrownianReal (Xs n) P) (hX : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun n => Xs n t ω) atTop (𝓝 (X t ω))) :
    IsPreBrownianReal X P := by
  have hm : ∀ t, AEMeasurable (X t) P := fun t =>
    aemeasurable_of_tendsto_metrizable_ae atTop (fun n => (hXs n).aemeasurable t) (hX t)
  refine ⟨fun I => ?_⟩
  have hIm : AEMeasurable (fun ω => I.restrict (X · ω)) P := aemeasurable_pi_iff.2 fun i => hm i
  refine ⟨hIm, ?_⟩
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_map hIm f.continuous.aestronglyMeasurable]
  have h1 : Tendsto (fun n => ∫ ω, f (I.restrict (Xs n · ω)) ∂P) atTop (𝓝 (∫ ω, f (I.restrict (X · ω)) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun n => f.continuous.measurable.comp_aemeasurable ((hXs n).hasLaw I).aemeasurable |>.aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun ω => f.norm_coe_le_norm _) ?_
    filter_upwards [ae_all_iff.2 fun i : I => hX i] with ω hω
    exact (f.continuous.tendsto _).comp (tendsto_pi_nhds.2 hω)
  refine tendsto_nhds_unique h1 ?_
  have e : ∀ n, ∫ ω, f (I.restrict (Xs n · ω)) ∂P = ∫ x, f x ∂(ProbabilityTheory.BrownianReal.projectiveFamily I) := fun n => by
    rw [← ((hXs n).hasLaw I).map_eq, integral_map ((hXs n).hasLaw I).aemeasurable f.continuous.aestronglyMeasurable]
  simp only [e]
  exact tendsto_const_nhds

theorem exists_good_version {X : ℝ≥0 → Ω → ℝ} (hX : IsPreBrownianReal X P) (hc : ∀ᵐ ω ∂P, Continuous (X · ω)) :
    ∃ Y : ℝ≥0 → Ω → ℝ, IsPreBrownianReal Y P ∧ (∀ ω, Continuous (Y · ω)) ∧ (∀ t, Measurable (Y t)) ∧
      ∀ᵐ ω ∂P, ∀ t, Y t ω = X t ω := by
  have hm : ∀ t, AEMeasurable (X t) P := fun t => hX.aemeasurable t
  let q : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0
  have hae : ∀ᵐ ω ∂P, Continuous (X · ω) ∧ ∀ n, X (q n) ω = (hm (q n)).mk _ ω :=
    hc.and (ae_all_iff.2 fun n => (hm (q n)).ae_eq_mk)
  obtain ⟨T, hT, hTm, hT0⟩ := exists_measurable_superset_of_null (ae_iff.1 hae)
  have hG : ∀ ω ∈ Tᶜ, Continuous (X · ω) ∧ ∀ n, X (q n) ω = (hm (q n)).mk _ ω := fun ω hω => by
    by_contra h; exact hω (hT h)
  have hG0 : ∀ᵐ ω ∂P, ω ∈ Tᶜ := measure_eq_zero_iff_ae_notMem.1 hT0
  have he : ∀ᵐ ω ∂P, ∀ t, (Tᶜ).indicator (X t) ω = X t ω := by
    filter_upwards [hG0] with ω h t using indicator_of_mem h _
  refine ⟨fun t => (Tᶜ).indicator (X t), hX.congr fun t => ?_, fun ω => ?_, fun t => ?_, he⟩
  · filter_upwards [he] with ω h using (h t).symm
  · by_cases h : ω ∈ Tᶜ
    · simp only [indicator_of_mem h]; exact (hG ω h).1
    · simp only [indicator_of_notMem h]; exact continuous_const
  · obtain ⟨u, hu, hut⟩ := mem_closure_iff_seq_limit.1 ((TopologicalSpace.denseRange_denseSeq ℝ≥0) t)
    choose n hn using hu
    refine measurable_of_tendsto_metrizable (f := fun j ω => (Tᶜ).indicator ((hm (q (n j))).mk _) ω)
      (fun j => (hm _).measurable_mk.indicator hTm.compl) (tendsto_pi_nhds.2 fun ω => ?_)
    by_cases h : ω ∈ Tᶜ
    · simp only [indicator_of_mem h]
      refine (((hG ω h).1.tendsto t).comp hut).congr fun j => ?_
      rw [← (hG ω h).2 (n j)]
      show X (u j) ω = _
      rw [← hn j]
    · simp only [indicator_of_notMem h]; exact tendsto_const_nhds

/-- The integral of an adapted process with continuous paths is measurable. -/
theorem measurable_integral_path {Ω : Type*} {m : MeasurableSpace Ω} {ρ : ℝ≥0 → Ω → ℝ} {t : ℝ≥0}
    (hm : ∀ r ≤ t, Measurable (ρ r)) (hc : ∀ ω, Continuous (ρ · ω)) (s : ℝ≥0) (hs : s ≤ t) :
    Measurable fun ω => ∫ r in (s : ℝ)..t, ρ r.toNNReal ω := by
  have h1 : StronglyMeasurable (Function.uncurry fun (ω : Ω) (r : ℝ) => ρ (min r.toNNReal t) ω) := by
    refine (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (u := fun (r : ℝ) (ω : Ω) => ρ (min r.toNNReal t) ω) (fun ω => ?_) fun r => ?_).comp_measurable measurable_swap
    · exact (hc ω).comp (by fun_prop)
    · exact (hm _ (min_le_right _ _)).stronglyMeasurable
  have h2 := (h1.integral_prod_right (ν := (volume : Measure ℝ).restrict (Ioc (s : ℝ) t))).measurable
  have e : (fun ω => ∫ r in (s : ℝ)..t, ρ r.toNNReal ω) =
      fun ω => ∫ r in Ioc (s : ℝ) t, Function.uncurry (fun (ω : Ω) (r : ℝ) => ρ (min r.toNNReal t) ω) (ω, r) := ?_
  · rw [e]; exact h2
  funext ω
  rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.2 hs)]
  refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
  simp only [Function.uncurry]
  rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hr.2)]

/-- Pull-out for bounded factors. -/
theorem integral_mul_martingale [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {N : ℝ≥0 → Ω → ℝ} (hN : Martingale N 𝓕 P)
    {u t : ℝ≥0} (hut : u ≤ t) {g : Ω → ℝ} (hg : Measurable[𝓕 u] g) {C : ℝ} (hC : ∀ ω, |g ω| ≤ C) :
    ∫ ω, g ω * N t ω ∂P = ∫ ω, g ω * N u ω ∂P := by
  have hgm : Measurable g := hg.mono (𝓕.le u) le_rfl
  have hi : ∀ r, Integrable (g * N r) P := fun r =>
    (hN.integrable r).bdd_mul (c := C) hgm.aestronglyMeasurable (ae_of_all _ hC)
  have h1 := condExp_mul_of_stronglyMeasurable_left (m := 𝓕 u) hg.stronglyMeasurable (hi t) (hN.integrable t)
  calc ∫ ω, g ω * N t ω ∂P = ∫ ω, (P[g * N t | 𝓕 u]) ω ∂P := (integral_condExp (𝓕.le u)).symm
    _ = ∫ ω, g ω * N u ω ∂P := integral_congr_ae (h1.trans ((ae_eq_refl g).mul (hN.condExp_ae_eq hut)))

/-- A process with the martingale identities on events is a martingale. -/
theorem martingale_of_setIntegral [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {Q : ℝ≥0 → Ω → ℝ}
    (ha : ∀ t, Measurable[𝓕 t] (Q t)) (hi : ∀ t, Integrable (Q t) P)
    (h : ∀ s t, s ≤ t → ∀ A, MeasurableSet[𝓕 s] A → ∫ ω in A, Q t ω ∂P = ∫ ω in A, Q s ω ∂P) : Martingale Q 𝓕 P :=
  ⟨fun t => (ha t).stronglyMeasurable, fun s t hst =>
    (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le s) (hi t) (fun _ _ _ => (hi s).integrableOn)
      (fun A hA _ => (h s t hst A hA).symm) (ha s).stronglyMeasurable.aestronglyMeasurable).symm⟩

theorem martingale_mul_integral [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {N ρ : ℝ≥0 → Ω → ℝ} (hN : Martingale N 𝓕 P)
    (hNc : ∀ ω, Continuous (N · ω)) (hρ : ∀ t, Measurable[𝓕 t] (ρ t)) (hρc : ∀ ω, Continuous (ρ · ω))
    (hb : ∀ t : ℝ≥0, ∃ C, ∀ r ≤ t, ∀ ω, |N r ω| ≤ C ∧ |ρ r ω| ≤ C) :
    Martingale (fun t ω => N t ω * (∫ r in (0 : ℝ)..t, ρ r.toNNReal ω) -
      ∫ r in (0 : ℝ)..t, N r.toNNReal ω * ρ r.toNNReal ω) 𝓕 P := by
  have hNa : ∀ t, Measurable[𝓕 t] (N t) := fun t => (hN.stronglyAdapted t).measurable
  have hcr : ∀ ω, Continuous fun r : ℝ => ρ r.toNNReal ω := fun ω => (hρc ω).comp continuous_real_toNNReal
  have hcp : ∀ ω, Continuous fun r : ℝ => N r.toNNReal ω * ρ r.toNNReal ω := fun ω =>
    ((hNc ω).comp continuous_real_toNNReal).mul (hcr ω)
  have hR : ∀ t, Measurable[𝓕 t] fun ω => ∫ r in (0 : ℝ)..t, ρ r.toNNReal ω := fun t => by
    have := measurable_integral_path (m := 𝓕 t) (t := t) (fun r hr => (hρ r).mono (𝓕.mono hr) le_rfl) hρc 0 zero_le
    simpa using this
  have hI : ∀ t, Measurable[𝓕 t] fun ω => ∫ r in (0 : ℝ)..t, N r.toNNReal ω * ρ r.toNNReal ω := fun t => by
    have := measurable_integral_path (m := 𝓕 t) (t := t) (ρ := fun r ω => N r ω * ρ r ω)
      (fun r hr => ((hNa r).mono (𝓕.mono hr) le_rfl).mul ((hρ r).mono (𝓕.mono hr) le_rfl))
      (fun ω => (hNc ω).mul (hρc ω)) 0 zero_le
    simpa using this
  have hbi : ∀ {f : Ω → ℝ} {C : ℝ}, Measurable f → (∀ ω, |f ω| ≤ C) → Integrable f P := fun hf hC =>
    (integrable_const _).mono' hf.aestronglyMeasurable (ae_of_all _ hC)
  -- bounds of integrals
  have hib : ∀ {f : ℝ → ℝ} {K : ℝ} {s t : ℝ≥0}, s ≤ t → (∀ r : ℝ≥0, r ≤ t → |f r| ≤ K) → |∫ r in (s : ℝ)..t, f r| ≤ K * (t - s) := by
    intro f K s t hst hf
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (s : ℝ)) (b := t) (f := f) (C := K) fun r hr => by
      rw [uIoc_of_le (NNReal.coe_le_coe.2 hst)] at hr
      exact hf ⟨r, s.2.trans hr.1.le⟩ (NNReal.coe_le_coe.1 hr.2)
    rwa [abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hst)), Real.norm_eq_abs] at this
  refine martingale_of_setIntegral (fun t => ((hNa t).mul (hR t)).sub (hI t)) (fun t => ?_) fun s t hst A hA => ?_
  · obtain ⟨C, hC⟩ := hb t
    have hm := (((hNa t).mul (hR t)).sub (hI t)).mono (𝓕.le t) le_rfl
    refine hbi hm (C := C * (C * t) + C * C * t) fun ω => ?_
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC t le_rfl ω).1
    have h1 := hib (f := fun r => ρ r.toNNReal ω) (s := 0) (t := t) zero_le fun r hr => by simpa using (hC r hr ω).2
    have h2 := hib (f := fun r => N r.toNNReal ω * ρ r.toNNReal ω) (K := C * C) (s := 0) (t := t) zero_le fun r hr => by
      rw [Real.toNNReal_coe, abs_mul]
      exact mul_le_mul (hC r hr ω).1 (hC r hr ω).2 (abs_nonneg _) hC0
    simp only [NNReal.coe_zero, sub_zero] at h1 h2
    refine (abs_sub _ _).trans (add_le_add ?_ h2)
    rw [abs_mul]
    exact mul_le_mul (hC t le_rfl ω).1 h1 (abs_nonneg _) hC0
  · obtain ⟨C, hC⟩ := hb t
    have hAm := 𝓕.le s A hA
    have hst' : (s : ℝ) ≤ t := NNReal.coe_le_coe.2 hst
    have hRs : ∀ ω, |∫ r in (0 : ℝ)..s, ρ r.toNNReal ω| ≤ C * s := fun ω => by
      simpa using hib (f := fun r => ρ r.toNNReal ω) (s := 0) (t := s) zero_le fun r hr => by
        simpa using (hC r (hr.trans hst) ω).2
    have hΩ : Nonempty Ω := by
      by_contra h
      rw [not_nonempty_iff] at h
      exact (IsProbabilityMeasure.ne_zero P) (Measure.eq_zero_of_isEmpty P)
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC t le_rfl hΩ.some).1
    -- the joint functions
    have hjm : ∀ u : ℝ → ℝ≥0, Continuous u → Measurable fun z : Ω × ℝ => A.indicator (fun ω => ρ z.2.toNNReal ω * N (u z.2) ω) z.1 := by
      intro u hu
      have h1 : Measurable fun z : Ω × ℝ => ρ z.2.toNNReal z.1 * N (u z.2) z.1 :=
        ((stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (u := fun (r : ℝ) (ω : Ω) => ρ r.toNNReal ω * N (u r) ω)
          (fun ω => (hcr ω).mul ((hNc ω).comp hu))
          fun r => (((hρ _).mono (𝓕.le _) le_rfl).mul ((hNa _).mono (𝓕.le _) le_rfl)).stronglyMeasurable).comp_measurable
            measurable_swap).measurable
      have e : (fun z : Ω × ℝ => A.indicator (fun ω => ρ z.2.toNNReal ω * N (u z.2) ω) z.1) =
          (Prod.fst ⁻¹' A).indicator fun z : Ω × ℝ => ρ z.2.toNNReal z.1 * N (u z.2) z.1 := by
        funext z; by_cases hz : z.1 ∈ A <;> simp [hz]
      rw [e]; exact h1.indicator (measurable_fst hAm)
    have hfub : ∀ u : ℝ → ℝ≥0, Continuous u → (∀ r ∈ Ioc (s : ℝ) t, u r ≤ t) →
        ∫ ω in A, (∫ r in (s : ℝ)..t, ρ r.toNNReal ω * N (u r) ω) ∂P =
          ∫ r in (s : ℝ)..t, ∫ ω, A.indicator (fun ω => ρ r.toNNReal ω * N (u r) ω) ω ∂P := by
      intro u hu hut
      rw [← integral_indicator hAm, intervalIntegral.integral_of_le hst']
      have hint : Integrable (Function.uncurry fun (ω : Ω) (r : ℝ) => A.indicator (fun ω => ρ r.toNNReal ω * N (u r) ω) ω)
          (P.prod (volume.restrict (Ioc (s : ℝ) t))) := by
        refine (integrable_const (C * C)).mono' (hjm u hu).aestronglyMeasurable ?_
        have : ∀ᵐ z ∂(P.prod (volume.restrict (Ioc (s : ℝ) t))), z.2 ∈ Ioc (s : ℝ) t :=
          Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
        filter_upwards [this] with z hz
        simp only [Function.uncurry]
        by_cases hzA : z.1 ∈ A
        · rw [indicator_of_mem hzA, norm_mul]
          exact mul_le_mul (hC _ (Real.toNNReal_le_iff_le_coe.2 hz.2) _).2 (hC _ (hut _ hz) _).1 (norm_nonneg _) hC0
        · rw [indicator_of_notMem hzA, norm_zero]; positivity
      rw [← integral_integral_swap hint]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      by_cases hω : ω ∈ A
      · simp only [indicator_of_mem hω, intervalIntegral.integral_of_le hst']
      · simp only [indicator_of_notMem hω, integral_zero]
    have hkey : ∫ ω in A, (∫ r in (s : ℝ)..t, ρ r.toNNReal ω * N t ω) ∂P =
        ∫ ω in A, (∫ r in (s : ℝ)..t, ρ r.toNNReal ω * N r.toNNReal ω) ∂P := by
      rw [hfub (fun _ => t) continuous_const fun _ _ => le_rfl,
        hfub Real.toNNReal continuous_real_toNNReal fun r hr => Real.toNNReal_le_iff_le_coe.2 hr.2]
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr => ?_)
      rw [uIoc_of_le hst'] at hr
      have hsr : s ≤ r.toNNReal := NNReal.coe_le_coe.1 (hr.1.le.trans (Real.le_coe_toNNReal r))
      have hrt : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hr.2
      have := integral_mul_martingale hN hrt (g := A.indicator (ρ r.toNNReal))
        ((hρ _).indicator (𝓕.mono hsr _ hA)) (C := C) fun ω => by
          by_cases hω : ω ∈ A
          · rw [indicator_of_mem hω]; exact (hC _ hrt ω).2
          · rw [indicator_of_notMem hω, abs_zero]; exact hC0
      simpa only [← indicator_mul_left] using this
    have hkey2 : ∫ ω in A, (∫ r in (0 : ℝ)..s, ρ r.toNNReal ω) * N t ω ∂P =
        ∫ ω in A, (∫ r in (0 : ℝ)..s, ρ r.toNNReal ω) * N s ω ∂P := by
      have := integral_mul_martingale hN hst (g := A.indicator fun ω => ∫ r in (0 : ℝ)..s, ρ r.toNNReal ω)
        ((hR s).indicator hA) (C := C * s) fun ω => by
          by_cases hω : ω ∈ A
          · rw [indicator_of_mem hω]; exact hRs ω
          · rw [indicator_of_notMem hω, abs_zero]; positivity
      rw [← integral_indicator hAm, ← integral_indicator hAm]
      simpa only [← indicator_mul_left] using this
    -- integrability of the pieces
    have hRm : ∀ r, Measurable fun ω => ∫ x in (0 : ℝ)..r, ρ x.toNNReal ω := fun r => by
      rcases le_total 0 r with h | h
      · have := (hR ⟨r, h⟩).mono (𝓕.le _) le_rfl
        exact this
      · have e : (fun ω => ∫ x in (0 : ℝ)..r, ρ x.toNNReal ω) = fun ω => r * ρ 0 ω := by
          funext ω
          rw [intervalIntegral.integral_congr (g := fun _ => ρ 0 ω) fun x hx => ?_]
          · simp
          · rw [uIcc_of_ge h] at hx
            simp only [Real.toNNReal_of_nonpos hx.2]
        rw [e]; exact ((hρ 0).mono (𝓕.le _) le_rfl).const_mul r
    have hNm : ∀ r, Measurable (N r) := fun r => (hNa r).mono (𝓕.le _) le_rfl
    have i1 : ∀ r ≤ t, Integrable (fun ω => (∫ x in (0 : ℝ)..s, ρ x.toNNReal ω) * N r ω) P := fun r hr =>
      hbi ((hRm s).mul (hNm r)) (C := C * s * C) fun ω => by
        rw [abs_mul]; exact mul_le_mul (hRs ω) (hC r hr ω).1 (abs_nonneg _) (by positivity)
    have hJ : ∀ (u : ℝ → ℝ≥0), Continuous u → (∀ r ∈ Ioc (s : ℝ) t, u r ≤ t) →
        Integrable (fun ω => ∫ r in (s : ℝ)..t, ρ r.toNNReal ω * N (u r) ω) P := fun u hu hut => by
      have hm : Measurable fun ω => ∫ r in (s : ℝ)..t, ρ r.toNNReal ω * N (u r) ω := by
        simp only [intervalIntegral.integral_of_le hst']
        have h1 : StronglyMeasurable (Function.uncurry fun (ω : Ω) (r : ℝ) => ρ r.toNNReal ω * N (u r) ω) :=
          (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (u := fun (r : ℝ) (ω : Ω) => ρ r.toNNReal ω * N (u r) ω)
            (fun ω => (hcr ω).mul ((hNc ω).comp hu))
            fun r => (((hρ _).mono (𝓕.le _) le_rfl).mul (hNm _)).stronglyMeasurable).comp_measurable measurable_swap
        exact (h1.integral_prod_right (ν := (volume : Measure ℝ).restrict (Ioc (s : ℝ) t))).measurable
      refine hbi hm (C := C * C * (t - s)) fun ω => ?_
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (s : ℝ)) (b := t)
        (f := fun r => ρ r.toNNReal ω * N (u r) ω) (C := C * C) fun r hr => by
          rw [uIoc_of_le hst'] at hr
          rw [norm_mul]
          exact mul_le_mul (hC _ (Real.toNNReal_le_iff_le_coe.2 hr.2) _).2 (hC _ (hut _ hr) _).1 (norm_nonneg _) hC0
      rwa [abs_of_nonneg (sub_nonneg.2 hst')] at this
    have i2 := hJ (fun _ => t) continuous_const fun _ _ => le_rfl
    have i3 := hJ Real.toNNReal continuous_real_toNNReal fun r hr => Real.toNNReal_le_iff_le_coe.2 hr.2
    have i4 : Integrable (fun ω => ∫ r in (0 : ℝ)..s, N r.toNNReal ω * ρ r.toNNReal ω) P :=
      hbi ((hI s).mono (𝓕.le _) le_rfl) (C := C * C * s) fun ω => by
        simpa using hib (f := fun r => N r.toNNReal ω * ρ r.toNNReal ω) (K := C * C) (s := 0) (t := s) zero_le fun r hr => by
          rw [Real.toNNReal_coe, abs_mul]
          exact mul_le_mul (hC r (hr.trans hst) ω).1 (hC r (hr.trans hst) ω).2 (abs_nonneg _) hC0
    have e : ∀ ω, N t ω * (∫ r in (0 : ℝ)..t, ρ r.toNNReal ω) - ∫ r in (0 : ℝ)..t, N r.toNNReal ω * ρ r.toNNReal ω =
        ((∫ r in (0 : ℝ)..s, ρ r.toNNReal ω) * N t ω + ∫ r in (s : ℝ)..t, ρ r.toNNReal ω * N t ω) -
          ((∫ r in (0 : ℝ)..s, N r.toNNReal ω * ρ r.toNNReal ω) + ∫ r in (s : ℝ)..t, ρ r.toNNReal ω * N r.toNNReal ω) := by
      intro ω
      rw [← intervalIntegral.integral_add_adjacent_intervals ((hcr ω).intervalIntegrable 0 s) ((hcr ω).intervalIntegrable s t),
        ← intervalIntegral.integral_add_adjacent_intervals ((hcp ω).intervalIntegrable 0 s) ((hcp ω).intervalIntegrable s t),
        intervalIntegral.integral_mul_const]
      simp only [mul_comm (N _ ω) (ρ _ ω)]
      ring
    have e' : ∀ ω, N s ω * (∫ r in (0 : ℝ)..s, ρ r.toNNReal ω) = (∫ r in (0 : ℝ)..s, ρ r.toNNReal ω) * N s ω := fun ω => mul_comm _ _
    simp only [e, e']
    have j1 := integral_sub (μ := P.restrict A) ((i1 t le_rfl).add i2).integrableOn (i4.add i3).integrableOn
    have j2 := integral_add (μ := P.restrict A) (i1 t le_rfl).integrableOn i2.integrableOn
    have j3 := integral_add (μ := P.restrict A) i4.integrableOn i3.integrableOn
    have j4 := integral_sub (μ := P.restrict A) (i1 s hst).integrableOn i4.integrableOn
    simp only [Pi.add_apply] at j1 j2 j3
    rw [j1, j2, j3, j4, hkey, hkey2]
    ring

open InteractingSLE in
/-- **Product of martingales on the two factors.** -/
theorem martingale_prod_mul {Ω₀ : Type*} [m₀ : MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P] [IsProbabilityMeasure P₀]
    {𝓕 : Filtration ℝ≥0 mΩ} {𝓦 : Filtration ℝ≥0 m₀} {N : ℝ≥0 → Ω → ℝ} {W : ℝ≥0 → Ω₀ → ℝ} (hN : Martingale N 𝓕 P)
    (hW : Martingale W 𝓦 P₀) :
    Martingale (fun t (p : Ω × Ω₀) => N t p.1 * W t p.2) (WholeField.prodFiltration 𝓕 𝓦) (P.prod P₀) := by
  have ha : ∀ t, Measurable[WholeField.prodFiltration 𝓕 𝓦 t] fun p : Ω × Ω₀ => N t p.1 * W t p.2 := fun t =>
    (((hN.stronglyAdapted t).measurable).comp (@measurable_fst Ω Ω₀ (𝓕 t) (𝓦 t))).mul
      (((hW.stronglyAdapted t).measurable).comp (@measurable_snd Ω Ω₀ (𝓕 t) (𝓦 t)))
  have hi : ∀ s t, Integrable (fun p : Ω × Ω₀ => N s p.1 * W t p.2) (P.prod P₀) := fun s t =>
    (hN.integrable s).mul_prod (hW.integrable t)
  refine martingale_of_setIntegral ha (fun t => hi t t) fun s t hst A hA => ?_
  have hAm := (WholeField.prodFiltration 𝓕 𝓦).le s A hA
  have hs1 : ∀ y, MeasurableSet[𝓕 s] {x | (x, y) ∈ A} := fun y => (@measurable_prodMk_right Ω Ω₀ (𝓕 s) (𝓦 s) y) hA
  have hs2 : ∀ x, MeasurableSet[𝓦 s] {y | (x, y) ∈ A} := fun x => (@measurable_prodMk_left Ω Ω₀ (𝓕 s) (𝓦 s) x) hA
  have step1 : ∫ p in A, N t p.1 * W t p.2 ∂P.prod P₀ = ∫ p in A, N s p.1 * W t p.2 ∂P.prod P₀ := by
    rw [← integral_indicator hAm, ← integral_indicator hAm, integral_prod_symm _ ((hi t t).indicator hAm),
      integral_prod_symm _ ((hi s t).indicator hAm)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have e : ∀ r, (fun x => A.indicator (fun p : Ω × Ω₀ => N r p.1 * W t p.2) (x, y)) =
        {x | (x, y) ∈ A}.indicator fun x => N r x * W t y := fun r => by
      funext x; by_cases h : (x, y) ∈ A <;> simp [Set.indicator, h]
    simp only [e]
    rw [integral_indicator (𝓕.le s _ (hs1 y)), integral_indicator (𝓕.le s _ (hs1 y)), integral_mul_const, integral_mul_const,
      hN.setIntegral_eq hst (hs1 y)]
  have step2 : ∫ p in A, N s p.1 * W t p.2 ∂P.prod P₀ = ∫ p in A, N s p.1 * W s p.2 ∂P.prod P₀ := by
    rw [← integral_indicator hAm, ← integral_indicator hAm, integral_prod _ ((hi s t).indicator hAm),
      integral_prod _ ((hi s s).indicator hAm)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have e : ∀ r, (fun y => A.indicator (fun p : Ω × Ω₀ => N s p.1 * W r p.2) (x, y)) =
        {y | (x, y) ∈ A}.indicator fun y => N s x * W r y := fun r => by
      funext y; by_cases h : (x, y) ∈ A <;> simp [Set.indicator, h]
    simp only [e]
    rw [integral_indicator (𝓦.le s _ (hs2 x)), integral_indicator (𝓦.le s _ (hs2 x)), integral_const_mul, integral_const_mul,
      hW.setIntegral_eq hst (hs2 x)]
  exact step1.trans step2

end MoT.S04B1
