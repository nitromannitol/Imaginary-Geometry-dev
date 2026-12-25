import MoT.POIAA

/-!
# The Laplace functional of a Poisson random measure, both directions

* `lap`: `E e^{-N(f)} = exp(-M(1-e^{-f}))`, first for finite sums of indicators of disjoint sets, then by monotone limits;
* `of_lap`: a random measure with this Laplace functional is Poisson.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped NNReal ENNReal Real

namespace MoT.POIA

variable {Ω S : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace S] {N : Ω → Measure S} {M : Measure S} {P : Measure Ω}

/-- The law of a Poisson number as an element of `[0,∞]`. -/
abbrev poiE (r : ℝ≥0) : Measure ℝ≥0∞ := (poissonMeasure r).map fun k : ℕ => (k : ℝ≥0∞)

instance (r : ℝ≥0) : IsProbabilityMeasure (poiE r) :=
  (Measure.isProbabilityMeasure_map_iff measurable_from_nat.aemeasurable).2 inferInstance

/-- Generating function of a Poisson number: `E q^K = e^{-r(1-q)}`. -/
theorem lintegral_pow_poisson (r : ℝ≥0) {q : ℝ≥0∞} (hq : q ≤ 1) :
    ∫⁻ k : ℕ, q ^ k ∂poissonMeasure r = nexp ((1 - q) * r) := by
  lift q to ℝ≥0 using ne_top_of_le_ne_top ENNReal.one_ne_top hq
  have hq1 : (q : ℝ) ≤ 1 := by exact_mod_cast hq
  have hc : ∀ k : ℕ, (q : ℝ≥0∞) ^ k * poissonMeasure r {k} =
      ENNReal.ofReal (Real.exp (-((1 - q) * r))) * poissonMeasure (r * q) {k} := by
    intro k
    rw [poissonMeasure_singleton, poissonMeasure_singleton, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_pow q.coe_nonneg, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h1 : Real.exp (-(r : ℝ)) = Real.exp (-((1 - q) * r)) * Real.exp (-((r * q : ℝ≥0) : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [h1]
    push_cast
    ring
  rw [lintegral_countable']
  simp_rw [hc]
  rw [ENNReal.tsum_mul_left]
  have h2 : ∑' k : ℕ, poissonMeasure (r * q) {k} = 1 := by
    rw [← measure_univ (μ := poissonMeasure (r * q)), ← lintegral_one, lintegral_countable']
    simp
  rw [h2, mul_one]
  have h3 : (1 - (q : ℝ≥0∞)) * r = ENNReal.ofReal ((1 - q) * r) := by
    rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_sub _ q.coe_nonneg]
    simp
  rw [h3, nexp_ofReal (mul_nonneg (by linarith) r.coe_nonneg)]

/-- Laplace transform of a Poisson number, `t ∈ [0,∞]`. -/
theorem lintegral_nexp_poiE (r : ℝ≥0) (t : ℝ≥0∞) : ∫⁻ x, nexp (t * x) ∂poiE r = nexp ((1 - nexp t) * r) := by
  have hm : Measurable fun x : ℝ≥0∞ => nexp (t * x) := by fun_prop
  rw [lintegral_map hm measurable_from_nat, ← lintegral_pow_poisson r (nexp_le_one t)]
  refine lintegral_congr fun k => ?_
  rw [mul_comm, nexp_nsmul]

/-- `IsPoisson` forces a probability measure. -/
theorem prob (h : IsPoisson N M P) : IsProbabilityMeasure P :=
  (h.law ∅ MeasurableSet.empty (by simp)).isProbabilityMeasure

/-- Expectation of a finite product of independent a.e. measurable variables. -/
theorem lintegral_prod_indep {ι : Type*} [Fintype ι] {X : ι → Ω → ℝ≥0∞} (hX : iIndepFun X P) (hm : ∀ i, AEMeasurable (X i) P) :
    ∫⁻ ω, ∏ i, X i ω ∂P = ∏ i, ∫⁻ ω, X i ω ∂P := by
  have h1 : iIndepFun (fun i => (hm i).mk (X i)) P := (iIndepFun_congr fun i => (hm i).ae_eq_mk).1 hX
  have h2 := lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ h1 fun i => (hm i).measurable_mk
  calc ∫⁻ ω, ∏ i, X i ω ∂P = ∫⁻ ω, ∏ i, (hm i).mk (X i) ω ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_all_iff.2 fun i => (hm i).ae_eq_mk] with ω hω
        simp_rw [hω]
    _ = _ := by
        rw [h2]
        exact Finset.prod_congr rfl fun i _ => lintegral_congr_ae (hm i).ae_eq_mk.symm

/-- Integral of a product of functions of the coordinates. -/
theorem lintegral_pi_prod {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, MeasurableSpace (E i)] (ρ : ∀ i, Measure (E i))
    [∀ i, IsProbabilityMeasure (ρ i)] {f : ∀ i, E i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi ρ = ∏ i, ∫⁻ y, f i y ∂ρ i := by
  rw [lintegral_prod_indep (iIndepFun_pi fun i => (hf i).aemeasurable) fun i => ((hf i).comp (measurable_pi_apply i)).aemeasurable]
  exact Finset.prod_congr rfl fun i _ => (measurePreserving_eval ρ i).lintegral_comp (hf i)

/-- Laplace transform of the counts on finitely many disjoint sets. -/
theorem lap_sets (h : IsPoisson N M P) {ι : Type*} [Fintype ι] {A : ι → Set S} (hA : ∀ i, MeasurableSet (A i))
    (hM : ∀ i, M (A i) ≠ ⊤) (hd : Pairwise (Function.onFun Disjoint A)) (t : ι → ℝ≥0∞) :
    ∫⁻ ω, nexp (∑ i, t i * N ω (A i)) ∂P = nexp (∑ i, (1 - nexp (t i)) * M (A i)) := by
  have e := Fintype.equivFin ι
  have hi : iIndepFun (fun i ω => N ω (A i)) P := by
    have := (h.indep _ (fun j => A (e.symm j)) (fun j => hA _) (fun j => hM _)
      fun j k hjk => hd (e.symm.injective.ne hjk)).precomp e.injective
    simpa using this
  have hi' : iIndepFun (fun i ω => nexp (t i * N ω (A i))) P :=
    hi.comp (fun i x => nexp (t i * x)) fun i => by fun_prop
  have hm : ∀ i, AEMeasurable (fun ω => N ω (A i)) P := fun i => (h.law _ (hA i) (hM i)).aemeasurable
  simp_rw [nexp_sum]
  rw [lintegral_prod_indep hi' fun i => by have := hm i; fun_prop]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hg : Measurable fun x : ℝ≥0∞ => nexp (t i * x) := by fun_prop
  rw [← lintegral_map' (f := fun x => nexp (t i * x)) hg.aemeasurable (hm i), (h.law _ (hA i) (hM i)).map_eq, lintegral_nexp_poiE,
    ENNReal.coe_toNNReal (hM i)]

section Approx

variable (M) [SigmaFinite M]

/-- Simple functions with support of finite intensity which increase to `f`. -/
def appr (f : S → ℝ≥0∞) (n : ℕ) : S → ℝ≥0∞ := (spanningSets M n).indicator (SimpleFunc.eapprox f n)

theorem appr_mono (f : S → ℝ≥0∞) (x : S) : Monotone fun n => appr M f n x := by
  intro m n hmn
  by_cases hx : x ∈ spanningSets M m
  · simp only [appr, indicator_of_mem hx, indicator_of_mem (monotone_spanningSets M hmn hx)]
    exact SimpleFunc.monotone_eapprox f hmn x
  · simp [appr, indicator_of_notMem hx]

theorem measurable_appr (f : S → ℝ≥0∞) (n : ℕ) : Measurable (appr M f n) :=
  (SimpleFunc.measurable _).indicator (measurableSet_spanningSets M n)

theorem iSup_appr {f : S → ℝ≥0∞} (hf : Measurable f) (x : S) : ⨆ n, appr M f n x = f x := by
  rw [← SimpleFunc.iSup_eapprox_apply hf x]
  refine le_antisymm (iSup_mono fun n => indicator_le_self' (fun _ _ => zero_le) x) (iSup_le fun n => ?_)
  obtain ⟨m, hm⟩ := mem_iUnion.1 ((iUnion_spanningSets M).symm ▸ mem_univ x : x ∈ ⋃ i, spanningSets M i)
  refine le_iSup_of_le (max n m) ?_
  rw [appr, indicator_of_mem (monotone_spanningSets M (le_max_right n m) hm)]
  exact SimpleFunc.monotone_eapprox f (le_max_left n m) x

theorem tendsto_appr {f : S → ℝ≥0∞} (hf : Measurable f) (x : S) : Tendsto (fun n => appr M f n x) atTop (𝓝 (f x)) := by
  rw [← iSup_appr M hf x]
  exact tendsto_atTop_iSup (appr_mono M f x)

/-- The integral of a function `u ∘ appr`, `u(0) = 0`, as a finite sum over disjoint sets. -/
theorem lintegral_appr (f : S → ℝ≥0∞) (n : ℕ) {u : ℝ≥0∞ → ℝ≥0∞} (hu : u 0 = 0) (ν : Measure S) :
    ∫⁻ x, u (appr M f n x) ∂ν =
      ∑ c : (SimpleFunc.eapprox f n).range, u c * ν (SimpleFunc.eapprox f n ⁻¹' {c.1} ∩ spanningSets M n) := by
  have hms : ∀ c, MeasurableSet (SimpleFunc.eapprox f n ⁻¹' {c} ∩ spanningSets M n) := fun c =>
    (SimpleFunc.measurableSet_fiber _ _).inter (measurableSet_spanningSets M n)
  have hpt : ∀ x, u (appr M f n x) =
      ∑ c : (SimpleFunc.eapprox f n).range, u c * (SimpleFunc.eapprox f n ⁻¹' {c.1} ∩ spanningSets M n).indicator 1 x := by
    intro x
    by_cases hx : x ∈ spanningSets M n
    · rw [Finset.sum_eq_single (⟨SimpleFunc.eapprox f n x, SimpleFunc.mem_range_self _ x⟩ : (SimpleFunc.eapprox f n).range)]
      · simp [appr, hx]
      · intro c _ hc
        rw [indicator_of_notMem, mul_zero]
        rintro ⟨h1, _⟩
        exact hc (Subtype.ext h1.symm)
      · simp
    · simp [appr, hx, hu]
  simp_rw [hpt]
  rw [lintegral_finsetSum _ fun c _ => (measurable_one.indicator (hms _)).const_mul _]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [lintegral_const_mul _ (measurable_one.indicator (hms _)), lintegral_indicator_one (hms _)]

theorem appr_fiber_ne_top (f : S → ℝ≥0∞) (n : ℕ) (c : ℝ≥0∞) : M (SimpleFunc.eapprox f n ⁻¹' {c} ∩ spanningSets M n) ≠ ⊤ :=
  ne_top_of_le_ne_top (measure_spanningSets_lt_top M n).ne (measure_mono inter_subset_right)

end Approx

theorem aemeasurable_appr [SigmaFinite M] (h : IsPoisson N M P) (f : S → ℝ≥0∞) (n : ℕ) :
    AEMeasurable (fun ω => ∫⁻ x, appr M f n x ∂N ω) P := by
  simp_rw [lintegral_appr M f n (u := fun x => x) rfl]
  refine Finset.aemeasurable_fun_sum _ fun c _ => ?_
  exact ((h.law _ ((SimpleFunc.measurableSet_fiber _ _).inter (measurableSet_spanningSets M n))
    (appr_fiber_ne_top M f n _)).aemeasurable).const_mul _

theorem tendsto_lintegral_appr [SigmaFinite M] {f : S → ℝ≥0∞} (hf : Measurable f) (ν : Measure S) :
    Tendsto (fun n => ∫⁻ x, appr M f n x ∂ν) atTop (𝓝 (∫⁻ x, f x ∂ν)) :=
  lintegral_tendsto_of_tendsto_of_monotone (fun n => (measurable_appr M f n).aemeasurable) (.of_forall fun x => appr_mono M f x)
    (.of_forall fun x => tendsto_appr M hf x)

/-- `N(f)` is a.e. measurable. -/
theorem aemeasurable_int [SigmaFinite M] (h : IsPoisson N M P) {f : S → ℝ≥0∞} (hf : Measurable f) :
    AEMeasurable (fun ω => ∫⁻ x, f x ∂N ω) P :=
  aemeasurable_of_tendsto_metrizable_ae atTop (aemeasurable_appr h f) (.of_forall fun ω => tendsto_lintegral_appr hf (N ω))

/-- Under a probability, `E e^{-X_n} → E e^{-X}` if `X_n → X` almost surely. -/
theorem tendsto_lintegral_nexp [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ≥0∞} {Y : Ω → ℝ≥0∞} (hX : ∀ n, AEMeasurable (X n) P)
    (h : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω))) :
    Tendsto (fun n => ∫⁻ ω, nexp (X n ω) ∂P) atTop (𝓝 (∫⁻ ω, nexp (Y ω) ∂P)) := by
  refine tendsto_lintegral_of_dominated_convergence' (fun _ => 1) (fun n => measurable_nexp.comp_aemeasurable (hX n))
    (fun n => .of_forall fun ω => nexp_le_one _) (by simp) ?_
  filter_upwards [h] with ω hω
  exact (continuous_nexp.tendsto _).comp hω

/-- **Laplace functional.** -/
theorem lap [SigmaFinite M] (h : IsPoisson N M P) {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, nexp (∫⁻ x, f x ∂N ω) ∂P = nexp (∫⁻ x, (1 - nexp (f x)) ∂M) := by
  have := prob h
  have hL := tendsto_lintegral_nexp (aemeasurable_appr h f) (.of_forall fun ω => tendsto_lintegral_appr hf (N ω))
  have hR : Tendsto (fun n => ∫⁻ x, (1 - nexp (appr M f n x)) ∂M) atTop (𝓝 (∫⁻ x, (1 - nexp (f x)) ∂M)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone (fun n => ?_) (.of_forall fun x => ?_) (.of_forall fun x => ?_)
    · exact (measurable_const.sub (measurable_nexp.comp (measurable_appr M f n))).aemeasurable
    · exact fun m n hmn => tsub_le_tsub_left (nexp_antitone (appr_mono M f x hmn)) 1
    · exact ENNReal.Tendsto.sub tendsto_const_nhds ((continuous_nexp.tendsto _).comp (tendsto_appr M hf x)) (.inl ENNReal.one_ne_top)
  refine tendsto_nhds_unique hL (((continuous_nexp.tendsto _).comp hR).congr fun n => ?_)
  simp only [Function.comp]
  rw [lintegral_appr M f n (u := fun c => 1 - nexp c) (by simp)]
  simp_rw [lintegral_appr M f n (u := fun x => x) rfl]
  refine (lap_sets h (fun c => (SimpleFunc.measurableSet_fiber _ _).inter (measurableSet_spanningSets M n))
    (fun c => appr_fiber_ne_top M f n _) (fun c d hcd => ?_) _).symm
  refine Set.disjoint_left.2 fun x hx hy => hcd (Subtype.ext ?_)
  exact hx.1.symm.trans hy.1

/-- **The converse**: this Laplace functional makes `N` Poisson. -/
theorem of_lap (hN : ∀ A, MeasurableSet A → M A ≠ ⊤ → AEMeasurable (fun ω => N ω A) P)
    (h : ∀ f : S → ℝ≥0∞, Measurable f → ∫⁻ ω, nexp (∫⁻ x, f x ∂N ω) ∂P = nexp (∫⁻ x, (1 - nexp (f x)) ∂M)) : IsPoisson N M P := by
  have hP : IsProbabilityMeasure P := ⟨by simpa using h (fun _ => 0) measurable_const⟩
  have key : ∀ (n : ℕ) (A : Fin n → Set S), (∀ i, MeasurableSet (A i)) → (∀ i, M (A i) ≠ ⊤) → Pairwise (Function.onFun Disjoint A) →
      P.map (fun ω i => N ω (A i)) = Measure.pi fun i => poiE (M (A i)).toNNReal := by
    intro n A hA hM hd
    have hm : AEMeasurable (fun ω i => N ω (A i)) P := aemeasurable_pi_iff.2 fun i => hN _ (hA i) (hM i)
    have : IsFiniteMeasure (P.map fun ω i => N ω (A i)) := Measure.isFiniteMeasure_map _ _
    refine ext_pi fun k => ?_
    have hg : Measurable fun x : Fin n → ℝ≥0∞ => nexp (∑ i, k i * x i) := by fun_prop
    rw [lintegral_map' hg.aemeasurable hm]
    have h1 := h (fun x => ∑ i, (k i : ℝ≥0∞) * (A i).indicator 1 x)
      (Finset.measurable_fun_sum _ fun i _ => (measurable_one.indicator (hA i)).const_mul _)
    have h2 : ∀ (ν : Measure S) (c : Fin n → ℝ≥0∞), ∫⁻ x, ∑ i, c i * (A i).indicator 1 x ∂ν = ∑ i, c i * ν (A i) := by
      intro ν c
      rw [lintegral_finsetSum _ fun i _ => (measurable_one.indicator (hA i)).const_mul _]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [lintegral_const_mul _ (measurable_one.indicator (hA i)), lintegral_indicator_one (hA i)]
    have h3 : ∀ x, 1 - nexp (∑ i, (k i : ℝ≥0∞) * (A i).indicator 1 x) = ∑ i, (1 - nexp (k i)) * (A i).indicator 1 x := by
      intro x
      by_cases hx : ∃ j, x ∈ A j
      · obtain ⟨j, hj⟩ := hx
        have h0 : ∀ i, i ≠ j → x ∉ A i := fun i hi hxi => Set.disjoint_left.1 (hd hi) hxi hj
        rw [Finset.sum_eq_single j (fun i _ hi => by simp [h0 i hi]) (by simp),
          Finset.sum_eq_single j (fun i _ hi => by simp [h0 i hi]) (by simp)]
        simp [hj]
      · push Not at hx
        simp [hx]
    simp_rw [h3, h2] at h1
    rw [h1]
    simp_rw [nexp_sum]
    rw [lintegral_pi_prod (fun i => poiE (M (A i)).toNNReal) (f := fun i x => nexp (k i * x)) fun i => by fun_prop]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [lintegral_nexp_poiE, ENNReal.coe_toNNReal (hM i)]
  constructor
  · intro A hA hM
    refine ⟨hN A hA hM, ?_⟩
    have h1 := key 1 (fun _ => A) (fun _ => hA) (fun _ => hM) fun i j hij => absurd (Subsingleton.elim i j) hij
    have h2 := congrArg (Measure.map fun v : Fin 1 → ℝ≥0∞ => v 0) h1
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply 0).aemeasurable
      (aemeasurable_pi_iff.2 fun _ => hN _ hA hM)] at h2
    exact h2.trans (measurePreserving_eval (fun _ : Fin 1 => poiE (M A).toNNReal) 0).map_eq
  · intro n A hA hM hd
    rw [iIndepFun_iff_map_fun_eq_pi_map fun i => hN _ (hA i) (hM i), key n A hA hM hd]
    congr 1
    funext i
    have h1 := key 1 (fun _ => A i) (fun _ => hA i) (fun _ => hM i) fun i j hij => absurd (Subsingleton.elim i j) hij
    have h2 := congrArg (Measure.map fun v : Fin 1 → ℝ≥0∞ => v 0) h1
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply 0).aemeasurable
      (aemeasurable_pi_iff.2 fun _ => hN _ (hA i) (hM i))] at h2
    exact (h2.trans (measurePreserving_eval (fun _ : Fin 1 => poiE (M (A i)).toNNReal) 0).map_eq).symm

end MoT.POIA
