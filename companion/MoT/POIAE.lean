import MoT.POIAD

/-!
# First moment, measurability as a random measure, real Laplace functional, a probability space in `Type`
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped NNReal ENNReal Real

namespace MoT.POIA

variable {Ω S : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace S] {N : Ω → Measure S} {M : Measure S} {P : Measure Ω}

/-- Mean of a Poisson number. -/
theorem lintegral_id_poiE (r : ℝ≥0) : ∫⁻ x, x ∂poiE r = r := by
  rw [lintegral_map measurable_id' measurable_from_nat, lintegral_countable', tsum_eq_zero_add' ENNReal.summable]
  have h1 : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ≥0∞) * poissonMeasure r {k + 1} = r * poissonMeasure r {k} := by
    intro k
    rw [poissonMeasure_singleton, poissonMeasure_singleton, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul r.coe_nonneg]
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring
  simp_rw [h1]
  rw [ENNReal.tsum_mul_left]
  have h2 : ∑' k : ℕ, poissonMeasure r {k} = 1 := by
    rw [← measure_univ (μ := poissonMeasure r), ← lintegral_one, lintegral_countable']
    simp
  simp [h2]

/-- Mean count on a set of finite intensity. -/
theorem mean_set (h : IsPoisson N M P) {A : Set S} (hA : MeasurableSet A) (hM : M A ≠ ⊤) : ∫⁻ ω, N ω A ∂P = M A := by
  have h1 := h.law A hA hM
  have h2 := lintegral_map' (f := fun x : ℝ≥0∞ => x) measurable_id'.aemeasurable h1.aemeasurable
  rw [← h2, h1.map_eq, lintegral_id_poiE, ENNReal.coe_toNNReal hM]

/-- Campbell's formula. -/
theorem campbell [SigmaFinite M] (h : IsPoisson N M P) {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ∫⁻ x, f x ∂N ω ∂P = ∫⁻ x, f x ∂M := by
  have h1 : ∀ n, ∫⁻ ω, ∫⁻ x, appr M f n x ∂N ω ∂P = ∫⁻ x, appr M f n x ∂M := by
    intro n
    simp_rw [lintegral_appr M f n (u := fun x => x) rfl]
    have hms : ∀ c : (SimpleFunc.eapprox f n).range, MeasurableSet (SimpleFunc.eapprox f n ⁻¹' {c.1} ∩ spanningSets M n) := fun c =>
      (SimpleFunc.measurableSet_fiber _ _).inter (measurableSet_spanningSets M n)
    rw [lintegral_finsetSum' _ fun c _ => ((h.law _ (hms c) (appr_fiber_ne_top M f n _)).aemeasurable).const_mul _]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [lintegral_const_mul'' _ (h.law _ (hms c) (appr_fiber_ne_top M f n _)).aemeasurable, mean_set h (hms c) (appr_fiber_ne_top M f n _)]
  have h2 : Tendsto (fun n => ∫⁻ ω, ∫⁻ x, appr M f n x ∂N ω ∂P) atTop (𝓝 (∫⁻ ω, ∫⁻ x, f x ∂N ω ∂P)) :=
    lintegral_tendsto_of_tendsto_of_monotone (aemeasurable_appr h f)
      (.of_forall fun ω m n hmn => lintegral_mono fun x => appr_mono M f x hmn) (.of_forall fun ω => tendsto_lintegral_appr hf (N ω))
  exact tendsto_nhds_unique (h2.congr h1) (tendsto_lintegral_appr hf M)

/-- Almost surely all the sets `spanningSets M j` have finite counts. -/
theorem ae_span_lt_top [SigmaFinite M] (h : IsPoisson N M P) : ∀ᵐ ω ∂P, ∀ j, N ω (spanningSets M j) < ⊤ := by
  refine ae_all_iff.2 fun j => ?_
  filter_upwards [natCast_aux h (measurableSet_spanningSets M j) (measure_spanningSets_lt_top M j).ne] with ω ⟨k, hk⟩
  rw [hk]
  exact ENNReal.natCast_lt_top k

/-- For countably generated `S`, a Poisson random measure is a.e. measurable. -/
theorem aem [MeasurableSpace.CountablyGenerated S] [SigmaFinite M] (h : IsPoisson N M P) : AEMeasurable N P := by
  classical
  let b : Set (Set S) := MeasurableSpace.countableGeneratingSet S
  let C : Set (Set S) := generateSetAlgebra b
  have hC : C.Countable := countable_generateSetAlgebra MeasurableSpace.countable_countableGeneratingSet
  have hCalg : IsSetAlgebra C := isSetAlgebra_generateSetAlgebra
  have hCgen : ‹MeasurableSpace S› = MeasurableSpace.generateFrom C := by
    rw [generateFrom_generateSetAlgebra_eq]
    exact MeasurableSpace.generateFrom_countableGeneratingSet.symm
  have hCm : ∀ A ∈ C, MeasurableSet A := fun A hA => by
    rw [hCgen]
    exact MeasurableSpace.measurableSet_generateFrom hA
  have hB := measurableSet_spanningSets M
  have := hC.to_subtype
  have hm : ∀ (j : ℕ) (A : C), AEMeasurable (fun ω => N ω (A.1 ∩ spanningSets M j)) P := fun j A =>
    (h.law _ ((hCm _ A.2).inter (hB j))
      (ne_top_of_le_ne_top (measure_spanningSets_lt_top M j).ne (measure_mono inter_subset_right))).aemeasurable
  have hgood : ∀ᵐ ω ∂P, (∀ (j : ℕ) (A : C), N ω (A.1 ∩ spanningSets M j) = (hm j A).mk _ ω) ∧ ∀ j, N ω (spanningSets M j) < ⊤ :=
    (ae_all_iff.2 fun j => ae_all_iff.2 fun A => (hm j A).ae_eq_mk).and (ae_span_lt_top h)
  obtain ⟨G, hGsub, hGm, hG0⟩ := (ae_iff.1 hgood : _) |> exists_measurable_superset_of_null
  let N' : Ω → Measure S := fun ω => if ω ∈ G then 0 else N ω
  have hgd : ∀ ω ∉ G, (∀ (j : ℕ) (A : C), N ω (A.1 ∩ spanningSets M j) = (hm j A).mk _ ω) ∧ ∀ j, N ω (spanningSets M j) < ⊤ :=
    fun ω hω => by
      by_contra hc
      exact hω (hGsub hc)
  have hN'j : ∀ j, Measurable fun ω => (N' ω).restrict (spanningSets M j) := by
    intro j
    have hfin : ∀ ω, IsFiniteMeasure ((N' ω).restrict (spanningSets M j)) := fun ω => ⟨by
      rw [Measure.restrict_apply_univ]
      by_cases hω : ω ∈ G
      · simp [N', hω]
      · simpa [N', hω] using (hgd ω hω).2 j⟩
    have hbasic : ∀ A ∈ C, Measurable fun ω => (N' ω).restrict (spanningSets M j) A := by
      intro A hA
      have h1 : (fun ω => (N' ω).restrict (spanningSets M j) A) = fun ω => if ω ∈ G then 0 else (hm j ⟨A, hA⟩).mk _ ω := by
        funext ω
        rw [Measure.restrict_apply (hCm A hA)]
        by_cases hω : ω ∈ G
        · simp [N', hω]
        · simp only [N', hω, ite_false]
          exact (hgd ω hω).1 j ⟨A, hA⟩
      rw [h1]
      exact Measurable.ite hGm measurable_const (hm j ⟨A, hA⟩).measurable_mk
    exact Measurable.measure_of_isPiSystem hCgen (fun A hA B hB _ => hCalg.inter_mem hA hB) hbasic (hbasic _ hCalg.univ_mem)
  refine ⟨N', ?_, ?_⟩
  · refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have h1 : (fun ω => N' ω A) = fun ω => ⨆ j, (N' ω).restrict (spanningSets M j) A := by
      funext ω
      simp only [Measure.restrict_apply hA]
      rw [← Monotone.measure_iUnion fun a b hab => inter_subset_inter_right _ (monotone_spanningSets M hab), ← inter_iUnion,
        iUnion_spanningSets, inter_univ]
    rw [h1]
    exact Measurable.iSup fun j => (Measure.measurable_coe hA).comp (hN'j j)
  · have h1 : ∀ᵐ ω ∂P, ω ∉ G := measure_eq_zero_iff_ae_notMem.1 hG0
    filter_upwards [h1] with ω hω
    simp [N', hω]

/-- The Laplace functional in real numbers. -/
theorem lap_real [SigmaFinite M] (h : IsPoisson N M P) {f : S → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hM : Integrable (fun x => 1 - Real.exp (-f x)) M) :
    ∫ ω, Real.exp (-∫ x, f x ∂N ω) ∂P = Real.exp (-∫ x, (1 - Real.exp (-f x)) ∂M) := by
  have hF : Measurable fun x => ENNReal.ofReal (f x) := hf.ennreal_ofReal
  have h0 : ∀ x, 0 ≤ 1 - Real.exp (-f x) := fun x => by simpa using hf0 x
  have h1 : ∀ x, 1 - nexp (ENNReal.ofReal (f x)) = ENNReal.ofReal (1 - Real.exp (-f x)) := fun x => by
    rw [nexp_ofReal (hf0 x), ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one]
  have hfin : ∫⁻ x, (1 - nexp (ENNReal.ofReal (f x))) ∂M ≠ ⊤ := by
    simp_rw [h1]
    exact ((hasFiniteIntegral_iff_ofReal (.of_forall h0)).1 hM.2).ne
  have h2 : ∀ᵐ ω ∂P, Real.exp (-∫ x, f x ∂N ω) = (nexp (∫⁻ x, ENNReal.ofReal (f x) ∂N ω)).toReal := by
    filter_upwards [finite_aux h hF (fun x => ENNReal.ofReal_ne_top) hfin] with ω hω
    rw [toReal_nexp hω.ne, integral_eq_lintegral_of_nonneg_ae (.of_forall hf0) hf.aestronglyMeasurable]
  have h3 : AEMeasurable (fun ω => nexp (∫⁻ x, ENNReal.ofReal (f x) ∂N ω)) P := measurable_nexp.comp_aemeasurable (aemeasurable_int h hF)
  rw [integral_congr_ae h2, integral_toReal h3
    (.of_forall fun ω => (nexp_ne_top _).lt_top), lap h hF, toReal_nexp hfin,
    integral_eq_lintegral_of_nonneg_ae (.of_forall h0) hM.1]
  simp_rw [h1]

/-- Existence on a space in `Type`. -/
theorem exists_type [StandardBorelSpace S] (M : Measure S) [SigmaFinite M] :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P : Measure Ω') (N : Ω' → Measure S), IsProbabilityMeasure P ∧ Measurable N ∧
      IsPoisson N M P := by
  obtain ⟨φ, hφ⟩ := exists_measurableEmbedding_real S
  let e : S ≃ᵐ range φ := hφ.equivRange
  have : SigmaFinite (M.map e) := e.sigmaFinite_map
  obtain ⟨Ω', m, P, N, hP, hN, h⟩ := exists_aux (M.map e)
  refine ⟨Ω', m, P, fun ω => (N ω).map e.symm, hP, (Measure.measurable_map _ e.symm.measurable).comp hN, ?_⟩
  have h1 := image h e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map] at h1

end MoT.POIA
