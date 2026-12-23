import IGBlueprint.Lib.ExtMillerWuSys
import InteractingSLE.Spec.Sec2.OneForceLaw
import InteractingSLE.Spec.Sec2.T24BrPullback
import QuantumZipper.Proofs.RS.TransienceCanon

/-!
# Miller–Wu, boundary dimension: the zero-one law at time `0⁺`

An event in every `σ(B_r : r ≤ t)`, `t > 0`, has probability `0` or `1`, and the same on a conull
measurable subset with the traced filtration.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open InteractingSLE
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}

theorem marg_eq (hB : IsPreBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous (B · ω)) (hB0 : ∀ ω, B 0 ω = 0) {E : Set Ω} (hEm : MeasurableSet E)
    (hE : ∀ t : ℝ≥0, 0 < t → MeasurableSet[Bessel.natFilt hBm t] E) (I : Finset ℝ≥0) :
    (P.restrict E).map (fun ω (i : I) => B i ω) =
      (P E) • P.map (fun ω (i : I) => B i ω) := by
  have hm : Measurable (fun ω (i : I) => B i ω) := Measurable.of_eval fun i => hBm i
  have hf1 : IsFiniteMeasure ((P.restrict E).map (fun ω (i : I) => B i ω)) := inferInstance
  have hf2 : IsFiniteMeasure ((P E) • P.map (fun ω (i : I) => B i ω)) :=
    Measure.smul_finite _ (measure_ne_top _ _)
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  have hfm : StronglyMeasurable f := f.continuous.stronglyMeasurable
  rw [integral_map hm.aemeasurable hfm.aestronglyMeasurable, integral_smul_measure,
    integral_map hm.aemeasurable hfm.aestronglyMeasurable]
  let e : ℕ → ℝ≥0 := fun n => ((n : ℝ≥0) + 1)⁻¹
  have he0 : ∀ n, 0 < e n := fun n => by positivity
  have hel : Tendsto e atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    rw [← NNReal.tendsto_coe]
    simpa [e] using this
  let Y : ℕ → Ω → (I → ℝ) := fun n ω i => B (e n + i) ω - B (e n) ω
  have hYm : ∀ n, Measurable (Y n) := fun n =>
    Measurable.of_eval fun i => (hBm _).sub (hBm _)
  have hYl : ∀ ω, Tendsto (fun n => Y n ω) atTop (𝓝 fun i : I => B i ω) := fun ω => by
    rw [tendsto_pi_nhds]
    intro i
    have h1 : Tendsto (fun n => B (e n + i) ω) atTop (𝓝 (B (0 + i) ω)) :=
      ((hBc ω).tendsto _).comp (hel.add_const _)
    have h2 : Tendsto (fun n => B (e n) ω) atTop (𝓝 (B 0 ω)) := ((hBc ω).tendsto _).comp hel
    simpa [hB0] using h1.sub h2
  have hlim : ∀ Q : Measure Ω, IsFiniteMeasure Q →
      Tendsto (fun n => ∫ ω, f (Y n ω) ∂Q) atTop (𝓝 (∫ ω, f (fun i : I => B i ω) ∂Q)) := by
    intro Q hQ
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) (fun n => ?_)
      (integrable_const _) (fun n => ae_of_all _ fun ω => f.norm_coe_le_norm _)
      (ae_of_all _ fun ω => (f.continuous.tendsto _).comp (hYl ω))
    exact (hfm.comp_measurable (hYm n)).aestronglyMeasurable
  have hind : ∀ n, ∫ ω, f (Y n ω) ∂(P.restrict E) = (P E).toReal * ∫ ω, f (Y n ω) ∂P := by
    intro n
    have h := QuantumZipper.StrongMarkov.indep_shift_of_le_past hB
      (𝓕 := Bessel.natFilt hBm) (Bessel.natFilt_le_past hBm) (e n)
    have hYs : Measurable[MeasurableSpace.comap
        (QuantumZipper.StrongMarkov.smPath B (fun _ => e n)) MeasurableSpace.pi] (Y n) := by
      have h1 : Measurable (fun (p : ℝ≥0 → ℝ) (i : I) => p i) :=
        Measurable.of_eval fun i => measurable_pi_apply _
      exact h1.comp (comap_measurable _)
    have hi : IndepFun (E.indicator fun _ => (1 : ℝ)) (fun ω => f (Y n ω)) P := by
      rw [IndepFun_iff_Indep]
      refine indep_of_indep_of_le_left (indep_of_indep_of_le_right h ?_) ?_
      · exact measurable_iff_comap_le.1 (f.continuous.measurable.comp hYs)
      · exact measurable_iff_comap_le.1 (measurable_const.indicator (hE _ (he0 n)))
    have h2 := hi.integral_fun_mul_eq_mul_integral
      ((measurable_const.indicator hEm).aestronglyMeasurable)
      (hfm.comp_measurable (hYm n)).aestronglyMeasurable
    rw [integral_indicator_const _ hEm, smul_eq_mul, mul_one] at h2
    rw [← measureReal_def, ← h2, ← integral_indicator hEm]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases hω : ω ∈ E <;> simp [hω]
  have hA := hlim (P.restrict E) inferInstance
  simp_rw [hind] at hA
  exact tendsto_nhds_unique hA ((hlim P inferInstance).const_mul _)

/-- **Zero-one law at time `0⁺`** for the natural filtration of a Brownian motion. -/
theorem natFilt_zero_one (hB : IsPreBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous (B · ω)) (hB0 : ∀ ω, B 0 ω = 0) {E : Set Ω}
    (hE : ∀ t : ℝ≥0, 0 < t → MeasurableSet[Bessel.natFilt hBm t] E) : P E = 0 ∨ P E = 1 := by
  have hEm : MeasurableSet E := (Bessel.natFilt hBm).le 1 _ (hE 1 one_pos)
  have hp : Measurable (fun ω (r : ℝ≥0) => B r ω) := Measurable.of_eval hBm
  have hf2 : IsFiniteMeasure ((P E) • P.map (fun ω (r : ℝ≥0) => B r ω)) :=
    Measure.smul_finite _ (measure_ne_top _ _)
  have hr : ∀ I : Finset ℝ≥0, Measurable (I.restrict : (ℝ≥0 → ℝ) → (I → ℝ)) := fun I =>
    Finset.measurable_restrict I
  have heq : (P.restrict E).map (fun ω (r : ℝ≥0) => B r ω) =
      (P E) • P.map (fun ω (r : ℝ≥0) => B r ω) := by
    have hfin : ∀ I : Finset ℝ≥0, IsFiniteMeasure ((P E) • P.map (fun ω (i : I) => B i ω)) :=
      fun I => Measure.smul_finite _ (measure_ne_top _ _)
    refine IsProjectiveLimit.unique
      (P := fun I : Finset ℝ≥0 => (P E) • P.map (fun ω (i : I) => B i ω)) ?_ ?_
    · intro I
      rw [Measure.map_map (hr I) hp]
      exact marg_eq hB hBm hBc hB0 hEm hE I
    · intro I
      rw [Measure.map_smul, Measure.map_map (hr I) hp]
      · rfl
      · exact (hr I).aemeasurable
  obtain ⟨S, hS, hSE⟩ : MeasurableSet[MeasurableSpace.comap (fun ω (r : ℝ≥0) => B r ω)
      MeasurableSpace.pi] E := by
    refine (Bessel.natFilt_le_past hBm 1).trans ?_ _ (hE 1 one_pos)
    refine measurable_iff_comap_le.1 ?_
    have h1 : Measurable (fun (p : ℝ≥0 → ℝ) (i : Iic (1 : ℝ≥0)) => p i) :=
      Measurable.of_eval fun i => measurable_pi_apply _
    exact h1.comp (comap_measurable _)
  have h := congrArg (fun μ => μ S) heq
  simp only [Measure.smul_apply, smul_eq_mul] at h
  rw [Measure.map_apply hp hS, Measure.map_apply hp hS, hSE, Measure.restrict_apply hEm,
    inter_self] at h
  by_cases h0 : P E = 0
  · exact Or.inl h0
  · refine Or.inr ?_
    have := (ENNReal.mul_right_inj h0 (measure_ne_top P E)).1 ((mul_one (P E)).trans h)
    exact this.symm

omit [IsProbabilityMeasure P] in
/-- The zero-one law passes to a conull measurable subset. -/
theorem zero_one_subtype {𝓕 : Filtration ℝ≥0 mΩ}
    (h01 : ∀ E : Set Ω, (∀ t : ℝ≥0, 0 < t → MeasurableSet[𝓕 t] E) → P E = 0 ∨ P E = 1)
    {G : Set Ω} (hG : MeasurableSet G) (hGae : ∀ᵐ ω ∂P, ω ∈ G) (E : Set G)
    (hE : ∀ t : ℝ≥0, 0 < t →
      MeasurableSet[Sec2.T24Bridge.pullbackFiltration 𝓕 ((↑) : G → Ω) measurable_subtype_coe t] E) :
    P.comap ((↑) : G → Ω) E = 0 ∨ P.comap ((↑) : G → Ω) E = 1 := by
  let e : ℕ → ℝ≥0 := fun n => ((n : ℝ≥0) + 1)⁻¹
  have he0 : ∀ n, 0 < e n := fun n => by positivity
  have hanti : Antitone e := fun m n hmn => by
    have : (m : ℝ≥0) ≤ n := by exact_mod_cast hmn
    exact inv_anti₀ (by positivity) (by gcongr)
  have hel : Tendsto e atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    rw [← NNReal.tendsto_coe]
    simpa [e] using this
  have hc : ∀ n, ∃ S : Set Ω, MeasurableSet[𝓕 (e n)] S ∧ ((↑) : G → Ω) ⁻¹' S = E :=
    fun n => hE _ (he0 n)
  choose S hS hSE using hc
  let L : Set Ω := {ω | ∃ N, ∀ n, N ≤ n → ω ∈ S n}
  have hLE : ((↑) : G → Ω) ⁻¹' L = E := by
    ext g
    constructor
    · rintro ⟨N, hN⟩
      have := hN N le_rfl
      rw [← hSE N]; exact this
    · intro hg
      refine ⟨0, fun n _ => ?_⟩
      rw [← hSE n] at hg; exact hg
  have hL : ∀ t : ℝ≥0, 0 < t → MeasurableSet[𝓕 t] L := by
    intro t ht
    obtain ⟨M, hM⟩ := (hel.eventually (gt_mem_nhds ht)).exists
    have hLM : L = ⋃ N : ℕ, ⋂ n : ℕ, S (max (max N M) n) := by
      ext ω
      simp only [L, Set.mem_ofPred_eq, mem_iUnion, mem_iInter]
      constructor
      · rintro ⟨N, hN⟩
        exact ⟨N, fun n => hN _ ((le_max_left _ _).trans (le_max_left _ _))⟩
      · rintro ⟨N, hN⟩
        refine ⟨max N M, fun n hn => ?_⟩
        have := hN n
        rwa [max_eq_right hn] at this
    rw [hLM]
    refine @MeasurableSet.iUnion _ _ (𝓕 t) _ _ fun N => @MeasurableSet.iInter _ _ (𝓕 t) _ _ fun n => ?_
    exact 𝓕.mono ((hanti ((le_max_right N M).trans (le_max_left _ n))).trans hM.le) _ (hS _)
  have hLm : MeasurableSet L := 𝓕.le 1 _ (hL 1 one_pos)
  have hmp := Sec2.T24Bridge.measurePreserving_conull_subtype hG hGae
  rw [← hLE, hmp.measure_preimage hLm.nullMeasurableSet]
  exact h01 L hL

end IGBlueprint.Lib.ExtMillerWu
