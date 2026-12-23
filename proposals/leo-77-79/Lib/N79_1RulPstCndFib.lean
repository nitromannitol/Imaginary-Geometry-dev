import IGBlueprint.Lib.N79_1RulLawKer
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.SetAlgebra

/-!
# `CondStep`: from events of a countable algebra to the fibres

`approx`: an inequality between two integrals on the events of an algebra holds on all events. `fibre`: if an integral over an event of `(ℓ, S)` is at
most the integral of `H`, for the events of a countable algebra, then for almost every value of `ℓ` the conditional integral is zero on every event of
`S` on which `H` is zero.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N79_1RulPst

variable {Ω Y X : Type} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace X]

theorem set_lim {μ : Measure Ω} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Ω → V} (hg : Integrable g μ) {A : ℕ → Set Ω} {B : Set Ω}
    (hA : ∀ n, MeasurableSet (A n)) (hB : MeasurableSet B) (h : Tendsto (fun n => μ (symmDiff (A n) B)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω in A n, g ω ∂μ) atTop (𝓝 (∫ ω in B, g ω ∂μ)) := by
  have h1 : Tendsto (fun n => ∫ ω in A n \ B, g ω ∂μ) atTop (𝓝 0) :=
    hg.tendsto_setIntegral_nhds_zero (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun n => measure_mono subset_union_left)
  have h2 : Tendsto (fun n => ∫ ω in B \ A n, g ω ∂μ) atTop (𝓝 0) :=
    hg.tendsto_setIntegral_nhds_zero (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun n => measure_mono subset_union_right)
  have h3 : ∀ n, ∫ ω in A n, g ω ∂μ = ∫ ω in B, g ω ∂μ - ∫ ω in B \ A n, g ω ∂μ + ∫ ω in A n \ B, g ω ∂μ := fun n => by
    rw [← integral_inter_add_sdiff hB hg.integrableOn (s := A n), ← integral_inter_add_sdiff (hA n) hg.integrableOn (s := B), inter_comm B]
    abel
  simp_rw [h3]
  simpa using (tendsto_const_nhds.sub h2).add h1

/-- **From an algebra to all events.** -/
theorem approx {μ : Measure Ω} [IsFiniteMeasure μ] {S : Ω → Y} (hS : Measurable S) {𝒜 : Set (Set Y)} (ha : IsSetAlgebra 𝒜)
    (hgen : ‹MeasurableSpace Y› = MeasurableSpace.generateFrom 𝒜) {g : Ω → ℂ} {H : Ω → ℝ} (hg : Integrable g μ) (hH : Integrable H μ)
    (h : ∀ E ∈ 𝒜, ‖∫ ω in S ⁻¹' E, g ω ∂μ‖ ≤ ∫ ω in S ⁻¹' E, H ω ∂μ) {E : Set Y} (hE : MeasurableSet E) :
    ‖∫ ω in S ⁻¹' E, g ω ∂μ‖ ≤ ∫ ω in S ⁻¹' E, H ω ∂μ := by
  have hm : ∀ E ∈ 𝒜, MeasurableSet E := fun E hE => hgen ▸ MeasurableSpace.measurableSet_generateFrom hE
  have h1 : ∀ n : ℕ, ∃ t ∈ 𝒜, μ.map S (symmDiff t E) < ((n : ℝ≥0∞) + 1)⁻¹ := fun n =>
    exists_measure_symmDiff_lt_of_generateFrom_isSetRing ha.isSetRing
      ⟨{univ}, countable_singleton _, by simpa using ha.univ_mem, by simp⟩ hgen hE (by simp)
  choose t ht htE using h1
  have h2 : Tendsto (fun n => μ (symmDiff (S ⁻¹' t n) (S ⁻¹' E))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
      refine (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
      simp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le) fun n => ?_
    have h3 := htE n
    rw [Measure.map_apply hS ((hm _ (ht n)).symmDiff hE)] at h3
    exact h3.le
  exact le_of_tendsto_of_tendsto (set_lim hg (fun n => hS (hm _ (ht n))) (hS hE) h2).norm (set_lim hH (fun n => hS (hm _ (ht n))) (hS hE) h2)
    (.of_forall fun n => h _ (ht n))

/-- A countable algebra which generates. -/
theorem exists_alg (Y : Type) [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y] :
    ∃ 𝒜 : Set (Set Y), 𝒜.Countable ∧ IsSetAlgebra 𝒜 ∧ ‹MeasurableSpace Y› = MeasurableSpace.generateFrom 𝒜 :=
  ⟨generateSetAlgebra (MeasurableSpace.countableGeneratingSet Y), countable_generateSetAlgebra (MeasurableSpace.countable_countableGeneratingSet),
    isSetAlgebra_generateSetAlgebra, by rw [generateFrom_generateSetAlgebra_eq, MeasurableSpace.generateFrom_countableGeneratingSet]⟩

variable [MeasurableSpace.CountablyGenerated Y]

/-- **From the events of the pair to the fibres.** -/
theorem fibre {Q : Measure Ω} [IsFiniteMeasure Q] {ℓ : Ω → X} (hℓ : Measurable ℓ) {S : Ω → Y} (hS : Measurable S) {κ : Kernel X Ω} [IsMarkovKernel κ]
    (hκ : Q.map (fun ω => (ℓ ω, ω)) = (Q.map ℓ) ⊗ₘ κ) {𝒜 : Set (Set (X × Y))} (ha : IsSetAlgebra 𝒜)
    (hgen : (inferInstance : MeasurableSpace (X × Y)) = MeasurableSpace.generateFrom 𝒜) {g : Ω → ℂ} {H : Ω → ℝ} {C : ℝ} (hg : Measurable g)
    (hH : Measurable H) (hgC : ∀ ω, ‖g ω‖ ≤ C) (hHC : ∀ ω, ‖H ω‖ ≤ C)
    (h : ∀ E ∈ 𝒜, ‖∫ ω in {ω | (ℓ ω, S ω) ∈ E}, g ω ∂Q‖ ≤ ∫ ω in {ω | (ℓ ω, S ω) ∈ E}, H ω ∂Q) :
    ∀ᵐ x ∂Q.map ℓ, ∀ E, MeasurableSet E → (∀ᵐ ω ∂κ x, S ω ∈ E → H ω = 0) → ∫ ω in S ⁻¹' E, g ω ∂κ x = 0 := by
  have ig : Integrable g Q := .of_bound hg.aestronglyMeasurable C (.of_forall hgC)
  have iH : Integrable H Q := .of_bound hH.aestronglyMeasurable C (.of_forall hHC)
  have ig' : ∀ x, Integrable g (κ x) := fun x => .of_bound hg.aestronglyMeasurable C (.of_forall hgC)
  have iH' : ∀ x, Integrable H (κ x) := fun x => .of_bound hH.aestronglyMeasurable C (.of_forall hHC)
  have h1 : ∀ E, MeasurableSet E → ‖∫ ω in {ω | (ℓ ω, S ω) ∈ E}, g ω ∂Q‖ ≤ ∫ ω in {ω | (ℓ ω, S ω) ∈ E}, H ω ∂Q := fun E hE =>
    approx (S := fun ω => (ℓ ω, S ω)) (hℓ.prodMk hS) ha hgen ig iH h hE
  have dis : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
      {f : Ω → V}, Measurable f → (∀ ω, ‖f ω‖ ≤ C) → ∀ F E, MeasurableSet F → MeasurableSet E →
      ∫ ω in {ω | (ℓ ω, S ω) ∈ F ×ˢ E}, f ω ∂Q = ∫ x in F, ∫ ω in S ⁻¹' E, f ω ∂κ x ∂Q.map ℓ := by
    intro V _ _ _ _ _ _ f hf hfC F E hF hE
    have hm : Measurable fun z : X × Ω => f z.2 := hf.comp measurable_snd
    have e := Measure.setIntegral_compProd (μ := Q.map ℓ) (κ := κ) (f := fun z : X × Ω => f z.2) hF (hS hE)
      (Integrable.of_bound hm.aestronglyMeasurable C (.of_forall fun z => hfC _)).integrableOn
    rw [← hκ, setIntegral_map (hF.prod (hS hE)) hm.aestronglyMeasurable (show AEMeasurable (fun ω => (ℓ ω, ω)) Q from (hℓ.prodMk measurable_id).aemeasurable)] at e
    exact e
  have bd : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : Ω → V}, (∀ ω, ‖f ω‖ ≤ C) → ∀ (E : Set Ω) x, ‖∫ ω in E, f ω ∂κ x‖ ≤ C := by
    intro V _ _ f hfC E x
    have hC : 0 ≤ C := by
      obtain ⟨ω⟩ : Nonempty Ω := (κ x).nonempty_of_neZero
      exact (norm_nonneg _).trans (hfC ω)
    refine (norm_integral_le_of_norm_le_const (C := C) (.of_forall hfC)).trans (mul_le_of_le_one_right hC ?_)
    rw [measureReal_restrict_apply_univ]; exact measureReal_le_one
  have mi : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
      {f : Ω → V}, Measurable f → ∀ E, MeasurableSet E → StronglyMeasurable fun x => ∫ ω in S ⁻¹' E, f ω ∂κ x := by
    intro V _ _ _ _ _ _ f hf E hE
    have : (fun x => ∫ ω in S ⁻¹' E, f ω ∂κ x) = fun x => ∫ ω, (S ⁻¹' E).indicator f ω ∂κ x := by
      funext x; rw [integral_indicator (hS hE)]
    rw [this]
    exact (hf.indicator (hS hE)).stronglyMeasurable.integral_kernel
  obtain ⟨ℬ, b1, b2, b3⟩ := exists_alg Y
  have hBm : ∀ E ∈ ℬ, MeasurableSet E := fun E hE => b3 ▸ MeasurableSpace.measurableSet_generateFrom hE
  -- the inequality for real parts in one direction
  have part : ∀ E ∈ ℬ, ∀ c : ℂ, ‖c‖ ≤ 1 → ∀ᵐ x ∂Q.map ℓ, (c * ∫ ω in S ⁻¹' E, g ω ∂κ x).re ≤ ∫ ω in S ⁻¹' E, H ω ∂κ x := fun E hE c hc => by
    have hE' := hBm E hE
    have m1 := mi hg E hE'
    have m2 := mi hH E hE'
    have i1 : Integrable (fun x => c * ∫ ω in S ⁻¹' E, g ω ∂κ x) (Q.map ℓ) :=
      (Integrable.of_bound m1.aestronglyMeasurable C (.of_forall fun x => bd hgC _ x)).const_mul c
    have i2 : Integrable (fun x => ∫ ω in S ⁻¹' E, H ω ∂κ x) (Q.map ℓ) :=
      .of_bound m2.aestronglyMeasurable C (.of_forall fun x => bd hHC _ x)
    refine ae_le_of_forall_setIntegral_le i1.re i2 fun F hF _ => ?_
    have e1 : ∫ x in F, RCLike.re (c * ∫ ω in S ⁻¹' E, g ω ∂κ x) ∂Q.map ℓ = (c * ∫ ω in {ω | (ℓ ω, S ω) ∈ F ×ˢ E}, g ω ∂Q).re := by
      rw [dis hg hgC F E hF hE', ← integral_const_mul]
      exact integral_re i1.integrableOn
    show ∫ x in F, RCLike.re (c * ∫ ω in S ⁻¹' E, g ω ∂κ x) ∂Q.map ℓ ≤ _
    rw [e1, ← dis hH hHC F E hF hE']
    refine ((Complex.re_le_norm _).trans ?_).trans (h1 _ (hF.prod hE'))
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hc
  have all : ∀ᵐ x ∂Q.map ℓ, ∀ E ∈ ℬ, ‖∫ ω in S ⁻¹' E, g ω ∂κ x‖ ≤ ∫ ω in S ⁻¹' E, 2 * H ω ∂κ x := by
    refine (ae_ball_iff b1).2 fun E hE => ?_
    filter_upwards [part E hE 1 (by simp), part E hE (-1) (by simp), part E hE Complex.I (by simp), part E hE (-Complex.I) (by simp)] with x a1 a2 a3 a4
    rw [integral_const_mul]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [one_mul, neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, zero_sub] at a1 a2 a3 a4
    have := abs_le.2 ⟨by linarith, a1⟩
    have := abs_le.2 ⟨by linarith, (by linarith : (∫ ω in S ⁻¹' E, g ω ∂κ x).im ≤ ∫ ω in S ⁻¹' E, H ω ∂κ x)⟩
    linarith
  filter_upwards [all] with x hx E hE h0
  have h2 := approx (μ := κ x) hS b2 b3 (ig' x) ((iH' x).const_mul 2) hx hE
  have h3 : ∫ ω in S ⁻¹' E, 2 * H ω ∂κ x = 0 := by
    refine (setIntegral_congr_ae (g := fun _ => (0 : ℝ)) (hS hE) ?_).trans (by simp)
    filter_upwards [h0] with ω h4 h5
    rw [h4 h5, mul_zero]
  rw [h3] at h2
  exact norm_le_zero_iff.1 h2

end IGBlueprint.Lib.N79_1RulPst
