import IGBlueprint.Lib.N9_4FinWk

/-!
# Node 13.3: weak continuity on Borel sets

`joint_lim`: weak convergence with a converging parameter. `meas_ind`, `meas_real`: measurability from weak continuity
on a Borel set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N13_3Fin

section Gen

variable {X Y : Type} [PseudoMetricSpace X] [PseudoMetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
  [BorelSpace X] [BorelSpace Y]

open IGBlueprint.Lib.N9_4Fin

/-- **Weak convergence with a converging parameter.** -/
theorem joint_lim [SecondCountableTopology X] [SecondCountableTopology Y] {x : ℕ → X} {x' : X}
    (hx : Tendsto x atTop (𝓝 x')) {κ : ℕ → Measure Y} {κ' : Measure Y} (p1 : ∀ n, IsProbabilityMeasure (κ n))
    (p2 : IsProbabilityMeasure κ')
    (h : ∀ g : Y → ℝ, LipT g → Tendsto (fun n => ∫ y, g y ∂κ n) atTop (𝓝 (∫ y, g y ∂κ')))
    {G : Set (X × Y)} (hG : ∀ n, ∀ᵐ y ∂κ n, (x n, y) ∈ G) (hG' : ∀ᵐ y ∂κ', (x', y) ∈ G) (mG : MeasurableSet G)
    {F : X × Y → ℝ} (hF : ContinuousOn F G) {C : ℝ} (hC : ∀ z ∈ G, |F z| ≤ C) :
    Tendsto (fun n => ∫ y, F (x n, y) ∂κ n) atTop (𝓝 (∫ y, F (x', y) ∂κ')) := by
  have pm : ∀ (u : X) (ρ : Measure Y), IsProbabilityMeasure ρ → IsProbabilityMeasure (ρ.map (Prod.mk u)) :=
    fun u ρ _ => (Measure.isProbabilityMeasure_map_iff measurable_prodMk_left.aemeasurable).2 ‹_›
  have q1 := fun n => pm (x n) (κ n) (p1 n)
  have q2 := pm x' κ' p2
  have gm : ∀ (u : X) (ρ : Measure Y), (∀ᵐ y ∂ρ, (u, y) ∈ G) → ∀ᵐ z ∂ρ.map (Prod.mk u), z ∈ G := fun u ρ hu =>
    (ae_map_iff measurable_prodMk_left.aemeasurable mG).2 hu
  have im : ∀ (u : X) (ρ : Measure Y), IsProbabilityMeasure ρ → (∀ᵐ y ∂ρ, (u, y) ∈ G) → ∀ {H : X × Y → ℝ},
      ContinuousOn H G → (∃ C, ∀ z ∈ G, |H z| ≤ C) → ∫ z, H z ∂ρ.map (Prod.mk u) = ∫ y, H (u, y) ∂ρ :=
    fun u ρ hρ hu H hH ⟨C, hC⟩ => by
      have := pm u ρ hρ
      exact integral_map measurable_prodMk_left.aemeasurable (good_int (gm u ρ hu) hH hC).aestronglyMeasurable
  have h1 := weak_good (ν := fun n => (κ n).map (Prod.mk (x n))) (ν' := κ'.map (Prod.mk x')) (G := G) (f := F) (C := C)
    (fun g hg => ?_) (fun n => gm _ _ (hG n)) (gm _ _ hG') hF hC
  · rw [im _ _ p2 hG' hF ⟨C, hC⟩] at h1
    exact h1.congr fun n => im _ _ (p1 n) (hG n) hF ⟨C, hC⟩
  · obtain ⟨⟨K, hK⟩, C, hC⟩ := hg
    have c1 : ContinuousOn g G := hK.continuous.continuousOn
    rw [im _ _ p2 hG' c1 ⟨C, fun z _ => hC z⟩]
    refine Tendsto.congr (fun n => (im _ _ (p1 n) (hG n) c1 ⟨C, fun z _ => hC z⟩).symm) ?_
    have hs : ∀ u, LipschitzWith K fun y => g (u, y) := fun u => LipschitzWith.of_dist_le_mul fun a b => by
      refine (hK.dist_le_mul _ _).trans (le_of_eq ?_)
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    have h2 := h (fun y => g (x', y)) ⟨⟨K, hs x'⟩, C, fun y => hC _⟩
    have i1 : ∀ (u : X) (ρ : Measure Y), IsProbabilityMeasure ρ → Integrable (fun y => g (u, y)) ρ := fun u ρ _ =>
      Integrable.of_bound (hs u).continuous.aestronglyMeasurable C (.of_forall fun y => hC _)
    have h3 : Tendsto (fun n => ∫ y, g (x n, y) ∂κ n - ∫ y, g (x', y) ∂κ n) atTop (𝓝 0) := by
      have h4 : Tendsto (fun n => (K : ℝ) * dist (x n) x') atTop (𝓝 0) := by
        simpa using (tendsto_iff_dist_tendsto_zero.1 hx).const_mul (K : ℝ)
      refine squeeze_zero_norm (fun n => ?_) h4
      have := p1 n
      rw [← integral_sub (i1 _ _ (p1 n)) (i1 _ _ (p1 n))]
      refine (norm_integral_le_of_norm_le_const (C := (K : ℝ) * dist (x n) x') (.of_forall fun y => ?_)).trans ?_
      · rw [← dist_eq_norm]
        refine (hK.dist_le_mul _ _).trans (le_of_eq ?_)
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      · simp
    simpa using h3.add h2

/-- **Measurability from weak continuity on a Borel set.** -/
theorem meas_ind {J : Set X} (hJ : MeasurableSet J) {κ : X → Measure Y} (hp : ∀ x ∈ J, IsProbabilityMeasure (κ x))
    (hc : ∀ (x : ℕ → X) (a : X), (∀ n, x n ∈ J) → a ∈ J → Tendsto x atTop (𝓝 a) → ∀ g : Y → ℝ, LipT g →
      Tendsto (fun n => ∫ y, g y ∂κ (x n)) atTop (𝓝 (∫ y, g y ∂κ a))) {d : X → Y} (hd : Measurable d) :
    Measurable fun x => if x ∈ J then κ x else Measure.dirac (d x) := by
  classical
  set κ' : X → Measure Y := fun x => if x ∈ J then κ x else Measure.dirac (d x) with hκ'
  have hpr : ∀ x, IsProbabilityMeasure (κ' x) := fun x => by
    show IsProbabilityMeasure (if x ∈ J then κ x else Measure.dirac (d x))
    split_ifs with hx
    · exact hp x hx
    · infer_instance
  -- means of Lipschitz tests are measurable
  have hint : ∀ g : Y → ℝ, LipT g → Measurable fun x => ∫ y, g y ∂κ' x := by
    intro g hg
    refine measurable_of_restrict_of_restrict_compl hJ ?_ ?_
    · have e : J.domRestrict (fun x => ∫ y, g y ∂κ' x) = fun x : J => ∫ y, g y ∂κ x := funext fun x => by
        show ∫ y, g y ∂(if (x : X) ∈ J then κ x else _) = _
        rw [ite_eq_left x.2]
      rw [e]
      refine Continuous.measurable (continuous_iff_seqContinuous.2 fun u a hu => ?_)
      exact hc (fun n => u n) a (fun n => (u n).2) a.2 ((continuous_subtype_val.tendsto a).comp hu) g hg
    · have hgc := hg.1.choose_spec.continuous
      have e : Jᶜ.domRestrict (fun x => ∫ y, g y ∂κ' x) = fun x : ↥Jᶜ => g (d x) := funext fun x => by
        show ∫ y, g y ∂(if (x : X) ∈ J then κ x else _) = _
        rw [ite_eq_right x.2, integral_dirac' _ _ hgc.stronglyMeasurable]
      rw [e]; exact hgc.measurable.comp (hd.comp measurable_subtype_coe)
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure (S := {s | IsClosed s})
    ((BorelSpace.measurable_eq (α := Y)).trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed
    fun F hF => ?_
  have hδ : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have h1 : ∀ n, LipT fun y => ((thickenedIndicator (hδ n) F y : ℝ≥0) : ℝ) := fun n =>
    ⟨⟨_, lipschitzWith_thickenedIndicator (hδ n) F⟩, 1, fun y => by
      rw [abs_of_nonneg (NNReal.coe_nonneg _)]
      exact_mod_cast thickenedIndicator_le_one (hδ n) F y⟩
  have h2 : ∀ n x, ∫⁻ y, (thickenedIndicator (hδ n) F y : ℝ≥0∞) ∂κ' x =
      ENNReal.ofReal (∫ y, ((thickenedIndicator (hδ n) F y : ℝ≥0) : ℝ) ∂κ' x) := fun n x => by
    obtain ⟨⟨K, hK⟩, C, hC⟩ := h1 n
    rw [ofReal_integral_eq_lintegral_ofReal
      (Integrable.of_bound hK.continuous.measurable.aestronglyMeasurable C (.of_forall hC))
      (.of_forall fun y => NNReal.coe_nonneg _)]
    exact lintegral_congr fun y => by rw [ENNReal.ofReal_coe_nnreal]
  refine measurable_of_tendsto_metrizable (f := fun n x => ∫⁻ y, (thickenedIndicator (hδ n) F y : ℝ≥0∞) ∂κ' x)
    (fun n => ?_) (tendsto_pi_nhds.2 fun x =>
      tendsto_lintegral_thickenedIndicator_of_isClosed (κ' x) hF hδ tendsto_one_div_add_atTop_nhds_zero_nat)
  simp only [h2]
  exact ENNReal.measurable_ofReal.comp (hint _ (h1 n))

/-- A function which is continuous along sequences of a Borel set, and constant off it, is measurable. -/
theorem meas_real {J : Set X} (hJ : MeasurableSet J) {f : X → ℝ}
    (hc : ∀ (x : ℕ → X) (a : X), (∀ n, x n ∈ J) → a ∈ J → Tendsto x atTop (𝓝 a) →
      Tendsto (fun n => f (x n)) atTop (𝓝 (f a))) (c : ℝ) : Measurable fun x => if x ∈ J then f x else c := by
  classical
  refine measurable_of_restrict_of_restrict_compl hJ ?_ ?_
  · have e : J.domRestrict (fun x => if x ∈ J then f x else c) = fun x : J => f x := funext fun x => by
      show (if (x : X) ∈ J then f x else c) = _
      rw [ite_eq_left x.2]
    rw [e]
    refine Continuous.measurable (continuous_iff_seqContinuous.2 fun u a hu => ?_)
    exact hc (fun n => u n) a (fun n => (u n).2) a.2 ((continuous_subtype_val.tendsto a).comp hu)
  · have e : Jᶜ.domRestrict (fun x => if x ∈ J then f x else c) = fun _ => c := funext fun x => by
      show (if (x : X) ∈ J then f x else c) = _
      rw [ite_eq_right x.2]
    rw [e]; exact measurable_const

end Gen

end IGBlueprint.Lib.N13_3Fin
