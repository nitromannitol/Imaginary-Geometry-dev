import IGBlueprint.Lib.N27_4FinCover

/-!
# Node 27.4: measurable events for continuous random paths

`good_version`: a random continuous function whose values are measurable has a version that is
measurable and continuous everywhere. `null_all`: the event that a compact piece of the path stays
in an open set is measurable. `nextReal`: the first return to the real line after a given time.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N27_4Fin

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

section Version

variable {ι : Type} [TopologicalSpace ι] [TopologicalSpace.MetrizableSpace ι] [SecondCountableTopology ι]

theorem good_version {X : Ω → ι → ℂ} (hX : ∀ i, AEMeasurable (fun ω => X ω i) μ)
    (hc : ∀ᵐ ω ∂μ, Continuous (X ω)) :
    ∃ Y : Ω → ι → ℂ, (∀ ω, Continuous (Y ω)) ∧ (∀ i, Measurable fun ω => Y ω i) ∧ ∀ᵐ ω ∂μ, Y ω = X ω := by
  classical
  obtain ⟨D, hD, hDd⟩ := TopologicalSpace.exists_countable_dense ι
  have h1 : ∀ᵐ ω ∂μ, Continuous (X ω) ∧ ∀ i ∈ D, X ω i = (hX i).mk _ ω :=
    hc.and ((ae_ball_iff hD).2 fun i _ => (hX i).ae_eq_mk)
  let N : Set Ω := toMeasurable μ {ω | ¬ (Continuous (X ω) ∧ ∀ i ∈ D, X ω i = (hX i).mk _ ω)}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : μ N = 0 := by rw [measure_toMeasurable]; exact h1
  have hNc : ∀ ω ∉ N, Continuous (X ω) ∧ ∀ i ∈ D, X ω i = (hX i).mk _ ω := fun ω hω => by
    by_contra h2
    exact hω (subset_toMeasurable _ _ h2)
  let Y : Ω → ι → ℂ := fun ω => if ω ∈ N then fun _ => 0 else X ω
  have hYc : ∀ ω, Continuous (Y ω) := fun ω => by
    by_cases h : ω ∈ N
    · rw [show Y ω = fun _ => 0 from ite_eq_left h]; exact continuous_const
    · rw [show Y ω = X ω from ite_eq_right h]; exact (hNc ω h).1
  have hYD : ∀ i ∈ D, Measurable fun ω => Y ω i := fun i hi => by
    have : (fun ω => Y ω i) = N.piecewise (fun _ => 0) ((hX i).mk _) := by
      funext ω
      by_cases h : ω ∈ N
      · rw [piecewise_eq_of_mem _ _ _ h, show Y ω = fun _ => 0 from ite_eq_left h]
      · rw [piecewise_eq_of_notMem _ _ _ h, show Y ω = X ω from ite_eq_right h, (hNc ω h).2 i hi]
    rw [this]
    exact measurable_const.piecewise hN (hX i).measurable_mk
  refine ⟨Y, hYc, fun i => ?_, ?_⟩
  · obtain ⟨u, hu, hul⟩ := mem_closure_iff_seq_limit.1 (hDd i)
    exact measurable_of_tendsto_metrizable (fun n => hYD _ (hu n))
      (tendsto_pi_nhds.2 fun ω => ((hYc ω).tendsto i).comp hul)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with ω h using ite_eq_right h

theorem eval_meas [MeasurableSpace ι] [OpensMeasurableSpace ι] {X : Ω → ι → ℂ}
    (hX : ∀ i, AEMeasurable (fun ω => X ω i) μ) (hc : ∀ᵐ ω ∂μ, Continuous (X ω)) {r : Ω → ι}
    (hr : AEMeasurable r μ) : AEMeasurable (fun ω => X ω (r ω)) μ := by
  obtain ⟨Y, h1, h2, h3⟩ := good_version hX hc
  have h4 := measurable_uncurry_of_continuous_of_measurable (u := fun i ω => Y ω i) h1 h2
  refine (h4.comp_aemeasurable (hr.prodMk aemeasurable_id)).congr ?_
  filter_upwards [h3] with ω h5
  show Y ω (r ω) = X ω (r ω)
  rw [h5]

end Version

section Compact

variable {E : Type} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]

/-- **A compact piece of a random path in an open set.** -/
theorem null_all {X : Ω → ℝ≥0 → E} (hX : ∀ t, AEMeasurable (fun ω => X ω t) μ)
    (hc : ∀ᵐ ω ∂μ, Continuous (X ω)) {O : Set E} (hO : IsOpen O) (a b : ℝ≥0) :
    NullMeasurableSet {ω | ∀ t ∈ Icc a b, X ω t ∈ O} μ := by
  obtain ⟨D, hD, hDd⟩ := TopologicalSpace.exists_countable_dense (Icc a b)
  let F : ℕ → Set E := fun n => (Metric.thickening (1 / ((n : ℝ) + 1)) Oᶜ)ᶜ
  have hF : ∀ n, IsClosed (F n) := fun n => Metric.isOpen_thickening.isClosed_compl
  have hFO : ∀ n, F n ⊆ O := fun n x hx => by
    by_contra h
    exact hx (Metric.self_subset_thickening (by positivity) _ h)
  have key : {ω | ∀ t ∈ Icc a b, X ω t ∈ O} =ᵐ[μ] ⋃ n, ⋂ t ∈ D, {ω | X ω (t : ℝ≥0) ∈ F n} := by
    filter_upwards [hc] with ω hω
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · have h1 : IsCompact (X ω '' Icc a b) := isCompact_Icc.image hω
      obtain ⟨δ, hδ, h2⟩ := h1.exists_thickening_subset_open hO (by rintro _ ⟨t, ht, rfl⟩; exact h t ht)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
      refine mem_iUnion.2 ⟨n, mem_iInter₂.2 fun t _ => fun h3 => ?_⟩
      obtain ⟨z, hz, hd⟩ := Metric.mem_thickening_iff.1 h3
      exact hz (h2 (Metric.mem_thickening_iff.2 ⟨_, mem_image_of_mem _ t.2, by
        rw [dist_comm]; exact hd.trans hn⟩))
    · obtain ⟨n, hn⟩ := mem_iUnion.1 h
      have h1 : ∀ t : Icc a b, X ω t ∈ F n := fun t => by
        have h2 : IsClosed {t : Icc a b | X ω t ∈ F n} := (hF n).preimage (hω.comp continuous_subtype_val)
        exact h2.closure_subset_iff.2 (fun t ht => mem_iInter₂.1 hn t ht) (hDd t)
      exact fun t ht => hFO n (h1 ⟨t, ht⟩)
  refine NullMeasurableSet.congr ?_ key.symm
  exact .iUnion fun n => .biInter hD fun t _ => (hX _).nullMeasurableSet_preimage (hF n).measurableSet

theorem null_all_pos {X : Ω → ℝ≥0 → E} (hX : ∀ t, AEMeasurable (fun ω => X ω t) μ)
    (hc : ∀ᵐ ω ∂μ, Continuous (X ω)) {O : Set E} (hO : IsOpen O) (b : ℝ≥0) :
    NullMeasurableSet {ω | ∀ t ∈ Ioc 0 b, X ω t ∈ O} μ := by
  have : {ω | ∀ t ∈ Ioc 0 b, X ω t ∈ O} =
      ⋂ n : ℕ, {ω | ∀ t ∈ Icc (1 / ((n : ℝ≥0) + 1)) b, X ω t ∈ O} := by
    ext ω
    refine ⟨fun h => mem_iInter.2 fun n t ht => h t ⟨lt_of_lt_of_le (by positivity) ht.1, ht.2⟩,
      fun h t ht => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < t from ht.1)
    exact mem_iInter.1 h n t ⟨by exact_mod_cast hn.le, ht.2⟩
  rw [this]
  exact .iInter fun n => null_all hX hc hO _ _

/-- A random path that stays in a closed set after a given time. -/
theorem null_after {X : Ω → ℝ≥0 → E} (hX : ∀ t, AEMeasurable (fun ω => X ω t) μ)
    (hc : ∀ᵐ ω ∂μ, Continuous (X ω)) {C : Set E} (hC : IsClosed C) (a : ℝ≥0) :
    NullMeasurableSet {ω | ∀ t ≥ a, X ω t ∈ C} μ := by
  obtain ⟨D, hD, hDd⟩ := TopologicalSpace.exists_countable_dense (Ici a)
  have key : {ω | ∀ t ≥ a, X ω t ∈ C} =ᵐ[μ] ⋂ t ∈ D, {ω | X ω (t : ℝ≥0) ∈ C} := by
    filter_upwards [hc] with ω hω
    refine propext ⟨fun h => mem_iInter₂.2 fun t _ => h t t.2, fun h t ht => ?_⟩
    have h2 : IsClosed {t : Ici a | X ω t ∈ C} := hC.preimage (hω.comp continuous_subtype_val)
    exact h2.closure_subset_iff.2 (fun t ht => mem_iInter₂.1 h t ht) (hDd ⟨t, ht⟩)
  refine NullMeasurableSet.congr ?_ key.symm
  exact .biInter hD fun t _ => (hX _).nullMeasurableSet_preimage hC.measurableSet

end Compact

/-- The first time from `q` on at which the path is real. -/
def nextReal (y : ℝ≥0 → ℂ) (q : ℝ≥0) : ℝ≥0 := sInf {u | q ≤ u ∧ (y u).im = 0}

theorem nextReal_mem {y : ℝ≥0 → ℂ} (hy : Continuous y) {q : ℝ≥0} (h : ∃ u ≥ q, (y u).im = 0) :
    q ≤ nextReal y q ∧ (y (nextReal y q)).im = 0 := by
  have hcl : IsClosed {u | q ≤ u ∧ (y u).im = 0} :=
    isClosed_Ici.inter (isClosed_eq (Complex.continuous_im.comp hy) continuous_const)
  exact hcl.csInf_mem h (OrderBot.bddBelow _)

theorem nextReal_lt {y : ℝ≥0 → ℂ} {q u : ℝ≥0} (h1 : q ≤ u) (h2 : u < nextReal y q) : (y u).im ≠ 0 :=
  fun h => notMem_of_lt_csInf h2 (OrderBot.bddBelow _) ⟨h1, h⟩

theorem nextReal_eq {y : ℝ≥0 → ℂ} {q t : ℝ≥0} (hq : q ≤ t) (h0 : (y t).im = 0)
    (h : ∀ u, q ≤ u → u < t → (y u).im ≠ 0) : nextReal y q = t :=
  le_antisymm (csInf_le (OrderBot.bddBelow _) ⟨hq, h0⟩)
    (le_csInf ⟨t, hq, h0⟩ fun u hu => not_lt.1 fun h1 => h u hu.1 h1 hu.2)

theorem meas_nextReal {X : Ω → ℝ≥0 → ℂ} (hX : ∀ t, AEMeasurable (fun ω => X ω t) μ)
    (hc : ∀ᵐ ω ∂μ, Continuous (X ω)) (q : ℝ≥0) : AEMeasurable (fun ω => nextReal (X ω) q) μ := by
  have hO : IsOpen {z : ℂ | z.im ≠ 0} := isOpen_ne_fun Complex.continuous_im continuous_const
  suffices h : NullMeasurable (fun ω => nextReal (X ω) q) μ from h.aemeasurable
  refine @measurable_of_Iic _ (NullMeasurableSpace Ω μ) _ _ _ _ _ _ _ _ fun s => ?_
  have key : (fun ω => nextReal (X ω) q) ⁻¹' Iic s =ᵐ[μ]
      (⋂ n : ℕ, {ω | ∀ t ∈ Icc q (n : ℝ≥0), X ω t ∈ {z : ℂ | z.im ≠ 0}}) ∪
        {ω | ∀ t ∈ Icc q s, X ω t ∈ {z : ℂ | z.im ≠ 0}}ᶜ := by
    filter_upwards [hc] with ω hω
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · by_cases h1 : ∃ u ≥ q, (X ω u).im = 0
      · obtain ⟨h2, h3⟩ := nextReal_mem hω h1
        exact Or.inr fun h4 => h4 _ ⟨h2, h⟩ h3
      · exact Or.inl (mem_iInter.2 fun n t ht h2 => h1 ⟨t, ht.1, h2⟩)
    · rcases h with h | h
      · have h1 : {u | q ≤ u ∧ (X ω u).im = 0} = ∅ := by
          refine eq_empty_of_forall_notMem fun u hu => ?_
          obtain ⟨n, hn⟩ := exists_nat_ge u
          exact mem_iInter.1 h n u ⟨hu.1, hn⟩ hu.2
        show nextReal (X ω) q ≤ s
        unfold nextReal
        rw [h1, NNReal.sInf_empty]
        exact bot_le
      · have h1 : ∃ t ∈ Icc q s, (X ω t).im = 0 := by
          by_contra h2
          exact h fun t ht h3 => h2 ⟨t, ht, h3⟩
        obtain ⟨t, ht, h2⟩ := h1
        exact (csInf_le (s := {u | q ≤ u ∧ (X ω u).im = 0}) (OrderBot.bddBelow _) ⟨ht.1, h2⟩).trans ht.2
  exact NullMeasurableSet.congr ((NullMeasurableSet.iInter fun n => null_all hX hc hO _ _).union
    (null_all hX hc hO _ _).compl) key.symm

end IGBlueprint.Lib.N27_4Fin
