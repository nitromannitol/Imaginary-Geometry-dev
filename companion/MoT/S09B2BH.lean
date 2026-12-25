import MoT.S05M4A

/-!
# Piece 9b2b, part H: facts of probability used for the coupling

`glue_law`: a variable with the law of a function `L` of `y` can be completed, with one uniform variable, to a variable with the law of `y`; the completion is
one map. `sub_prod`: variables of one law, finite, times variables which tend to zero, tend to zero along a subsequence. `scQ`: the place where a growing
size passes one, as a Borel function of the size.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical unitInterval

namespace MoT.S09B2B

/-! ## Completion -/

theorem glue_law {Y Z : Type} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] [MeasurableSpace Z] (ρ : Measure Y) [IsProbabilityMeasure ρ]
    {L : Y → Z} (hL : Measurable L) : ∃ f : Z × I → Y, Measurable f ∧ ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      {V : X → Z}, Measurable V → μ.map V = ρ.map L →
      (μ.prod (volume : Measure I)).map (fun p => (V p.1, f (V p.1, p.2))) = ρ.map fun y => (L y, y) := by
  obtain ⟨f, hf, hfκ⟩ := Kernel.exists_measurable_map_eq_unitInterval (condDistrib id L ρ)
  have hf : Measurable fun q : Z × I => f q.1 q.2 := hf
  have hΦ : Measurable fun q : Z × I => (q.1, f q.1 q.2) := measurable_fst.prodMk hf
  have : IsProbabilityMeasure (ρ.map L) :=
    (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).2 inferInstance
  have key : ((ρ.map L).prod (volume : Measure I)).map (fun q => (q.1, f q.1 q.2)) = ρ.map fun y => (L y, y) := by
    refine Eq.trans (Measure.ext fun s hs => ?_) (compProd_map_condDistrib (μ := ρ) hL.aemeasurable aemeasurable_id)
    rw [Measure.map_apply hΦ hs, Measure.prod_apply (hΦ hs), Measure.compProd_apply hs]
    refine lintegral_congr fun z => ?_
    have hz : Measurable (f z) := hf.comp measurable_prodMk_left
    change _ = (condDistrib id L ρ) z _
    rw [← hfκ z, Measure.map_apply hz (measurable_prodMk_left hs)]
    rfl
  refine ⟨fun q => f q.1 q.2, hf, fun μ _ V hV h => ?_⟩
  have h1 := Measure.map_prod_map μ (volume : Measure I) hV measurable_id
  rw [Measure.map_id, h] at h1
  rw [← key, h1, Measure.map_map hΦ (hV.prodMap measurable_id)]
  rfl

/-! ## Products along a subsequence -/

theorem small_ae {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {z : ℕ → X → ℝ≥0∞} (mz : ∀ j, Measurable (z j))
    (hz : ∀ᵐ x ∂μ, Tendsto (fun j => z j x) atTop (𝓝 0)) {δ : ℝ≥0∞} (hδ : 0 < δ) : Tendsto (fun j => μ {x | δ ≤ z j x}) atTop (𝓝 0) := by
  have h := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := μ) atTop (A := ∅) (As := fun j => {x | δ ≤ z j x}) MeasurableSet.empty
    (fun j => measurableSet_le measurable_const (mz j)) (hz.mono fun x hx => ?_)
  · rwa [measure_empty] at h
  · filter_upwards [hx.eventually (gt_mem_nhds hδ)] with j hj
    simpa using hj

theorem big_level {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {C : X → ℝ≥0∞} (mC : Measurable C) (hC : ∀ᵐ x ∂μ, C x < ⊤)
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ M : ℕ, μ {x | (M : ℝ≥0∞) ≤ C x} < ε := by
  have h := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := μ) atTop (A := ∅) (As := fun M : ℕ => {x | (M : ℝ≥0∞) ≤ C x}) MeasurableSet.empty
    (fun j => measurableSet_le measurable_const mC) (hC.mono fun x hx => ?_)
  · rw [measure_empty] at h
    exact (h.eventually (gt_mem_nhds hε)).exists
  · obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hx.ne
    filter_upwards [eventually_ge_atTop n] with j hj
    have : C x < j := hn.trans_le (by exact_mod_cast hj)
    simpa using this

/-- **Tight times small.** -/
theorem sub_prod {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {C z : ℕ → X → ℝ≥0∞} (mC : ∀ j, Measurable (C j))
    (law : ∀ j, μ.map (C j) = μ.map (C 0)) (fin : ∀ᵐ x ∂μ, C 0 x < ⊤) (mz : ∀ j, Measurable (z j)) (hz : ∀ᵐ x ∂μ, Tendsto (fun j => z j x) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x ∂μ, Tendsto (fun i => C (ns i) x * z (ns i) x) atTop (𝓝 0) := by
  obtain ⟨ε, hε, hs⟩ := ENNReal.exists_pos_sum_of_countable' (ε := 1) one_ne_zero ℕ
  have hM : ∀ n, ∃ M : ℕ, μ {x | (M : ℝ≥0∞) ≤ C 0 x} < ε n := fun n => big_level (mC 0) fin (hε n)
  choose M hM using hM
  let δ : ℕ → ℝ≥0∞ := fun n => (((M n + 1) * (n + 1) : ℕ) : ℝ≥0∞)⁻¹
  have hδ : ∀ n, 0 < δ n := fun n => ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _)
  have h1 : ∀ n, ∀ᶠ j in atTop, μ {x | δ n ≤ z j x} < ε n := fun n => (small_ae mz hz (hδ n)).eventually (gt_mem_nhds (hε n))
  obtain ⟨ns, hn, h2⟩ := extraction_forall_of_eventually h1
  refine ⟨ns, hn, ?_⟩
  have h3 : ∀ n, μ {x | (M n : ℝ≥0∞) ≤ C (ns n) x} < ε n := fun n => by
    have mS : MeasurableSet {c : ℝ≥0∞ | (M n : ℝ≥0∞) ≤ c} := measurableSet_le measurable_const measurable_id
    have h := congrArg (fun m : Measure ℝ≥0∞ => m {c | (M n : ℝ≥0∞) ≤ c}) (law (ns n))
    simp only [Measure.map_apply (mC _) mS] at h
    exact h.trans_lt (hM n)
  have hfin : ∑' n, ε n ≠ ⊤ := (hs.trans_le le_top).ne
  have b1 := ae_eventually_notMem (ne_top_of_le_ne_top hfin (ENNReal.tsum_le_tsum fun n => (h3 n).le))
  have b2 := ae_eventually_notMem (ne_top_of_le_ne_top hfin (ENNReal.tsum_le_tsum fun n => (h2 n).le))
  filter_upwards [b1, b2] with x x1 x2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ENNReal.tendsto_inv_nat_nhds_zero (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [x1, x2, eventually_ge_atTop 1] with n h4 h5 hn1
  have h4 : C (ns n) x < M n := not_le.1 h4
  have h5 : z (ns n) x < δ n := not_le.1 h5
  have hA : ((M n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have hB : ((n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  calc C (ns n) x * z (ns n) x ≤ ((M n + 1 : ℕ) : ℝ≥0∞) * δ n := mul_le_mul' (h4.le.trans (by exact_mod_cast Nat.le_succ (M n))) h5.le
    _ = ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
      show _ * (((M n + 1) * (n + 1) : ℕ) : ℝ≥0∞)⁻¹ = _
      rw [Nat.cast_mul, ENNReal.mul_inv (Or.inl hA) (Or.inr hB), ← mul_assoc, ENNReal.mul_inv_cancel hA (ENNReal.natCast_ne_top _), one_mul]
    _ ≤ (n : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.2 (by exact_mod_cast Nat.le_succ n)

/-! ## The scale as a Borel function -/

/-- The first rational place after which the size is larger than one; `1` if this is not a positive number. -/
def scQ (A : ℝ → ℝ≥0∞) : ℝ :=
  let x := (⨅ q : ℚ, if 0 < (q : ℝ) ∧ 1 < A q then ENNReal.ofReal q else ⊤).toReal
  if 0 < x then x else 1

theorem scQ_pos (A : ℝ → ℝ≥0∞) : 0 < scQ A := by
  unfold scQ; dsimp only; split_ifs with h
  exacts [h, one_pos]

theorem measurable_scQ {S : Type} [MeasurableSpace S] {A : S → ℝ → ℝ≥0∞} (h : ∀ q : ℚ, Measurable fun s => A s q) : Measurable fun s => scQ (A s) := by
  have h1 : Measurable fun s => (⨅ q : ℚ, if 0 < (q : ℝ) ∧ 1 < A s q then ENNReal.ofReal q else ⊤).toReal := by
    refine (Measurable.iInf fun q => Measurable.ite ?_ measurable_const measurable_const).ennreal_toReal
    exact (MeasurableSet.const _).inter (measurableSet_lt measurable_const (h q))
  exact Measurable.ite (measurableSet_lt measurable_const h1) h1 measurable_const

theorem scQ_eq {A : ℝ → ℝ≥0∞} {x : ℝ} (h : S05M4.IsRoot A 1 x) : scQ A = x := by
  have e : (⨅ q : ℚ, if 0 < (q : ℝ) ∧ 1 < A q then ENNReal.ofReal q else ⊤) = ENNReal.ofReal x := by
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun c hc => ?_) (le_iInf fun q => ?_)
    · obtain ⟨r, hr, h1, h2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hc
      have h3 : x < r := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg h.pos.le).1 h1
      obtain ⟨q, q1, q2⟩ := exists_rat_btwn h3
      have hq : 0 < (q : ℝ) := h.pos.trans q1
      refine (iInf_le _ q).trans ?_
      rw [ite_eq_left ⟨hq, (h.lt _ hq).1 q1⟩]
      exact (ENNReal.ofReal_le_ofReal q2.le).trans h2.le
    · split_ifs with hq
      · exact ENNReal.ofReal_le_ofReal ((h.lt _ hq.1).2 hq.2).le
      · exact le_top
  unfold scQ
  dsimp only
  rw [e, ENNReal.toReal_ofReal h.pos.le, ite_eq_left h.pos]

/-- A place where a size, growing at rational places, has the value one. -/
theorem root_of_rat {A : ℝ → ℝ≥0∞} (hm : Monotone A) (hr : ∀ p q : ℚ, 0 < (p : ℝ) → p < q → A p < A q) {x : ℝ} (h0 : 0 < x) (h1 : A x = 1) :
    S05M4.IsRoot A 1 x := by
  have key : ∀ a b : ℝ, 0 < a → a < b → A a < A b := fun a b ha hab => by
    obtain ⟨p, p1, p2⟩ := exists_rat_btwn hab
    obtain ⟨q, q1, q2⟩ := exists_rat_btwn p2
    exact (hm p1.le).trans_lt ((hr p q (ha.trans p1) (by exact_mod_cast q1)).trans_le (hm q2.le))
  refine ⟨h0, h1, fun q hq => ⟨fun h => h1 ▸ key x q h0 h, fun h => lt_of_not_ge fun h' => ?_⟩, fun q hq h => ?_⟩
  · exact h.not_ge (h1 ▸ hm h')
  · rcases lt_trichotomy q x with h' | h' | h'
    · exact absurd h (h1 ▸ (key q x hq h').ne)
    · exact h'
    · exact absurd h (h1 ▸ (key x q h0 h').ne')

/-! ## The mass of a ball, in mass and radius -/

theorem measurable_ball2 : Measurable fun p : Measure ℂ × ℝ => p.1 (Metric.ball 0 p.2) := by
  have e : (fun p : Measure ℂ × ℝ => p.1 (Metric.ball 0 p.2)) = fun p => ⨆ q : ℚ, if (q : ℝ) < p.2 then p.1 (Metric.ball 0 q) else 0 := by
    funext p
    refine le_antisymm ?_ (iSup_le fun q => ?_)
    · have hu : Metric.ball (0 : ℂ) p.2 = ⋃ q : {q : ℚ // (q : ℝ) < p.2}, Metric.ball (0 : ℂ) ((q : ℚ) : ℝ) := by
        ext z
        simp only [mem_iUnion, mem_ball_zero_iff]
        constructor
        · intro h
          obtain ⟨q, h1, h2⟩ := exists_rat_btwn h
          exact ⟨⟨q, h2⟩, h1⟩
        · rintro ⟨q, h⟩; exact h.trans q.2
      have hd : Directed (· ⊆ ·) fun q : {q : ℚ // (q : ℝ) < p.2} => Metric.ball (0 : ℂ) ((q : ℚ) : ℝ) := fun a b => by
        rcases le_total a.1 b.1 with h | h
        · exact ⟨b, Metric.ball_subset_ball (by exact_mod_cast h), Subset.rfl⟩
        · exact ⟨a, Subset.rfl, Metric.ball_subset_ball (by exact_mod_cast h)⟩
      rw [hu, hd.measure_iUnion]
      refine iSup_le fun q => le_trans ?_ (le_iSup _ q.1)
      rw [ite_eq_left q.2]
    · split_ifs with h
      · exact measure_mono (Metric.ball_subset_ball h.le)
      · exact zero_le
  rw [e]
  refine Measurable.iSup fun q => Measurable.ite (measurableSet_lt measurable_const measurable_snd) ?_ measurable_const
  exact (Measure.measurable_coe measurableSet_ball).comp measurable_fst

end MoT.S09B2B
