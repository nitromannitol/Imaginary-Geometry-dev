import IGBlueprint.Lib.N10_3FinSeq

/-!
# Node 10.3: uniform bounds from the limit words

`unif`: if increasing open sets of curves exhaust the chords of every limit word (`Lim`), then one of them
has probability at least `1 - ε` for the chords of all words with at most one mark on each side.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_3Fin

open IGBlueprint
open IGBlueprint.Lib.N8_2Fin (U ordered_U legal_U)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k l r : ℝ}

/-- A test that is `1` on a closed set and small elsewhere in the mean. -/
theorem exists_test {F : Set Curve} (hF : IsClosed F) (μ : Measure Curve) [IsFiniteMeasure μ]
    {ε : ℝ≥0∞} (h : μ F < ε) : ∃ Φ : Curve → ℝ≥0∞, Test Φ 1 ∧ (∀ c ∈ F, Φ c = 1) ∧ ∫⁻ c, Φ c ∂μ < ε := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have h1 := tendsto_lintegral_thickenedIndicator_of_isClosed μ hF hpos
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds h)).exists
  set δ : ℝ := 1 / ((n : ℝ) + 1) with hδ
  have hδ0 : 0 < δ := hpos n
  refine ⟨fun c => (thickenedIndicator (hpos n) F c : ℝ≥0∞), ⟨?_, ?_, ?_, ENNReal.one_ne_top⟩, ?_, hn⟩
  · exact ENNReal.continuous_coe.comp (thickenedIndicator (hpos n) F).continuous
  · intro ε' hε'
    obtain ⟨η, h2, h3⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε'
    have hη : 0 < η := ENNReal.coe_pos.1 h2
    refine ⟨η * δ, by positivity, fun a b hab => ?_⟩
    have e : ∀ c, (thickenedIndicator (hpos n) F c : ℝ≥0∞) = 1 - infEDist c F / ENNReal.ofReal δ :=
      fun c => by
        show ((1 - infEDist c F / ENNReal.ofReal δ).toNNReal : ℝ≥0∞) = _
        rw [ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)]
    show (thickenedIndicator (hpos n) F a : ℝ≥0∞) ≤ (thickenedIndicator (hpos n) F b : ℝ≥0∞) + ε'
    rw [e, e]
    have h4 : infEDist b F ≤ infEDist a F + edist b a := infEDist_le_infEDist_add_edist
    have hδe : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.2 hδ0).ne'
    have h5 : edist b a / ENNReal.ofReal δ ≤ ε' := by
      refine le_trans ?_ h3.le
      rw [ENNReal.div_le_iff hδe ENNReal.ofReal_ne_top, edist_dist, dist_comm, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul η.coe_nonneg]
      exact ENNReal.ofReal_le_ofReal hab
    have h6 : infEDist b F / ENNReal.ofReal δ ≤ infEDist a F / ENNReal.ofReal δ + ε' := by
      refine (ENNReal.div_le_div_right h4 _).trans ?_
      rw [ENNReal.add_div]
      exact add_le_add le_rfl h5
    refine tsub_le_iff_right.2 ?_
    calc (1 : ℝ≥0∞) ≤ 1 - infEDist b F / ENNReal.ofReal δ + infEDist b F / ENNReal.ofReal δ := le_tsub_add
      _ ≤ 1 - infEDist b F / ENNReal.ofReal δ + (infEDist a F / ENNReal.ofReal δ + ε') :=
        add_le_add le_rfl h6
      _ = _ := by rw [add_comm (infEDist a F / _), add_assoc]
  · intro c
    exact_mod_cast thickenedIndicator_le_one (hpos n) F c
  · intro c hc
    simp only [thickenedIndicator_one (hpos n) F hc, ENNReal.coe_one]

/-- **Uniform bounds.** `A` is a property of partial sums that passes to the limit words. -/
theorem unif (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) {A : ℝ → ℝ → Prop}
    (hA : ∀ {l' r' l₁ r₁ : ℝ}, A l' r' → (l₁ = l' ∨ l₁ = 0) → (r₁ = r' ∨ r₁ = 0) → A l₁ r₁)
    {O : ℕ → Set Curve} (hO : ∀ j, IsOpen (O j)) (hmono : Monotone O)
    (hfull : ∀ (l' r' : ℝ) (y : ℝ × ℝ), (l' = l ∨ l' = 0) → (r' = r ∨ r' = 0) → y ∈ Qd → A l' r' →
      ∀ᵐ c ∂chordal k (U l' r' y), c ∈ ⋃ j, O j) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ j, ∀ (l' r' : ℝ) (y : ℝ × ℝ), (l' = l ∨ l' = 0) → (r' = r ∨ r' = 0) → y ∈ Qd → A l' r' →
      chordal k (U l' r' y) (O j)ᶜ < ε := by
  by_contra hcon
  push Not at hcon
  choose L R y h1 h2 h3 h4 h5 using hcon
  -- a constant pattern
  obtain ⟨l', r', hl', hr', hfr⟩ : ∃ l' r' : ℝ, (l' = l ∨ l' = 0) ∧ (r' = r ∨ r' = 0) ∧
      ∃ᶠ n in atTop, L n = l' ∧ R n = r' := by
    have hall : ∃ᶠ n : ℕ in atTop, ((L n = l ∧ R n = r) ∨ (L n = l ∧ R n = 0)) ∨
        ((L n = 0 ∧ R n = r) ∨ (L n = 0 ∧ R n = 0)) := by
      refine (Eventually.of_forall fun n => ?_).frequently
      rcases h1 n with a | a <;> rcases h2 n with b | b <;> simp [a, b]
    rw [frequently_or_distrib, frequently_or_distrib, frequently_or_distrib] at hall
    rcases hall with (h | h) | (h | h)
    · exact ⟨l, r, .inl rfl, .inl rfl, h⟩
    · exact ⟨l, 0, .inl rfl, .inr rfl, h⟩
    · exact ⟨0, r, .inr rfl, .inl rfl, h⟩
    · exact ⟨0, 0, .inr rfl, .inr rfl, h⟩
  obtain ⟨ψ, hψ, hψ'⟩ := extraction_of_frequently_atTop hfr
  obtain ⟨φ, hφ, l₁, r₁, q, c1, c2, hq, hconv⟩ := seq_U hk hl hr hl' hr' (y := fun n => y (ψ n)) fun n => h3 _
  have hAl : A l' r' := by have := h4 (ψ 0); rwa [(hψ' 0).1, (hψ' 0).2] at this
  have c1' : l₁ = l ∨ l₁ = 0 := by rcases c1 with h | h <;> rw [h] <;> simp [hl']
  have c2' : r₁ = r ∨ r₁ = 0 := by rcases c2 with h | h <;> rw [h] <;> simp [hr']
  have hP := prob_U (l := l₁) (r := r₁) hk hq.1 hq.2
  have hf := hfull l₁ r₁ q c1' c2' hq (hA hAl c1 c2)
  -- an index that is good for the limit word
  obtain ⟨j, hj⟩ : ∃ j, chordal k (U l₁ r₁ q) (O j)ᶜ < ε := by
    have e1 : Tendsto (fun j => chordal k (U l₁ r₁ q) (O j)ᶜ) atTop
        (𝓝 (chordal k (U l₁ r₁ q) (⋂ j, (O j)ᶜ))) :=
      tendsto_measure_iInter_atTop (fun j => (hO j).measurableSet.compl.nullMeasurableSet)
        (fun i j h => compl_subset_compl.2 (hmono h)) ⟨0, measure_ne_top _ _⟩
    have e2 : chordal k (U l₁ r₁ q) (⋂ j, (O j)ᶜ) = 0 := by
      rw [← compl_iUnion]; exact hf
    rw [e2] at e1
    exact (e1.eventually (gt_mem_nhds hε)).exists
  obtain ⟨Φ, hT, hΦ, hΦi⟩ := exists_test (hO j).isClosed_compl (chordal k (U l₁ r₁ q)) hj
  have h6 := (hconv Φ 1 hT).eventually (gt_mem_nhds hΦi)
  obtain ⟨n, h7, h8⟩ := (h6.and ((hψ.comp hφ).tendsto_atTop.eventually_ge_atTop j)).exists
  have h9 := h5 (ψ (φ n))
  rw [(hψ' _).1, (hψ' _).2] at h9
  have h10 : chordal k (U l' r' (y (ψ (φ n)))) (O (ψ (φ n)))ᶜ ≤ V k l' r' Φ (y (ψ (φ n))) := by
    refine (measure_mono (compl_subset_compl.2 (hmono h8))).trans ?_
    rw [← lintegral_indicator_one (hO j).isClosed_compl.measurableSet]
    refine lintegral_mono fun c => ?_
    by_cases hc : c ∈ (O j)ᶜ
    · rw [indicator_of_mem hc, hΦ c hc]; exact le_rfl
    · rw [indicator_of_notMem hc]; exact zero_le
  exact absurd (h9.trans h10) (not_le.2 h7)

end IGBlueprint.Lib.N10_3Fin
