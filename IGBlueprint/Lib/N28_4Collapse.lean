import IGBlueprint.Lib.N28_4Defs
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Node 28.4: the tail labels of two seeds agree

A positive disagreement probability would give uncountably many labels along the line through
the two seeds at the same pairwise distance, against separability of the field measure.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical symmDiff

namespace IGBlueprint.Lib.N28_4

/-- A family of `ℕ`-valued measurable functions indexed by the reals, on a countably generated
probability space, cannot disagree with one positive probability for all pairs of indices. -/
theorem disagree_zero {E : Type*} [MeasurableSpace E] [MeasurableSpace.CountablyGenerated E]
    (μ : Measure E) [IsProbabilityMeasure μ] (g : ℝ → E → ℕ) (hg : ∀ r, Measurable (g r))
    (c : ℝ≥0∞) (hc : ∀ r s : ℝ, r ≠ s → μ {f | g r f ≠ g s f} = c) : c = 0 := by
  by_contra hc0
  have hct : c ≠ ∞ := by
    rw [← hc 0 1 zero_ne_one]; exact measure_ne_top _ _
  have hcr : 0 < c.toReal := ENNReal.toReal_pos hc0 hct
  -- each label is bounded with high probability
  have htail : ∀ r, ∃ N : ℕ, μ.real {f | N < g r f} < c.toReal / 4 := by
    intro r
    have ht : Tendsto (fun N : ℕ => μ {f | N < g r f}) atTop (𝓝 (μ (⋂ N : ℕ, {f | N < g r f}))) := by
      refine tendsto_measure_iInter_atTop (fun N => ?_) (fun a b hab f hf => ?_)
        ⟨0, measure_ne_top _ _⟩
      · exact (measurableSet_lt measurable_const (hg r)).nullMeasurableSet
      · exact lt_of_le_of_lt hab hf
    have h0 : (⋂ N : ℕ, {f | N < g r f}) = ∅ := by
      refine eq_empty_of_forall_notMem fun f hf => ?_
      exact lt_irrefl (g r f) (mem_iInter.1 hf (g r f))
    rw [h0, measure_empty] at ht
    have htr : Tendsto (fun N : ℕ => μ.real {f | N < g r f}) atTop (𝓝 0) := by
      have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
      simpa [measureReal_def, Function.comp_def] using this
    exact (htr.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < c.toReal / 4))).exists
  choose N hN using htail
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ¬ {r : ℝ | N r = M}.Countable := by
    by_contra h
    push_neg at h
    apply Cardinal.not_countable_real
    have : (univ : Set ℝ) = ⋃ M, {r : ℝ | N r = M} := by
      ext r; simp
    rw [this]
    exact countable_iUnion h
  have hm : ∀ r (n : ℕ), MeasurableSet {f | g r f = n} := fun r n =>
    (hg r) (measurableSet_singleton n)
  set G : ℝ → Fin (M+1) → Lp ℝ 1 μ := fun r n =>
    indicatorConstLp 1 (hm r n) (measure_ne_top _ _) (1 : ℝ) with hG
  set δ : ℝ := c.toReal / (2 * (M+1)) with hδ
  have hδ0 : 0 < δ := by
    rw [hδ]; positivity
  have hsep : ∀ r, N r = M → ∀ s, N s = M → r ≠ s → δ ≤ dist (G r) (G s) := by
    intro r hr s hs hrs
    set D : Set E := {f | g r f ≠ g s f ∧ g r f ≤ M ∧ g s f ≤ M} with hD
    have hDlow : c.toReal / 2 ≤ μ.real D := by
      have hsub : {f | g r f ≠ g s f} ⊆ D ∪ ({f | N r < g r f} ∪ {f | N s < g s f}) := by
        intro f hf
        by_cases h1 : g r f ≤ M
        · by_cases h2 : g s f ≤ M
          · exact Or.inl ⟨hf, h1, h2⟩
          · exact Or.inr (Or.inr (by show N s < g s f; rw [hs]; omega))
        · exact Or.inr (Or.inl (by show N r < g r f; rw [hr]; omega))
      have h3 := measureReal_mono (μ := μ) hsub
      have h4 := measureReal_union_le (μ := μ) D ({f | N r < g r f} ∪ {f | N s < g s f})
      have h5 := measureReal_union_le (μ := μ) {f | N r < g r f} {f | N s < g s f}
      have h6 : μ.real {f | g r f ≠ g s f} = c.toReal := by
        rw [measureReal_def, hc r s hrs]
      linarith [hN r, hN s]
    obtain ⟨n, hn⟩ : ∃ n : Fin (M+1),
        δ ≤ μ.real ({f | g r f = n} ∆ {f | g s f = n}) := by
      by_contra h
      push_neg at h
      have hsub : D ⊆ ⋃ n : Fin (M+1), ({f | g r f = n} ∆ {f | g s f = n}) := by
        rintro f ⟨hne, h1, -⟩
        refine mem_iUnion.2 ⟨⟨g r f, by omega⟩, Or.inl ⟨rfl, fun h2 => hne ?_⟩⟩
        exact (show g s f = g r f from h2).symm
      have h1 : μ.real D ≤ ∑ n : Fin (M+1), μ.real ({f | g r f = n} ∆ {f | g s f = n}) :=
        (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)
      have h2 : ∑ n : Fin (M+1), μ.real ({f | g r f = n} ∆ {f | g s f = n})
          < ∑ _n : Fin (M+1), δ :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun n _ => h n
      have h3 : ∑ _n : Fin (M+1), δ = c.toReal / 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hδ]
        push_cast
        field_simp
      linarith
    refine le_trans ?_ (dist_le_pi_dist (G r) (G s) n)
    rw [hG]
    simp only
    rw [dist_indicatorConstLp_eq_norm, norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top]
    simpa using hn
  haveI : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  have hcount : {r : ℝ | N r = M}.Countable := by
    refine Set.PairwiseDisjoint.countable_of_isOpen (s := fun r => Metric.ball (G r) (δ/2))
      (fun r hr s hs hrs => ?_) (fun r _ => Metric.isOpen_ball)
      (fun r _ => ⟨G r, Metric.mem_ball_self (by linarith)⟩)
    refine Metric.ball_disjoint_ball ?_
    have := hsep r hr s hs hrs
    linarith
  exact hM hcount

theorem collapse {Ω : Type} [MeasurableSpace Ω] {k θ : ℝ} {b : Background}
    {P : Measure Ω} {h : Ω → Fld b.U}
    (_hb : b.fits (.flow k 0 0)) (_hu : b.U = ⊤)
    {L : ℂ → Fld b.U → ℕ} (hl : Classes k θ b L)
    (hp : IsProbabilityMeasure P) (hh : HasLawOn P h b.law) (z w : ℂ) :
    ∀ᵐ x ∂P, L z (h x) = L w (h x) := by
  by_cases hzw : z = w
  · subst hzw
    exact ae_of_all _ fun _ => rfl
  haveI : IsProbabilityMeasure b.law :=
    hh.2 ▸ (Measure.isProbabilityMeasure_map_iff hh.1).2 hp
  set g : ℝ → Fld b.U → ℕ := fun r => L (z + (r : ℂ) * (w-z)) with hg
  have h0 : b.law {f | L z f ≠ L w f} = 0 := by
    refine disagree_zero b.law g (fun r => hl.1 _) _ fun r s hrs => ?_
    rcases lt_or_gt_of_ne hrs with h | h
    · exact hl.2.1 z w hzw r s h
    · have e : {f | g r f ≠ g s f} = {f | g s f ≠ g r f} := by
        ext f; exact ne_comm
      rw [e]
      exact hl.2.1 z w hzw s r h
  have h1 : ∀ᵐ f ∂b.law, L z f = L w f := ae_iff.2 h0
  rw [← hh.2] at h1
  exact ae_of_ae_map hh.1 h1

end IGBlueprint.Lib.N28_4
