import Mathlib

/-! # 80.1: from null sets of capacities to null sets of levels

`m ω` is the modulus left at capacity `t`. It falls strictly and is Lipschitz on the capacities of the run, and `τ q ω`
is the capacity at which the rational level `q` is met. A measurable set of pairs `(t, ω)` which has no length in `t`
for almost every `ω` is missed, at almost every level, for almost every `ω`. The capacity at level `s` is the supremum of
`τ q ω` over rational `q > s`, so it is jointly measurable without any measurability of `m`. -/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N80Levels

/-- The capacity at level `s`, read from the rational levels above `s`. -/
noncomputable def atLevel {Ω : Type*} (hi : ℝ) (τ : ℚ → Ω → ℝ) (s : ℝ) (ω : Ω) : ℝ :=
  ⨆ q : ℚ, if s < q ∧ (q : ℝ) < hi then τ q ω else 0

theorem measurable_atLevel {Ω : Type*} [MeasurableSpace Ω] (hi : ℝ) {τ : ℚ → Ω → ℝ} (hτ : ∀ q, Measurable (τ q)) :
    Measurable (fun z : ℝ × Ω => atLevel hi τ z.1 z.2) := by
  refine Measurable.iSup fun q => ?_
  refine Measurable.ite ?_ ((hτ q).comp measurable_snd) measurable_const
  change MeasurableSet {z : ℝ × Ω | z.1 < q ∧ (q : ℝ) < hi}
  exact (measurableSet_lt measurable_fst measurable_const).inter (MeasurableSet.const _)

theorem atLevel_eq {Ω : Type*} {lo hi a b s t : ℝ} {m : ℝ → ℝ} {τ : ℚ → Ω → ℝ} {ω : Ω} (ha : 0 ≤ a)
    (hanti : StrictAntiOn m (Icc a b)) (hτ : ∀ q : ℚ, (q : ℝ) ∈ Ioo lo hi → τ q ω ∈ Icc a b ∧ m (τ q ω) = q)
    (hs : s ∈ Ioo lo hi) (ht : t ∈ Icc a b) (hmt : m t = s) : atLevel hi τ s ω = t := by
  have ht0 : 0 ≤ t := ha.trans ht.1
  have hle : ∀ q : ℚ, (if s < q ∧ (q : ℝ) < hi then τ q ω else 0) ≤ t := by
    intro q
    split_ifs with h
    swap
    · exact ht0
    obtain ⟨hq, hmq⟩ := hτ q ⟨hs.1.trans h.1, h.2⟩
    exact ((hanti.lt_iff_gt ht hq).1 (by rw [hmt, hmq]; exact h.1)).le
  have hbdd : BddAbove (range fun q : ℚ => if s < q ∧ (q : ℝ) < hi then τ q ω else 0) :=
    ⟨t, forall_mem_range.2 hle⟩
  refine le_antisymm (ciSup_le hle) (le_of_forall_lt fun t' ht' => ?_)
  have key : ∀ q : ℚ, s < q → (q : ℝ) < hi → t' < τ q ω → t' < atLevel hi τ s ω := by
    intro q h1 h2 h3
    refine h3.trans_le (le_ciSup_of_le hbdd q ?_)
    rw [if_pos ⟨h1, h2⟩]
  by_cases h : t' < a
  · obtain ⟨q, h1, h2⟩ := exists_rat_btwn hs.2
    exact key q h1 h2 (h.trans_le (hτ q ⟨hs.1.trans h1, h2⟩).1.1)
  · have htI : t' ∈ Icc a b := ⟨not_lt.1 h, ht'.le.trans ht.2⟩
    have hmt' : s < m t' := hmt ▸ hanti htI ht ht'
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (lt_min hmt' hs.2)
    obtain ⟨hq, hmq⟩ := hτ q ⟨hs.1.trans h1, h2.trans_le (min_le_right _ _)⟩
    refine key q h1 (h2.trans_le (min_le_right _ _)) ((hanti.lt_iff_gt hq htI).1 ?_)
    rw [hmq]
    exact h2.trans_le (min_le_left _ _)

/-- **Null sets of capacities are null sets of levels.** -/
theorem ae_level_notMem {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P] {lo hi : ℝ}
    (a b : Ω → ℝ) (m : Ω → ℝ → ℝ) (τ : ℚ → Ω → ℝ) (hτm : ∀ q, AEMeasurable (τ q) P) (N : Set (ℝ × Ω))
    (hN : MeasurableSet N)
    (h : ∀ᵐ ω ∂P, 0 ≤ a ω ∧ (∃ L : ℝ, ∀ t ∈ Icc (a ω) (b ω), ∀ u ∈ Icc (a ω) (b ω), t < u →
        m ω u < m ω t ∧ m ω t - m ω u ≤ L * (u - t)) ∧
      (∀ q : ℚ, (q : ℝ) ∈ Ioo lo hi → τ q ω ∈ Icc (a ω) (b ω) ∧ m ω (τ q ω) = q) ∧
      (∀ᵐ t ∂(volume.restrict (Icc (a ω) (b ω))), (t, ω) ∉ N)) :
    ∀ᵐ s ∂(volume.restrict (Ioo lo hi)), ∀ᵐ ω ∂P, ∀ t ∈ Icc (a ω) (b ω), m ω t = s → (t, ω) ∉ N := by
  set τ' : ℚ → Ω → ℝ := fun q => (hτm q).mk (τ q) with hτ'
  have hτ'm : ∀ q, Measurable (τ' q) := fun q => (hτm q).measurable_mk
  have hτe : ∀ᵐ ω ∂P, ∀ q, τ q ω = τ' q ω := ae_all_iff.2 fun q => (hτm q).ae_eq_mk
  set E : Set (ℝ × Ω) := {z | (atLevel hi τ' z.1 z.2, z.2) ∉ N} with hE
  have hEm : MeasurableSet E := (((measurable_atLevel hi hτ'm).prodMk measurable_snd) hN).compl
  have hgood : ∀ᵐ ω ∂P, (∀ᵐ s ∂(volume.restrict (Ioo lo hi)), (s, ω) ∈ E) ∧
      ∀ s ∈ Ioo lo hi, ∀ t ∈ Icc (a ω) (b ω), m ω t = s → atLevel hi τ' s ω = t := by
    filter_upwards [h, hτe] with ω ⟨ha, ⟨L, hL⟩, hq, hnull⟩ he
    have hq' : ∀ q : ℚ, (q : ℝ) ∈ Ioo lo hi → τ' q ω ∈ Icc (a ω) (b ω) ∧ m ω (τ' q ω) = q := by
      intro q hqm
      rw [← he q]
      exact hq q hqm
    have hanti : StrictAntiOn (m ω) (Icc (a ω) (b ω)) := fun t ht u hu htu => (hL t ht u hu htu).1
    have hlip : LipschitzOnWith L.toNNReal (m ω) (Icc (a ω) (b ω)) := by
      have key : ∀ t ∈ Icc (a ω) (b ω), ∀ u ∈ Icc (a ω) (b ω), t < u →
          dist (m ω t) (m ω u) ≤ (L.toNNReal : ℝ) * dist t u := by
        intro t ht u hu htu
        obtain ⟨h1, h2⟩ := hL t ht u hu htu
        rw [Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.2 h1), abs_sub_comm, abs_of_pos (sub_pos.2 htu)]
        exact h2.trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L) (sub_pos.2 htu).le)
      refine LipschitzOnWith.of_dist_le_mul fun t ht u hu => ?_
      rcases lt_trichotomy t u with htu | htu | htu
      · exact key t ht u hu htu
      · subst htu
        simp
      · rw [dist_comm, dist_comm t u]
        exact key u hu t ht htu
    have huniq : ∀ s ∈ Ioo lo hi, ∀ t ∈ Icc (a ω) (b ω), m ω t = s → atLevel hi τ' s ω = t :=
      fun s hs t ht hmt => atLevel_eq ha hanti hq' hs ht hmt
    refine ⟨?_, huniq⟩
    set Z : Set ℝ := {t ∈ Icc (a ω) (b ω) | (t, ω) ∈ N} with hZ
    have hZ0 : volume Z = 0 := by
      rw [ae_restrict_iff' measurableSet_Icc, ae_iff] at hnull
      refine measure_mono_null (fun t ht => ?_) hnull
      exact fun hc => hc ht.1 ht.2
    have himg : volume (m ω '' Z) = 0 := by
      have := (hlip.mono (s := Z) fun t ht => ht.1).hausdorffMeasure_image_le (d := 1) zero_le_one
      rw [hausdorffMeasure_real, hZ0, mul_zero] at this
      exact le_antisymm this bot_le
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 himg] with s hsn hs
    obtain ⟨q1, h11, h12⟩ := exists_rat_btwn hs.1
    obtain ⟨q2, h21, h22⟩ := exists_rat_btwn hs.2
    obtain ⟨hb1, hm1⟩ := hq' q1 ⟨h11, h12.trans hs.2⟩
    obtain ⟨hb2, hm2⟩ := hq' q2 ⟨hs.1.trans h21, h22⟩
    have h21' : τ' q2 ω ≤ τ' q1 ω :=
      ((hanti.lt_iff_gt hb1 hb2).1 (by rw [hm1, hm2]; exact h12.trans h21)).le
    have hsub : Icc (τ' q2 ω) (τ' q1 ω) ⊆ Icc (a ω) (b ω) := Icc_subset_Icc hb2.1 hb1.2
    obtain ⟨t, ht, hmt⟩ := intermediate_value_Icc' h21' (hlip.continuousOn.mono hsub)
      (show s ∈ Icc (m ω (τ' q1 ω)) (m ω (τ' q2 ω)) by rw [hm1, hm2]; exact ⟨h12.le, h21.le⟩)
    change (atLevel hi τ' s ω, ω) ∉ N
    rw [huniq s hs t (hsub ht) hmt]
    exact fun hc => hsn ⟨t, ⟨hsub ht, hc⟩, hmt⟩
  have hswap : ∀ᵐ s ∂(volume.restrict (Ioo lo hi)), ∀ᵐ ω ∂P, (s, ω) ∈ E :=
    (Measure.ae_ae_comm (p := fun s ω => (s, ω) ∈ E) hEm).2 (hgood.mono fun ω hω => hω.1)
  filter_upwards [hswap, ae_restrict_mem measurableSet_Ioo] with s hs hsm
  filter_upwards [hs, hgood] with ω h1 h2 t ht hmt
  rw [← h2.2 s hsm t ht hmt]
  exact h1

end IGBlueprint.Lib.N80Levels

#print axioms IGBlueprint.Lib.N80Levels.ae_level_notMem
