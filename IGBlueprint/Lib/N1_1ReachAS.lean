import IGBlueprint.Lib.N1_1MoveKey

/-!
# Node 1.1, item 4a: every finite level of the s-clock is reached (IG.tex 302-311)

"Successive unit moves take independent identically distributed positive times until a possible
infinite one, so cannot accumulate." The moves are cut at the first passages of the running size
`gmax` of the gap at the levels `4^(k+1)`.
* `stop_level`: at such a stop the running size is exactly at its level and the gap has no zero
  up to the capacity of the cut;
* `step_move`: between two successive stops the s-clock grows by at least the move after the first.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N1_1

open IGBlueprint InteractingSLE InteractingSLE.Sec7.Lemma71C InteractingSLE.Sec7.PocketTraversal

local notation "I" => unitInterval

theorem gsz_self {x : ℝ} (hx : 0 < x) : gsz x x = 1 := by
  unfold gsz
  rw [abs_of_pos hx, div_self hx.ne', ENNReal.ofReal_one, inv_one, max_self]

theorem gsz_zero (x : ℝ) : gsz x 0 = ⊤ := by
  simp [gsz]

/-- Sizes of near values are within a factor two. -/
theorem gsz_le_two {x a b : ℝ} (hx : 0 < x) (h1 : |a| ≤ 2 * |b|) (h2 : |b| ≤ 2 * |a|) :
    gsz x a ≤ 2 * gsz x b := by
  unfold gsz
  refine max_le ?_ ?_
  · refine le_trans ?_ (mul_le_mul' le_rfl (le_max_left _ _))
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal
      (by rw [mul_div_assoc']; exact div_le_div_of_nonneg_right h1 hx.le)
  · refine le_trans ?_ (mul_le_mul' le_rfl (le_max_right _ _))
    rcases eq_or_lt_of_le (abs_nonneg b) with hb | hb
    · rw [← hb, zero_div, ENNReal.ofReal_zero, ENNReal.inv_zero, ENNReal.mul_top two_ne_zero]
      exact le_top
    · have ha : 0 < |a| := by
        by_contra h
        push Not at h
        linarith
      rw [← ENNReal.ofReal_inv_of_pos (div_pos ha hx), ← ENNReal.ofReal_inv_of_pos (div_pos hb hx),
        ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), inv_div, inv_div]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_le_iff₀ ha, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hb]
      nlinarith

section Level

variable {E : Set Curve} {x : ℝ} {c : Curve}

theorem gmax_zero (hg : GoodD c) : gmax E x c 0 = 0 := by
  have h : capSet c 0 = ∅ := by
    ext t
    simp [capSet, capU, hg.2.1.capClock_zero]
  unfold gmax
  rw [h]
  simp

/-- Up to the capacity of curve time `u` the size is at most the running size (or `1`). -/
theorem gsz_le_of_le_cap (hx : 0 < x) (hc : c ∈ E) (hg : GoodD c) {u : ℝ} (hu1 : u < 1) {t : ℝ}
    (ht : t ∈ Icc 0 (capClock (cf c) (u / (1 - u)))) :
    gsz x (gapR E x c t) ≤ max (gmax E x c u) 1 := by
  set C := capClock (cf c) (u / (1 - u)) with hC
  have hK : IsClosed {t | gsz x (gapR E x c t) ≤ max (gmax E x c u) 1} :=
    isClosed_le ((continuous_gsz x).comp (continuous_gapR E x c)) continuous_const
  have hsub : Ico 0 C ⊆ {t | gsz x (gapR E x c t) ≤ max (gmax E x c u) 1} := by
    intro t ht
    refine le_max_of_le_left (le_iSup₂ (f := fun t (_ : t ∈ capSet c u) => gsz x (gapR E x c t))
      t ⟨ht.1, ?_⟩)
    rw [capU, if_pos hu1]
    exact (ENNReal.ofReal_lt_ofReal_iff (ht.1.trans_lt ht.2)).2 ht.2
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · rw [← h0, gapR_zero hx hc hg, gsz_self hx]
    exact le_max_right _ _
  · have hC0 : 0 < C := h0.trans_le ht.2
    have : t ∈ closure (Ico 0 C) := by rw [closure_Ico hC0.ne]; exact ht
    exact hK.closure_subset_iff.2 hsub this

/-- **The running size reaches the level at its first passage** (right limit). -/
theorem le_gmax_passT (hx : 0 < x) (hc : c ∈ E) (hg : GoodD c) {ℓ : ℝ≥0∞} (hℓ : 1 < ℓ)
    {τ : ℝ} (hτ : τ = sInf (insert 1 {u | u ∈ I ∧ ℓ ≤ gmax E x c u})) (hτ1 : τ < 1) :
    ℓ ≤ gmax E x c τ := by
  have hbdd : BddBelow (insert (1 : ℝ) {u | u ∈ I ∧ ℓ ≤ gmax E x c u}) :=
    ⟨0, fun u hu => by rcases hu with rfl | hu; exacts [zero_le_one, hu.1.1]⟩
  have hτ0 : 0 ≤ τ := by
    rw [hτ]
    exact le_csInf (insert_nonempty _ _) fun u hu => by
      rcases hu with rfl | hu; exacts [zero_le_one, hu.1.1]
  by_contra hlt
  push Not at hlt
  set M := max (gmax E x c τ) 1 with hM
  have hMℓ : M < ℓ := max_lt hlt hℓ
  obtain ⟨v, hMv, hvℓ⟩ := exists_between hMℓ
  set C := capClock (cf c) (τ / (1 - τ)) with hC
  have hC0 : 0 ≤ C := hg.2.1.capClock_nonneg (div_nonneg hτ0 (by linarith))
  have hgC : gsz x (gapR E x c C) < v :=
    (gsz_le_of_le_cap hx hc hg hτ1 ⟨hC0, le_rfl⟩).trans_lt hMv
  have hO : IsOpen {t | gsz x (gapR E x c t) < v} :=
    isOpen_lt ((continuous_gsz x).comp (continuous_gapR E x c)) continuous_const
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hO C hgC
  -- the capacity at curve time is right-continuous
  have hcw : ContinuousWithinAt (fun u : ℝ => capClock (cf c) (u / (1 - u))) (Ico τ 1) τ := by
    refine ContinuousWithinAt.comp (f := fun u : ℝ => u / (1 - u)) (t := Ici 0)
      (hg.2.1.continuousOn_capClock (τ / (1 - τ))
      (div_nonneg hτ0 (by linarith) : 0 ≤ τ / (1 - τ))) ?_ ?_
    · exact (continuousAt_id.div (continuousAt_const.sub continuousAt_id)
        (sub_ne_zero.2 hτ1.ne')).continuousWithinAt
    · intro u hu
      exact div_nonneg (hτ0.trans hu.1) (by linarith [hu.2])
  have hev := hcw.eventually (Iio_mem_nhds (show C < C + δ by linarith))
  rw [nhdsWithin_Ico_eq_nhdsGE hτ1] at hev
  obtain ⟨b, hb, hbsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hev
  obtain ⟨w, hw, hwb⟩ := (csInf_lt_iff hbdd (insert_nonempty _ _)).1
    (show sInf (insert (1 : ℝ) {u | u ∈ I ∧ ℓ ≤ gmax E x c u}) < min b 1 by
      rw [← hτ]; exact lt_min hb hτ1)
  rcases hw with rfl | hw
  · exact absurd (hwb.trans_le (min_le_right _ _)) (lt_irrefl _)
  have hτw : τ ≤ w := hτ ▸ csInf_le hbdd (mem_insert_of_mem _ hw)
  have hw1 : w < 1 := hwb.trans_le (min_le_right _ _)
  have hcap : capClock (cf c) (w / (1 - w)) < C + δ :=
    hbsub ⟨hτw, hwb.trans_le (min_le_left _ _)⟩
  have hle : gmax E x c w ≤ v := by
    refine iSup₂_le fun t ht => ?_
    have htc : t < capClock (cf c) (w / (1 - w)) := lt_of_mem_capSet hw1 ht
    rcases le_or_gt t C with htC | htC
    · exact (gsz_le_of_le_cap hx hc hg hτ1 ⟨ht.1, htC⟩).trans hMv.le
    · refine (hball ?_).le
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
      linarith
  exact absurd (hw.2.trans hle) (not_le.2 hvℓ)

/-- **The stop at its level.** At the first passage of the running size at a finite level `ℓ > 1`
before the end, the cut is at a positive time, the running size there is at most `ℓ`, and the
size stays at most `ℓ` up to the capacity of the cut; in particular the gap has no zero there. -/
theorem stop_level (hx : 0 < x) (hc : c ∈ E) (hg : GoodD c) {ℓ : ℝ≥0∞} (hℓ : 1 < ℓ)
    {τ : ℝ} (hτ : τ = sInf (insert 1 {u | u ∈ I ∧ ℓ ≤ gmax E x c u})) (hτ1 : τ < 1) :
    0 < τ ∧ ℓ ≤ gmax E x c τ ∧ gmax E x c τ ≤ ℓ ∧
      ∀ t ∈ Icc 0 (capClock (cf c) (τ / (1 - τ))), gsz x (gapR E x c t) ≤ ℓ := by
  have hbdd : BddBelow (insert (1 : ℝ) {u | u ∈ I ∧ ℓ ≤ gmax E x c u}) :=
    ⟨0, fun u hu => by rcases hu with rfl | hu; exacts [zero_le_one, hu.1.1]⟩
  have hτ0 : 0 ≤ τ := by
    rw [hτ]
    exact le_csInf (insert_nonempty _ _) fun u hu => by
      rcases hu with rfl | hu; exacts [zero_le_one, hu.1.1]
  have hhit := le_gmax_passT hx hc hg hℓ hτ hτ1
  have hpos : 0 < τ := by
    rcases eq_or_lt_of_le hτ0 with h | h
    · rw [← h, gmax_zero hg] at hhit
      exact absurd (hhit.trans_lt' (zero_lt_one.trans hℓ)) (lt_irrefl _)
    · exact h
  have hup : gmax E x c τ ≤ ℓ := by
    refine (gmax_leftCont hg ⟨hτ0, hτ1.le⟩ hpos).trans (iSup₂_le fun w hw => ?_)
    by_contra hlt
    push Not at hlt
    have : τ ≤ w := hτ ▸ csInf_le hbdd (mem_insert_of_mem _
      ⟨⟨hw.1, (hw.2.trans hτ1).le⟩, hlt.le⟩)
    exact absurd hw.2 (not_lt.2 this)
  refine ⟨hpos, hhit, hup, fun t ht => (gsz_le_of_le_cap hx hc hg hτ1 ht).trans ?_⟩
  exact max_le hup hℓ.le

/-- **Monotonicity of the moves.** If the running size passes the level `ℓ'` above `2ℓ` before the
end, the move after the stop at `ℓ` ends before the stop at `ℓ'`. -/
theorem step_move (hx : 0 < x) (hc : c ∈ E) (hg : GoodD c) {ℓ ℓ' : ℝ≥0∞} (hℓ : 1 < ℓ)
    (hℓℓ : 2 * ℓ < ℓ') {τ τ' : ℝ} (hτ : τ = sInf (insert 1 {u | u ∈ I ∧ ℓ ≤ gmax E x c u}))
    (hτ' : τ' = sInf (insert 1 {u | u ∈ I ∧ ℓ' ≤ gmax E x c u})) (hτ1 : τ' < 1) :
    τ ≤ τ' ∧ sT E x c (capClock (cf c) (τ / (1 - τ))) +
        moveT E x c (capClock (cf c) (τ / (1 - τ))) ≤
      sT E x c (capClock (cf c) (τ' / (1 - τ'))) := by
  have hℓ2 : ℓ ≤ 2 * ℓ := by
    calc ℓ = 1 * ℓ := (one_mul ℓ).symm
      _ ≤ 2 * ℓ := mul_le_mul' (by norm_num) le_rfl
  have hℓ' : 1 < ℓ' := hℓ.trans_le (hℓ2.trans hℓℓ.le)
  obtain ⟨-, hhit', -, -⟩ := stop_level hx hc hg hℓ' hτ' hτ1
  have hbdd : BddBelow (insert (1 : ℝ) {u | u ∈ I ∧ ℓ ≤ gmax E x c u}) :=
    ⟨0, fun u hu => by rcases hu with rfl | hu; exacts [zero_le_one, hu.1.1]⟩
  have hτ0' : 0 ≤ τ' := by
    rw [hτ']
    exact le_csInf (insert_nonempty _ _) fun u hu => by
      rcases hu with rfl | hu; exacts [zero_le_one, hu.1.1]
  have hττ : τ ≤ τ' := hτ ▸ csInf_le hbdd (mem_insert_of_mem _
    ⟨⟨hτ0', hτ1.le⟩, (hℓ2.trans hℓℓ.le).trans hhit'⟩)
  have hτ1' : τ < 1 := hττ.trans_lt hτ1
  obtain ⟨hpos, -, -, hsz⟩ := stop_level hx hc hg hℓ hτ hτ1'
  set C := capClock (cf c) (τ / (1 - τ)) with hC
  set C' := capClock (cf c) (τ' / (1 - τ')) with hC'
  have hC0 : 0 ≤ C := hg.2.1.capClock_nonneg (div_nonneg hpos.le (by linarith))
  -- a time before `C'` where the size exceeds `2ℓ`
  obtain ⟨t, ht, hbig⟩ : ∃ t ∈ capSet c τ', 2 * ℓ < gsz x (gapR E x c t) := by
    have h := hℓℓ.trans_le hhit'
    unfold gmax at h
    simpa only [lt_iSup_iff, exists_prop] using h
  have htC' : t < C' := lt_of_mem_capSet hτ1 ht
  have hCt : C < t := by
    by_contra hle
    push Not at hle
    exact absurd ((hsz t ⟨ht.1, hle⟩).trans hℓ2) (not_le.2 hbig)
  refine ⟨hττ, ?_⟩
  rw [sT_add hC0 (hCt.trans htC').le]
  have hmv : moveT E x c C ≤ ∫⁻ u in Ico C C', sDen E x c u := by
    refine iSup₂_le fun s hs => lintegral_mono_set (Ico_subset_Ico_right ?_)
    refine (lt_of_not_ge fun hts => ?_).le.trans htC'.le
    have hn := hs.2 t ⟨hCt.le, hts⟩
    have h2 := gsz_le_two hx hn.1 hn.2
    exact absurd (h2.trans (mul_le_mul' le_rfl (hsz C ⟨hC0, le_rfl⟩))) (not_le.2 hbig)
  exact add_le_add le_rfl hmv

end Level

end IGBlueprint.Lib.N1_1
