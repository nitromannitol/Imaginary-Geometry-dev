import IGBlueprint.Lib.N43_3FinChoHit
import IGBlueprint.Lib.N8_1FinHit
import IGBlueprint.Lib.N5_1Full
import IGBlueprint.Lib.N5_2FinC
import IGBlueprint.Lib.N42_1FinMWord

/-!
# Step 1b of 79.1, `MarkStep`: real points of the chord of a word

`ae_point`: a chord visits a given real point off its start at most at its end. `ae_low`: the same for all points of an open set where the
weight is at most `-2`. `ae_wall`: for the word of a line of a boundary datum, the same for all points of an interval where the datum, read with the
angle of the line, is constant and at least `lam k` in absolute value: from one side the weight is at least `0` and 5.1 applies, from the other side
it is at most `-2`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1RulMrk

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N5_2Fin

attribute [local instance] PathMeasurable.sph_borel

/-- The closed set of real points of an interval. -/
theorem closed_seg (a b : ℝ) : IsClosed (realPt '' Icc a b) :=
  (isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).isClosed

theorem realPt_inj {a b : ℝ} (h : realPt a = realPt b) : a = b :=
  Complex.ofReal_injective (OnePoint.coe_injective h)

/-- The curve ends in `K` or misses it. -/
def EndsIn (K : Set Sph) (c : Curve) : Prop := c.finish ∈ K ∨ ¬ (c.trace ∩ K).Nonempty

theorem measurableSet_endsIn {K : Set Sph} (hK : IsClosed K) : MeasurableSet {c : Curve | EndsIn K c} :=
  (N1_1.measurable_finish hK.measurableSet).union (N43_3Fin.Cho.measurableSet_meets hK).compl

/-- Points of an open set, from the segments with rational ends in it. -/
theorem only_end {T : Set ℝ} (hT : IsOpen T) {c : Curve} (h : ∀ p q : ℚ, Icc (p : ℝ) q ⊆ T → EndsIn (realPt '' Icc (p : ℝ) q) c)
    {z : ℝ} (hz : z ∈ T) (hc : realPt z ∈ c.trace) : c.finish = realPt z := by
  by_contra hne
  have hcont : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  have h0 : ∀ᶠ y in 𝓝 z, y ∈ T := hT.mem_nhds hz
  have h1 : ∀ᶠ y in 𝓝 z, y ∈ T ∧ realPt y ≠ c.finish := h0.and (hcont.continuousAt.eventually_ne fun e => hne e.symm)
  obtain ⟨l, u, ⟨hl, hu⟩, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.1 h1
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn hl
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hu
  have hsub : Icc (p : ℝ) q ⊆ Ioo l u := fun y hy => ⟨hp1.trans_le hy.1, hy.2.trans_lt hq2⟩
  rcases h p q fun y hy => (hlu (hsub hy)).1 with h2 | h2
  · obtain ⟨y, hy, e⟩ := h2
    exact (hlu (hsub hy)).2 e
  · exact h2 ⟨_, hc, z, ⟨hp2.le, hq1.le⟩, rfl⟩

variable {k : ℝ} {w : Word}

/-- **A given real point is visited at most at the end.** -/
theorem ae_point (hk : ordinary k) (hw : w.ready) {x : ℝ} (hx : x ≠ 0) :
    ∀ᵐ c ∂chordal k w, realPt x ∈ c.trace → c.finish = realPt x := by
  obtain ⟨v, s, ho, hcum, hch, hs, hsite, -⟩ := N43_3Fin.Cho.exists_ins hk.1 hw.1 hx
  have hv : v.ready := ready_of_cum ho fun e => by rw [hcum]; exact N43_3Fin.Cho.base_of_ready hw e
  rw [← hch]
  filter_upwards [N8_1Fin.only_finish hk hv] with c hc using hc s x hsite hs

/-- **Points with weight at most `-2` are visited at most at the end.** -/
theorem ae_low (hk : ordinary k) (hw : w.ready) {s : Side} {J : Set ℝ} (hJ : IsOpen J) (hs : J ⊆ s.ray)
    (hc : ∀ x ∈ J, w.cum s |x| ≤ -2) : ∀ᵐ c ∂chordal k w, ∀ x ∈ J, realPt x ∈ c.trace → c.finish = realPt x := by
  have key : ∀ᵐ c ∂chordal k w, ∀ p q : ℚ, Icc (p : ℝ) q ⊆ J → EndsIn (realPt '' Icc (p : ℝ) q) c := by
    refine ae_all_iff.2 fun p => ae_all_iff.2 fun q => ?_
    by_cases hpq : Icc (p : ℝ) q ⊆ J
    swap
    · exact Eventually.of_forall fun c h => absurd h hpq
    have h1 : ∀ᵐ c ∂chordal k w, c ∈ {c : Curve | EndsIn (realPt '' Icc (p : ℝ) q) c} := by
      refine N43_3Fin.Cho.ae_path_mem hk.1 hw (N7_2Fin.ae_facts hk hw) (measurableSet_endsIn (closed_seg _ _)) ?_
      rintro a b ⟨-, hg, hS, -⟩ hb
      by_cases hf : a.path.finish ∈ realPt '' Icc (p : ℝ) q
      · exact .inl hf
      refine .inr ?_
      rintro ⟨_, ht, x, hx, rfl⟩
      obtain ⟨t, htl, he⟩ := N8_1Fin.mem_trace_path hg ht fun e => hf ⟨x, hx, e.symm⟩
      have he : a.η t = (x : ℂ) := N9_2Path.pt_injective he
      have hray := hs (hpq hx)
      have ht0 : 0 < t := by
        refine pos_iff_ne_zero.2 fun h => ?_
        have h0 : a.η 0 = 0 := hg.1.1
        rw [h, h0] at he
        have h3 : x = 0 := by exact_mod_cast he.symm
        rw [h3] at hray
        simp [Side.ray] at hray
      obtain ⟨σ, hr⟩ := hS.2.1 t ht0 htl (by rw [he]; exact Complex.ofReal_im _)
      have hσ : σ = s := N8_1Fin.mem_ray_unique (by simpa [he] using hr.2.1) hray
      subst hσ
      have h5 := legal_record hw.1 hg hb htl hr
      rw [he, Complex.ofReal_re] at h5
      exact absurd h5 (not_lt.2 (hc x (hpq hx)))
    exact h1.mono fun c h _ => h
  filter_upwards [key] with c h x hx hx' using only_end hJ h hx hx'

/-- One side: the weight is constant and either at least `0` or at most `-2`. -/
theorem ae_side (hk : ordinary k) (hw : w.ready) {s : Side} {α β r : ℝ} (hs : Ioo α β ⊆ s.ray)
    (hc : ∀ x ∈ Ioo α β, w.cum s |x| = r) (hr : 0 ≤ r ∨ r ≤ -2) :
    ∀ᵐ c ∂chordal k w, ∀ x ∈ Ioo α β, realPt x ∈ c.trace → c.finish = realPt x := by
  rcases hr with hr | hr
  · rcases lt_or_ge α β with h | h
    · have hav : avoid k ≤ r := by unfold avoid; linarith [hk.2]
      filter_upwards [N5_1Full.n5_1_full k w s _ r hk hw ⟨isOpen_Ioo, isConnected_Ioo h, hs, hc⟩ hav] with c h1 x hx hx'
      exact absurd hx (disjoint_left.1 h1 hx')
    · exact Eventually.of_forall fun c x hx => absurd (hx.1.trans hx.2) (not_lt.2 h)
  · exact ae_low hk hw isOpen_Ioo hs fun x hx => (hc x hx).trans_le hr

/-- **An interval where the datum is constant and at least `lam k` in absolute value**, seen from anywhere. -/
theorem ae_wall (hk : ordinary k) {b : Steps} (hb : b.valid) {x θ l u V : ℝ} (hw : (b.word k x θ).ready)
    (hV : ∀ y ∈ Ioo l u, y ∉ b.changes → b.value y + θ * chi k = V) (hl : lam k ≤ |V|) :
    ∀ᵐ c ∂chordal k (b.word k x θ), ∀ y, y + x ∈ Ioo l u → y ≠ 0 → realPt y ∈ c.trace → c.finish = realPt y := by
  have hlam : 0 < lam k := N4_3.lam_pos hk.1
  have lims : ∀ y ∈ Ioo l u, limL b.value y + θ * chi k = V ∧ limR b.value y + θ * chi k = V := fun y hy => by
    have hN : ∀ᶠ z in 𝓝 y, z ∈ Ioo l u := isOpen_Ioo.mem_nhds hy
    obtain ⟨z, ⟨h1, h2⟩, h3⟩ := ((eventually_limL hb y).and (nhdsWithin_le_nhds hN)).exists
    obtain ⟨z', ⟨h1', h2'⟩, h3'⟩ := ((eventually_limR hb y).and (nhdsWithin_le_nhds hN)).exists
    exact ⟨by rw [← h2]; exact hV z h3 h1, by rw [← h2']; exact hV z' h3' h1'⟩
  have hdiv : V / lam k * lam k = V := div_mul_cancel₀ _ hlam.ne'
  have hR := ae_side (s := .right) (α := max 0 (l - x)) (β := u - x) (r := V / lam k - 1) hk hw
    (fun y hy => by simpa [Side.ray, Side.sign] using (le_max_left _ _).trans_lt hy.1) (fun y hy => ?_) ?_
  have hL := ae_side (s := .left) (α := l - x) (β := min 0 (u - x)) (r := -(V / lam k) - 1) hk hw
    (fun y hy => by have := hy.2.trans_le (min_le_left _ _); simp only [Side.ray, Side.sign, mem_ofPred_eq]; linarith) (fun y hy => ?_) ?_
  · filter_upwards [hR, hL] with c h1 h2 y hy h0 hm
    rcases h0.lt_or_gt with h | h
    · exact h2 y ⟨by linarith [hy.1], lt_min h (by linarith [hy.2])⟩ hm
    · exact h1 y ⟨max_lt h (by linarith [hy.1]), by linarith [hy.2]⟩ hm
  · have h0 : y < 0 := hy.2.trans_le (min_le_left _ _)
    have h1 := cum_left_lim hk.1 hb x θ (abs_nonneg y)
    rw [abs_of_neg h0, neg_neg, (lims (y + x) ⟨by linarith [hy.1], by linarith [hy.2.trans_le (min_le_right _ _)]⟩).1] at h1
    rw [abs_of_neg h0]
    refine mul_left_cancel₀ hlam.ne' ?_
    linear_combination -h1 + hdiv
  · rcases le_abs.1 hl with h | h
    · right
      have : 1 ≤ V / lam k := (one_le_div hlam).2 h
      linarith
    · left
      have : 1 ≤ -V / lam k := (one_le_div hlam).2 h
      rw [neg_div] at this; linarith
  · have h0 : 0 < y := (le_max_left _ _).trans_lt hy.1
    have h1 := cum_right_lim hk.1 hb x θ (abs_nonneg y)
    rw [abs_of_pos h0, (lims (y + x) ⟨by linarith [(le_max_right 0 (l - x)).trans_lt hy.1], by linarith [hy.2]⟩).2] at h1
    rw [abs_of_pos h0]
    refine mul_left_cancel₀ hlam.ne' ?_
    linear_combination h1 - hdiv
  · rcases le_abs.1 hl with h | h
    · left
      have : 1 ≤ V / lam k := (one_le_div hlam).2 h
      linarith
    · right
      have : 1 ≤ -V / lam k := (one_le_div hlam).2 h
      rw [neg_div] at this; linarith

end IGBlueprint.Lib.N79_1RulMrk
