import IGBlueprint.Lib.N40_2RepPolA
import IGBlueprint.Lib.N35_2FinCls

/-!
# Node 62.1, first clause: a point of the circle is not hit soon after the start

The proof is the one of `N40_2RepPolA`, for all variances `q > 0`, and for circle words whose sided sums are above `crit q`. The words
are in the class `Cls a ε`, which is stable under cuts, with `crit q < -2 + ε`.

* `polar_of_crit`: a chord whose readings are above `crit q` does not hit a given real point.
* `word_cum`: the opening of a word of the class has readings at least `-2 + ε`.
* `ae_esc_cls`: the radial path does not hit a given point of the circle other than its start on short windows after the start.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N62_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin IGBlueprint.Lib.N24_2Fin
open IGBlueprint.Lib.SW IGBlueprint.Lib.N23_1 IGBlueprint.Lib.N23_1Fin IGBlueprint.Lib.N40_2Cor IGBlueprint.Lib.N40_2Rep
open IGBlueprint.Lib.N35_2Fin (Cls)
open N15_3

variable {o : Opening} {q ε : ℝ} {r : Radial} {a b : CircleWord}

/-- **A chord does not hit a given real point** if its readings are above the critical weight. -/
theorem polar_of_crit (hq : 0 < q) {w : Word} (hw : w.legal) (hc : ∀ s r, 0 ≤ r → crit q < w.cum s r)
    {x : ℝ} (hx : x ≠ 0) : ∀ᵐ c ∂chordal q w, x ∉ c.realTrace := by
  have hf := N6_3.ae_finish_legal hq hw
  rcases hx.lt_or_gt with h | h
  · obtain ⟨n, hn, hlo, hhi⟩ := exists_split (f := fun i => -w.xL i) (fun i j hij => neg_le_neg (hw.1.1 hij)) (-x)
    have ha := fun i hi => neg_le_neg_iff.mp (hlo i hi)
    have hb := fun i hi => neg_le_neg_iff.mp (hhi i hi).le
    have ho := ordered_insL hw.1 hn h.le ha hb
    have he := chordal_insL hq hw.1 hn h.le ha hb
    let j : Fin (insL w n x).left.length := ⟨n, by rw [← len_insL hn]; omega⟩
    have hj : (insL w n x).xL j = x := by
      show ((insL w n x).left.get j).1 = x
      rw [get_insL_self hn]
    have hv := N15_2.novisit_left hq ho j (by rwa [hj]) (fun r hr _ => by rw [cum_insL w hn]; exact hw.2 _ r hr)
      (by rw [hj, cum_insL w hn]; exact hc _ _ (abs_nonneg x))
    rw [he, hj] at hv
    filter_upwards [hv, hf] with c hv hf using hv hf
  · obtain ⟨n, hn, hlo, hhi⟩ := exists_split hw.1.2.2.1 x
    have ho := ordered_insR hw.1 hn h.le hlo (fun i hi => (hhi i hi).le)
    have he := chordal_insR hq hw.1 hn h.le hlo (fun i hi => (hhi i hi).le)
    let j : Fin (insR w n x).right.length := ⟨n, by rw [← len_insR hn]; omega⟩
    have hj : (insR w n x).xR j = x := xR_ins_self hn x
    have hv := novisit_right hq ho j (by rwa [hj]) (fun r hr _ => by rw [cum_insR w hn]; exact hw.2 _ r hr)
      (by rw [hj, cum_insR w hn]; exact hc _ _ h.le)
    rw [he, hj] at hv
    filter_upwards [hv, hf] with c hv hf using hv hf

/-- **The readings of the opened word.** -/
theorem word_cum (g : Geo o) (h : Cls a ε o.a) (s : Side) (r : ℝ) : -2 + ε ≤ o.word.cum s r := by
  have hη : -2 + ε ≤ 0 := by linarith [h.le_two]
  have hm : Monotone o.a.gap := fun i j hij => h.ord.1 hij
  have hloc : ∀ {i j : o.a.Idx}, o.a.gap i ≤ o.a.gap j → (Rt o i ↔ Rt o j) → o.location i ≤ o.location j :=
    fun hij hR => location_mono o g.z_pos g.marks g.ordered hij hR
  have hRt : ∀ {i j : o.a.Idx}, o.a.gap i ≤ o.a.gap j → Rt o j → Rt o i := fun hij hj => lt_of_le_of_lt hij hj
  cases s
  · obtain ⟨n, hn, he⟩ := cum_left_open g r
    rw [he]
    let g' : o.a.Idx → ℝ := fun i => if Rt o i then -r - 1 else max (o.location i) (-r - 1)
    have h1 := N35_2Fin.high_of_mono (g := o.a.gap) (g' := g') (ρ := o.a.ρ) hm (fun i j hij => by
        have h0 := hm hij
        by_cases hj : Rt o j
        · simp only [g', hj, hRt h0 hj, ite_true]; exact le_rfl
        · by_cases hi : Rt o i
          · simp only [g', hj, hi, ite_true, ite_false]; exact le_max_right _ _
          · simp only [g', hj, hi, ite_false]
            exact max_le_max_right _ (hloc h0 ⟨fun h => absurd h hi, fun h => absurd h hj⟩))
      (fun i j hij => by
        have e : Rt o i ↔ Rt o j := ⟨hRt hij.ge, hRt hij.le⟩
        have e2 : o.location i = o.location j := le_antisymm (hloc hij.le e) (hloc hij.ge e.symm)
        simp only [g', e, e2]) hη h.high (-r)
    refine h1.trans_eq (Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl)
    rw [← hn i]
    by_cases hi : Rt o i
    · simp only [g', hi, ite_true, not_true, false_and, iff_false, not_le]; linarith
    · simp only [g', hi, ite_false, not_false_eq_true, true_and, le_max_iff]
      exact ⟨fun h => h.resolve_right (by linarith), Or.inl⟩
  · obtain ⟨n, hn, he⟩ := cum_right_open g r
    rw [he]
    let g' : o.a.Idx → ℝ := fun i => if Rt o i then min (o.location i) (r + 1) else r + 1
    have h1 := N35_2Fin.low_of_mono (g := o.a.gap) (g' := g') (ρ := o.a.ρ) hm (fun i j hij => by
        have h0 := hm hij
        by_cases hj : Rt o j
        · simp only [g', hj, hRt h0 hj, ite_true]
          exact min_le_min_right _ (hloc h0 ⟨fun _ => hj, fun _ => hRt h0 hj⟩)
        · by_cases hi : Rt o i
          · simp only [g', hj, hi, ite_true, ite_false]; exact min_le_right _ _
          · simp only [g', hj, hi, ite_false]; exact le_rfl)
      (fun i j hij => by
        have e : Rt o i ↔ Rt o j := ⟨hRt hij.ge, hRt hij.le⟩
        have e2 : o.location i = o.location j := le_antisymm (hloc hij.le e) (hloc hij.ge e.symm)
        simp only [g', e, e2]) hη h.low r
    refine h1.trans_eq (Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl)
    rw [← hn i]
    by_cases hi : Rt o i
    · simp only [g', hi, ite_true, true_and, min_le_iff]
      exact ⟨fun h => h.resolve_right (by linarith), Or.inl⟩
    · simp only [g', hi, ite_false, false_and, iff_false, not_le]; linarith

theorem word_leg (g : Geo o) (hε : 0 < ε) (h : Cls a ε o.a) : o.word.legal :=
  ⟨word_ordered o g.z_pos g.marks g.ordered, fun s r _ => by linarith [word_cum g h s r]⟩

/-- The opened path does not hit a given point of the line. -/
theorem ae_cut_polar_cls (hq : 0 < q) (ho : o.valid) (hε : 0 < ε) (hc : crit q < -2 + ε) (h : Cls a ε o.a) (μ : ℝ) {x : ℝ} (hx : x ≠ 0) :
    ∀ᵐ r ∂radial q μ o.a, realPt x ∉ (o.cut r).trace := by
  have g := geo_of_valid ho
  have hl := word_leg g hε h
  refine ae_cut hq ho hl μ (S := {c | realPt x ∉ c.trace}) (N15_3.measurableSet_mem_trace' _).compl ?_
  filter_upwards [polar_of_crit hq hl (fun s r _ => hc.trans_le (word_cum g h s r)) hx] with c hc hx
  refine hc (((N37_3.trace_through_subset _ _).trans (image_mono fun t ht => ?_)) hx)
  exact ⟨ht.1, ht.2.trans (N37_3.firstTime_mem _ _).2⟩

/-- A given point of the circle is not hit before the exit from the opening. -/
theorem ae_before_exit_cls (hq : 0 < q) (ho : o.valid) (hε : 0 < ε) (hc : crit q < -2 + ε) (h : Cls a ε o.a) (μ : ℝ) {z : ℂ}
    (hz : z ∈ circle) (hz0 : z ≠ cis o.a.w) :
    ∀ᵐ r ∂radial q μ o.a, Reg o r → ∀ u < o.time r, radialTip r.W u ≠ z := by
  have g := geo_of_valid ho
  by_cases hp : z = o.poleImage
  · refine ae_of_all _ fun r hr u hu => ?_
    rw [hp]
    exact (hr.exit_spec g.z_big g.R_pos).2.2.2 u hu.le
  obtain ⟨θ, hθ, rfl⟩ := IGBlueprint.Lib.N28_1Fin.exists_angle (o.a.w + o.pivot - 2 * π) hz
  set x := θ - o.a.w with hx
  have hθx : θ = o.a.w + x := by rw [hx]; ring
  have hp1 := (pivot_spec o g.z_pos).1
  have hxr : x < o.pivot := by linarith [hθ.2]
  have hxl : o.pivot - 2 * π < x := by
    refine lt_of_le_of_ne (by linarith [hθ.1]) fun h0 => hp ?_
    rw [hθx, ← h0, ← (pivot_spec o g.z_pos).2]
    have := IGBlueprint.Lib.N28_1Fin.cis_add_turn (o.a.w + o.pivot) (-1)
    rw [show th0 o = o.a.w + o.pivot from rfl, ← this]
    congr 1; push_cast; ring
  have hx0 : x ≠ 0 := fun h0 => hz0 (by rw [hθx, h0, add_zero])
  have hpl : place o x ≠ 0 := by
    rcases lt_or_gt_of_ne hx0 with h0 | h0
    · exact (place_zero g ▸ place_lt g.z_pos h0 (by linarith [hp1.1]) hxl).ne
    · exact (place_zero g ▸ place_lt g.z_pos h0 hxr (by linarith [hp1.2])).ne'
  filter_upwards [ae_cut_polar_cls hq ho hε hc h μ hpl] with r h1 hr u hu he
  have h2 := inv_mem_cut hr g hu
  rw [he, hθx, inv_cis g hxl hxr] at h2
  exact h1 h2

/-- The path generates its hulls at all times. -/
theorem ae_gen_cls (hq : 0 < q) (hε : 0 < ε) (h : Cls a ε b) (μ : ℝ) : ∀ᵐ r ∂radial q μ b, AllGen r.W := by
  filter_upwards [ae_rg (μ := μ) hq hε h, N21_1Pair.ae_radialValidityEvent (μ := μ) hq h.ord] with r h1 h2
  exact allGen_of_event h1.good.life ⟨h1.good.contW, h1.good.contV⟩ h2

/-- **A given point of the circle other than the start is not hit on short windows after the start.** -/
theorem ae_esc_cls (hq : 0 < q) (hε : 0 < ε) (hc : crit q < -2 + ε) (h : Cls a ε b) (μ : ℝ) {z : ℂ} (hz : z ∈ circle) (hz0 : z ≠ cis b.w) :
    ∀ᵐ r ∂radial q μ b, (z, r) ∈ N40_2Rep.Esc := by
  obtain ⟨o, rfl, hs⟩ := exists_opening (legal_of_cls hε h)
  filter_upwards [ae_gen_cls hq hε h μ, ae_before_exit_cls hq hs.valid hε hc h μ hz hz0, ae_rg (μ := μ) hq hε h] with r h0 h1 h2
  have hr : Reg o r := h2.reg rfl
  exact mem_esc h0 fun δ hδ hosc u hu => h1 hr u (hu.trans_lt (lt_time hs hr hδ hosc))

end IGBlueprint.Lib.N62_1Fin
