import IGBlueprint.Lib.N79_1Foe2Nul

/-!
# Node 79.1, `EdgeStep`: a line for a short time, and longer lines from short ones

`loc`: if the hit points are null, there is a line from each start between the driver and its next copy, both ends included, up to a time which depends only on the
oscillation of the driver. In the lower half this is the limit `U` below a line which starts at the gap `3π/2` (`no_sing`); in the upper half its mirror image.
`Ln.join`: a line and a line of the later driver give a longer line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Foe2

open IGBlueprint IGBlueprint.Lib.GapPath IGBlueprint.Lib.N79_1Fol

variable {w w' p q : ℝ → ℝ} {T x y z α a b : ℝ}

/-- A line which stays between the driver and its next copy. -/
structure Ln (w p : ℝ → ℝ) (x T : ℝ) : Prop where
  line : Line w p x T
  band : ∀ t ∈ Icc 0 T, p t - w t ∈ Icc 0 (2 * π)

/-- The limit `U` is a line. -/
theorem Top.ln (h : Top w q z T α) (hx : x < z) (h0 : w 0 ≤ x) (hH : volume (Hit w) = 0) : ∃ p, Ln w p x T := by
  have hE := measure_mono_null (ex_hit h h0) hH
  have hT := h.hT
  obtain ⟨hpos, hint, -⟩ := h.fatou hx.le le_rfl hT le_rfl
  have he : ∀ t ∈ Icc 0 T, U w T α x t = x + ∫ r in (0:ℝ)..t, G w T α x r := fun t ht => h.no_sing hx h0 hE ht
  have hc : ContinuousOn (U w T α x) (Icc 0 T) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
    rw [uIcc_of_le hT] at h1
    exact (continuousOn_const.add h1).congr he
  set p : ℝ → ℝ := IccExtend hT (fun r : Icc 0 T => U w T α x r) with hp
  have hpU : ∀ r ∈ Icc 0 T, p r = U w T α x r := fun r hr => IccExtend_of_mem hT _ hr
  refine ⟨p, ⟨(continuousOn_iff_continuous_domRestrict.1 hc).Icc_extend', hint.congr fun r hr => ?_, fun t ht => ?_, ?_⟩, fun t ht => ?_⟩
  · rw [uIoc_of_le hT] at hr
    show Real.cot _ = Real.cot _
    rw [hpU r (Ioc_subset_Icc_self hr)]
  · rw [hpU t ht, he t ht]
    congr 1
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le ht.1] at hr
    show Real.cot _ = Real.cot _
    rw [hpU r ⟨hr.1, hr.2.trans ht.2⟩]
  · rw [restrict_Ioc_eq_restrict_Icc, ae_restrict_iff' measurableSet_Icc] at hpos
    filter_upwards [hpos] with r h1 hr
    rw [hpU r hr]
    exact ⟨by linarith [h1 hr], by linarith [h.U_le hx.le hr, (h.band r hr).2, h.pos]⟩
  · rw [hpU t ht]
    exact ⟨by linarith [h.U_ge hx.le h0 ht], by linarith [h.U_le hx.le ht, (h.band t ht).2, h.pos]⟩

theorem loc_low (hw : Continuous w) (hH : volume (Hit w) = 0) (hT : 0 ≤ T) (hT1 : Real.cot (π / 4 / 2) * T ≤ π / 8) (ho : ∀ r ∈ Icc 0 T, |w r - w 0| ≤ π / 8)
    (hx : x ∈ Icc (w 0) (w 0 + π)) : ∃ p, Ln w p x T := by
  have hp := Real.pi_pos
  have h0 : 0 < π / 4 := by positivity
  have h1 : π / 4 < π := by linarith
  have hC : 0 ≤ Real.cot (π / 4 / 2) := (abs_nonneg _).trans (fld_abs (w := w) h0 h1 0 0)
  obtain ⟨q, hq⟩ := exists_sol hw hT (w 0 + 3 * π / 2) h0 h1
  have hb : ∀ t ∈ Icc 0 T, q t - w t ∈ Icc (π / 4) (2 * π - π / 4) := fun t ht => by
    have h2 := abs_le.1 (hq.near h0 h1 ht)
    have h3 : Real.cot (π / 4 / 2) * t ≤ π / 8 := (mul_le_mul_of_nonneg_left ht.2 hC).trans hT1
    have h4 := abs_le.1 (ho t ht)
    exact ⟨by linarith [h2.1, h4.2], by linarith [h2.2, h4.1]⟩
  have htop : Top w q (w 0 + 3 * π / 2) T (π / 4) := ⟨hw, hq.cont, hT, h0, h1, hb, (str_of_sol hw h0 h1 hT hq hb).line.eq⟩
  exact htop.ln (by linarith [hx.2]) hx.1 hH

/-- **A line for a short time.** -/
theorem loc (hw : Continuous w) (hH : volume (Hit w) = 0) (hT : 0 ≤ T) (hT1 : Real.cot (π / 4 / 2) * T ≤ π / 8) (ho : ∀ r ∈ Icc 0 T, |w r - w 0| ≤ π / 8)
    (hx : x ∈ Icc (w 0) (w 0 + 2 * π)) : ∃ p, Ln w p x T := by
  rcases le_total x (w 0 + π) with h | h
  · exact loc_low hw hH hT hT1 ho ⟨hx.1, h⟩
  · have e0 : mir w 0 = -w 0 - 2 * π := rfl
    obtain ⟨p, hp⟩ := loc_low (w := mir w) (x := -x) (hw.neg.sub continuous_const) (hit_mir hH) hT hT1 (fun r hr => by
      rw [show mir w r - mir w 0 = -(w r - w 0) by unfold mir; ring, abs_neg]; exact ho r hr) ⟨by linarith [hx.2], by linarith⟩
    have h1 := line_mir hp.line
    rw [mir_mir, neg_neg] at h1
    refine ⟨_, h1, fun t ht => ?_⟩
    have h2 := hp.band t ht
    unfold mir at h2
    exact ⟨by linarith [h2.2], by linarith [h2.1]⟩

/-- **A line and a line of the later driver.** -/
theorem Ln.join (h : Ln w p x a) (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : ∀ u, 0 ≤ u → w' u = w (a + u)) (h' : Ln w' q (p a) b) : ∃ P, Ln w P x (a + b) := by
  have hq0 : q 0 = p a := line_zero hb h'.line
  set P : ℝ → ℝ := fun t => if t ≤ a then p t else q (t - a) with hP
  have hPl : ∀ t, t ≤ a → P t = p t := fun t ht => if_pos ht
  have hPr : ∀ t, a ≤ t → P t = q (t - a) := fun t ht => by
    rcases ht.eq_or_lt with rfl | ht
    · rw [hPl _ le_rfl, sub_self, hq0]
    · exact if_neg (not_le.2 ht)
  have hwr : ∀ t, a ≤ t → w t = w' (t - a) := fun t ht => by rw [hw _ (sub_nonneg.2 ht), add_sub_cancel]
  have hc : Continuous P := Continuous.if_le h.line.cont (h'.line.cont.comp (continuous_id.sub continuous_const)) continuous_id continuous_const fun t ht => by
    change t = a at ht
    show p t = q (t - a)
    rw [ht, sub_self, hq0]
  have i1 : IntervalIntegrable (fun r => Real.cot ((P r - w r) / 2)) volume 0 a := h.line.int.congr fun r hr => by
    rw [uIoc_of_le ha] at hr
    show Real.cot _ = Real.cot _
    rw [hPl r hr.2]
  have i2 : IntervalIntegrable (fun r => Real.cot ((P r - w r) / 2)) volume a (a + b) := by
    have h1 := h'.line.int.comp_sub_right a
    rw [zero_add, add_comm b a] at h1
    refine h1.congr fun r hr => ?_
    rw [uIoc_of_le (by linarith)] at hr
    show Real.cot _ = Real.cot _
    rw [hPr r hr.1.le, hwr r hr.1.le]
  have hband : ∀ t ∈ Icc 0 (a + b), P t - w t ∈ Icc 0 (2 * π) := fun t ht => by
    rcases le_total t a with hta | hta
    · rw [hPl t hta]; exact h.band t ⟨ht.1, hta⟩
    · rw [hPr t hta, hwr t hta]; exact h'.band _ ⟨sub_nonneg.2 hta, by linarith [ht.2]⟩
  have eq1 : ∀ t ∈ Icc 0 a, P t = x + ∫ r in (0:ℝ)..t, Real.cot ((P r - w r) / 2) := fun t ht => by
    rw [hPl t ht.2, h.line.eq t ht]
    congr 1
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le ht.1] at hr
    show Real.cot _ = Real.cot _
    rw [hPl r (hr.2.trans ht.2)]
  refine ⟨P, ⟨hc, i1.trans i2, fun t ht => ?_, ?_⟩, hband⟩
  · rcases le_total t a with hta | hta
    · exact eq1 t ⟨ht.1, hta⟩
    · rw [← intervalIntegral.integral_add_adjacent_intervals i1 (i2.mono_set (by
        rw [uIcc_of_le hta, uIcc_of_le (show a ≤ a + b by linarith)]; exact Icc_subset_Icc_right ht.2)), ← add_assoc, ← eq1 a ⟨ha, le_rfl⟩, hPl a le_rfl, hPr t hta,
        h'.line.eq _ ⟨sub_nonneg.2 hta, by linarith [ht.2]⟩]
      congr 1
      have h2 := intervalIntegral.integral_comp_sub_right (a := a) (b := t) (fun r => Real.cot ((q r - w' r) / 2)) a
      rw [sub_self] at h2
      rw [← h2]
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le hta] at hr
      show Real.cot _ = Real.cot _
      rw [hPr r hr.1, hwr r hr.1]
  · have h3 : ∀ᵐ r ∂volume, r - a ∈ Icc 0 b → q (r - a) - w' (r - a) ∈ Ioo 0 (2 * π) :=
      (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae h'.line.off
    filter_upwards [h.line.off, h3] with r h4 h5 hr
    rcases le_total r a with hra | hra
    · rw [hPl r hra]; exact h4 ⟨hr.1, hra⟩
    · rw [hPr r hra, hwr r hra]; exact h5 ⟨sub_nonneg.2 hra, by linarith [hr.2]⟩

theorem Ln.mono {b : ℝ} (h : Ln w p x a) (hb : b ∈ Icc 0 a) : Ln w p x b := ⟨line_mono h.line hb, fun t ht => h.band t ⟨ht.1, ht.2.trans hb.2⟩⟩

end IGBlueprint.Lib.N79_1Foe2
