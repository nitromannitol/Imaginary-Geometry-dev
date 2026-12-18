import IGBlueprint.Lib.N21_1PairChartGap

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.ChartPath IGBlueprint.Lib.WinDet

variable {ε y0 A0 T : ℝ} {w g : ℝ → ℝ}

/-- The right angular side of a pole chart has exactly the lower-end
contact of the original lifted word as a chordal collision. -/
theorem right_chart_contact_iff (hε : 0 < ε) (hA0 : 0 < A0) {r : ℝ}
    (hin : Yp ε y0 w r∈Icc ε (2*π-ε))
    (hg : g r∈Icc 0 (2*π)) (hside : 0 < Real.sin (bb ε y0 w g r)) :
    Vh A0 ε y0 w g r=Wh A0 ε y0 w r ↔ g r=0 := by
  have hA := (Ap_pos (ε := ε) (y0 := y0) (w := w) hA0 r).ne'
  have hY := sin_ne_of_mem hε hin
  have he := Vh_sub_Wh (A0 := A0) hε hin hside.ne'
  have hUpper : g r≠2*π := by
    intro hh
    have harg : -π < bb ε y0 w g r ∧ bb ε y0 w g r < 0 := by
      unfold bb
      rw [hh]
      constructor <;> linarith [hin.1,hin.2]
    have hn : Real.sin (bb ε y0 w g r)<0 := by
      have h := Real.sin_pos_of_pos_of_lt_pi (x := -bb ε y0 w g r) (by linarith [harg.2]) (by linarith [harg.1])
      rw [Real.sin_neg] at h
      linarith
    exact (not_lt_of_ge hside.le) hn
  constructor
  · intro h
    by_contra hn
    have hsg : Real.sin (g r/2)≠0 := (Real.sin_pos_of_pos_of_lt_pi (by linarith [lt_of_le_of_ne hg.1 (Ne.symm hn)])
      (by linarith [lt_of_le_of_ne hg.2 hUpper])).ne'
    have hdiv := div_ne_zero (mul_ne_zero hA hsg) (mul_ne_zero hside.ne' hY)
    rw [h,sub_self] at he
    exact hdiv he.symm
  · intro h
    rw [h,zero_div,Real.sin_zero,mul_zero,zero_div] at he
    exact sub_eq_zero.1 he

/-- The left angular side of a pole chart has exactly the upper-end
contact of the original lifted word as a chordal collision. -/
theorem left_chart_contact_iff (hε : 0 < ε) (hA0 : 0 < A0) {r : ℝ}
    (hin : Yp ε y0 w r∈Icc ε (2*π-ε))
    (hg : g r∈Icc 0 (2*π)) (hside : Real.sin (bb ε y0 w g r)<0) :
    Vh A0 ε y0 w g r=Wh A0 ε y0 w r ↔ g r=2*π := by
  have hA := (Ap_pos (ε := ε) (y0 := y0) (w := w) hA0 r).ne'
  have hY := sin_ne_of_mem hε hin
  have he := Vh_sub_Wh (A0 := A0) hε hin hside.ne
  have hLower : g r≠0 := by
    intro hh
    have harg : 0 < bb ε y0 w g r ∧ bb ε y0 w g r < π := by
      unfold bb
      rw [hh]
      constructor <;> linarith [hin.1,hin.2]
    exact (not_lt_of_ge (Real.sin_pos_of_pos_of_lt_pi harg.1 harg.2).le) hside
  constructor
  · intro h
    by_contra hn
    have hsg : Real.sin (g r/2)≠0 := (Real.sin_pos_of_pos_of_lt_pi (by linarith [lt_of_le_of_ne hg.1 hLower.symm])
      (by linarith [lt_of_le_of_ne hg.2 hn])).ne'
    have hdiv := div_ne_zero (mul_ne_zero hA hsg) (mul_ne_zero hside.ne hY)
    rw [h,sub_self] at he
    exact hdiv he.symm
  · intro h
    have hs : Real.sin (g r/2)=0 := by rw [h,show 2*π/2=π by ring,Real.sin_pi]
    rw [hs,mul_zero,zero_div] at he
    exact sub_eq_zero.1 he

theorem right_chart_no_upper (hε : 0 < ε) {r : ℝ}
    (hin : Yp ε y0 w r∈Icc ε (2*π-ε)) (hside : 0 < Real.sin (bb ε y0 w g r)) :
    g r≠2*π := by
  intro hh
  have harg : -π < bb ε y0 w g r ∧ bb ε y0 w g r < 0 := by
    unfold bb
    rw [hh]
    constructor <;> linarith [hin.1,hin.2]
  have h := Real.sin_pos_of_pos_of_lt_pi (x := -bb ε y0 w g r) (by linarith [harg.2]) (by linarith [harg.1])
  rw [Real.sin_neg] at h
  linarith

theorem left_chart_no_lower (hε : 0 < ε) {r : ℝ}
    (hin : Yp ε y0 w r∈Icc ε (2*π-ε)) (hside : Real.sin (bb ε y0 w g r)<0) :
    g r≠0 := by
  intro hh
  have harg : 0 < bb ε y0 w g r ∧ bb ε y0 w g r < π := by
    unfold bb
    rw [hh]
    constructor <;> linarith [hin.1,hin.2]
  exact (not_lt_of_ge (Real.sin_pos_of_pos_of_lt_pi harg.1 harg.2).le) hside

/-- The two actual chart contact groups have precisely the same total
weights as the corresponding two endpoint groups of the radial cut.
This uses actual collisions and therefore permits arbitrary signed
individual weights and arbitrary noncontact prefix sums. -/
theorem chart_threshold_iff {a : CircleWord} {R : Radial} {nL nR : ℕ}
    (e : Fin nL ⊕ Fin nR ≃ a.Idx) (hε : 0 < ε) (hA0 : 0 < A0) {t : ℝ≥0}
    (hin : Yp ε y0 w t∈Icc ε (2*π-ε)) (hOrd : (R.atCut a t).ordered)
    (hL : ∀ i, Real.sin (bb ε y0 w (fun r => R.gap a (e (.inl i)) r.toNNReal) t)<0)
    (hR : ∀ i, 0 < Real.sin (bb ε y0 w (fun r => R.gap a (e (.inr i)) r.toNNReal) t)) :
    ForceWord.ThresholdCondition (fun i => a.ρ (e (.inl i))) (fun i => a.ρ (e (.inr i)))
      (Wh A0 ε y0 w t)
      (fun i => Vh A0 ε y0 w (fun r => R.gap a (e (.inl i)) r.toNNReal) t)
      (fun i => Vh A0 ε y0 w (fun r => R.gap a (e (.inr i)) r.toNNReal) t) ↔
      (R.atCut a t).killed := by
  have hg := (ordered_cut_iff a R t).1 hOrd |>.2
  have hL' (i : Fin nL) : Vh A0 ε y0 w (fun r => R.gap a (e (.inl i)) r.toNNReal) t=Wh A0 ε y0 w t ↔
      R.gap a (e (.inl i)) t=2*π := by
    simpa only [Real.toNNReal_coe] using left_chart_contact_iff hε hA0 hin (by simpa only [Real.toNNReal_coe] using hg (e (.inl i))) (hL i)
  have hR' (i : Fin nR) : Vh A0 ε y0 w (fun r => R.gap a (e (.inr i)) r.toNNReal) t=Wh A0 ε y0 w t ↔
      R.gap a (e (.inr i)) t=0 := by
    simpa only [Real.toNNReal_coe] using right_chart_contact_iff hε hA0 hin (by simpa only [Real.toNNReal_coe] using hg (e (.inr i))) (hR i)
  have hLu (i : Fin nL) : R.gap a (e (.inl i)) t≠0 := by
    simpa only [Real.toNNReal_coe] using left_chart_no_lower hε hin (hL i)
  have hRu (i : Fin nR) : R.gap a (e (.inr i)) t≠2*π := by
    simpa only [Real.toNNReal_coe] using right_chart_no_upper hε hin (hR i)
  have hSumL : (R.atCut a t).atGap (2*π)=∑ i : Fin nL,
      if Vh A0 ε y0 w (fun r => R.gap a (e (.inl i)) r.toNNReal) t=Wh A0 ε y0 w t
      then a.ρ (e (.inl i)) else 0 := by
    rw [cut_atGap_sum,← Equiv.sum_comp e,Fintype.sum_sum_type]
    simp only [Function.comp_apply,hRu,ite_false,Finset.sum_const_zero,add_zero,hL']
  have hSumR : (R.atCut a t).atGap 0=∑ i : Fin nR,
      if Vh A0 ε y0 w (fun r => R.gap a (e (.inr i)) r.toNNReal) t=Wh A0 ε y0 w t
      then a.ρ (e (.inr i)) else 0 := by
    rw [cut_atGap_sum,← Equiv.sum_comp e,Fintype.sum_sum_type]
    simp only [Function.comp_apply,hLu,ite_false,Finset.sum_const_zero,zero_add,hR']
  rw [ForceWord.ThresholdCondition,Finset.sum_filter,Finset.sum_filter,← hSumL,← hSumR,CircleWord.killed,or_comm]

end IGBlueprint.Lib.N21_1Pair
