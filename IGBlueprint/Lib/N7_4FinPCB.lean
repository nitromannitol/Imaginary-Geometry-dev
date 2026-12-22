import IGBlueprint.Lib.N7_4FinPCA
import IGBlueprint.Lib.N5_3Closed

/-!
# Node 7.4: the pair law for constant words and two lines from one point

`two_sides`: node 5.3 for the two lines of a constant word. `pair_const_jw`, `pair_const`: the joint law
of the two lines from `0` in both orders of exposure.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N7_3Fin (Emb Side1 Fit sign_opp sign_ne realPt_zero)
open IGBlueprint.Lib.N17_2Chart (aff)

variable {k : ℝ} {s : Side} {w : Word}

theorem aff_zero' : aff 1 0 = (id : SphereMap) := funext aff_zero

theorem lin2_zero (h : HField) :
    lin2 k s w 0 h = graphPath k (oword k s w 0) (shift h (hh k s)) := by
  unfold lin2
  rw [shiftField_zero, aff_zero', N1_1.map_id]

theorem oword_law0 (hk : 0 < k) (s : Side) (w : Word) :
    (w.field k).map (fun h => shift h (hh k s)) = (oword k s w 0).field k := by
  rw [← oword_law hk s w 0]
  simp only [shiftField_zero]

theorem measurable_shift (c : ℝ) : Measurable fun h : HField => shift h c := by
  have := measurable_up c 0
  simpa only [shiftField_zero] using this

/-- Integrals of almost everywhere measurable functions against a joint law. -/
theorem lint_comp {μ : Measure Curve} [IsFiniteMeasure μ] {K : Kernel Curve Curve} [IsMarkovKernel K]
    {Ψ : Curve × Curve → ℝ≥0∞} (h : AEMeasurable Ψ (μ ⊗ₘ K)) :
    ∫⁻ z, Ψ z ∂(μ ⊗ₘ K) = ∫⁻ c, ∫⁻ y, Ψ (c, y) ∂K c ∂μ := by
  rw [lintegral_congr_ae h.ae_eq_mk, Measure.lintegral_compProd h.measurable_mk]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.ae_ae_of_ae_compProd h.ae_eq_mk] with c hc
  exact lintegral_congr_ae (hc.mono fun y hy => hy.symm)

/-- **Node 5.3 for the two lines of a constant word.** -/
theorem two_sides (hk : ordinary k) (hw : w.legal) (hr : Raywise w) (ho : (oword k s w 0).legal) :
    ∃ G₁ G₂ : HField → HField,
      Conditional (w.field k) (graphPath k w) (fun h => (lin2 k s w 0 h, G₁ h))
        (ReadsSecond k s (oword k s w 0) (avoid k)) ∧
      Conditional (w.field k) (lin2 k s w 0) (fun h => (graphPath k w h, G₂ h))
        (ReadsSecond k s.opp w (avoid k)) := by
  have hP : IsProbabilityMeasure (w.field k) := N7_1F.isProb_word k w
  have hl := lam_pos hk.1
  have hd : 0 < 2 * lp k := by
    rw [lp_eq hk.1]
    have := mul_pos hl hk.1
    linarith
  have hb : 2 * lp k / lam k - 2 = avoid k := by
    rw [lp_eq hk.1]
    unfold avoid
    field_simp
    ring
  have hro := raywise_oword (s := s) hk.1 hw.1 hr
  have h1 : PathOf k w (w.field k) id (graphPath k w) :=
    N5_3Fin.path_of_graph hk.1 hw.1 ⟨aemeasurable_id, Measure.map_id⟩
  have h2 : PathOf k (oword k s w 0) (w.field k) (fun h => shift h (hh k s)) (lin2 k s w 0) := by
    have := N5_3Fin.path_of_graph hk.1 ho.1 (P := w.field k) (X := fun h => shift h (hh k s))
      ⟨(measurable_shift _).aemeasurable, oword_law0 hk.1 s w⟩
    rwa [show (fun h => graphPath k (oword k s w 0) (shift h (hh k s))) = lin2 k s w 0 from
      funext fun h => (lin2_zero h).symm] at this
  have hdif := fun x h3 h4 => heights_oword (x := x) hk.1 hw.1 hr s h3 h4
  cases s
  · have hh1 : hh k .left = 2 * lp k := by unfold hh; simp only [Side.sign]; ring
    have h3 : (fun h : HField => shift (shift h (hh k .left)) (-(2 * lp k))) = id := funext fun h => by
      rw [← hh1, shift_undo]; rfl
    have h5 := N5_3Fin.n5_3 (w.field k) hP k (2 * lp k) hk hd (oword k .left w 0) w ho hw
      (fun x hx => by
        rw [mem_union, not_or] at hx
        rw [hdif x hx.2 hx.1, hh1]) (fun _ => ⟨hro, hr⟩) (fun h => shift h (hh k .left))
      (lin2 k .left w 0) (graphPath k w) h2 (by rw [h3]; exact h1)
    rw [hb] at h5
    exact ⟨_, _, h5.2, h5.1⟩
  · have hh1 : hh k .right = -(2 * lp k) := by unfold hh; simp only [Side.sign]; ring
    have h5 := N5_3Fin.n5_3 (w.field k) hP k (2 * lp k) hk hd w (oword k .right w 0) hw ho
      (fun x hx => by
        rw [mem_union, not_or] at hx
        rw [hdif x hx.1 hx.2, hh1]; ring) (fun _ => ⟨hr, hro⟩) id
      (graphPath k w) (lin2 k .right w 0) h1 (by rw [← hh1]; exact h2)
    rw [hb] at h5
    exact ⟨_, _, h5.1, h5.2⟩

/-- **The pair law for constant words and two lines from `0`**, for the joint law of the two lines. -/
theorem pair_const_jw (hk : ordinary k) (hw : w.legal) (hr : Raywise w) (ho : (oword k s w 0).legal) :
    PairLaw k s w 0 (Jw k s w 0) := by
  have hP : IsProbabilityMeasure (w.field k) := N7_1F.isProb_word k w
  have hro := raywise_oword (s := s) hk.1 hw.1 hr
  have hG := measurableSet_gd s
  have hL := meas_graph hk.1 hw.1
  have hR := meas_lin2 (s := s) hk.1 w 0
  have hRl : (w.field k).map (lin2 k s w 0) = chordal k (oword k s w 0) := by
    rw [← chordal_map hk.1 ho.1, ← oword_law0 hk.1 s w,
      Measure.map_map (meas_graph hk.1 ho.1) (measurable_shift _)]
    exact congrArg (Measure.map · _) (funext fun h => lin2_zero h)
  have hdiv := hh_div hk.1 s
  have hsq := N7_3Fin.sign_sq s
  have hc := cum_oword hk.1 hw.1 hr s
  have ha : avoid k = k / 2 - 2 := rfl
  have hs1 : s.sign * s.sign * (k / 2) = k / 2 := by rw [hsq, one_mul]
  have hs2 : s.opp.sign * s.sign * (k / 2) = -(k / 2) := by rw [sign_opp, neg_mul, neg_mul, hs1]
  have hav : -2 < avoid k := by rw [ha]; linarith [hk.1]
  have h1 : avoid k ≤ w.cum s 0 := by
    have := ho.2 s 0 le_rfl
    rw [hc s le_rfl, hs1] at this
    rw [ha]; linarith
  have h2 : avoid k ≤ (oword k s w 0).cum s.opp 0 := by
    have := hw.2 s.opp 0 le_rfl
    rw [hc s.opp le_rfl, hs2, ha]; linarith
  have e1 : s.sign * (hh k s / lam k) = -(k / 2) := by rw [hdiv, mul_neg, ← mul_assoc, hs1]
  have e2 : s.opp.sign * (-hh k s / lam k) = -(k / 2) := by
    rw [neg_div, hdiv, neg_neg, ← mul_assoc, hs2]
  obtain ⟨G₁, G₂, h3, h4⟩ := two_sides hk hw hr ho
  obtain ⟨K₁, hK₁, hm₁, hae₁⟩ := one_order hk (t := hh k s) hw hr (chordal_map hk.1 hw.1) hro
    (by rw [e1, hc s le_rfl, hs1]; ring) (by rw [e1, ha]; ring) hav (ho.2 s 0 le_rfl) h1 h3
  obtain ⟨K₂, hK₂, hm₂, hae₂⟩ := one_order hk (t := -hh k s) ho hro hRl hr
    (by rw [e2, hc s.opp le_rfl, hs2]; ring) (by rw [e2, ha]; ring) hav (hw.2 s.opp 0 le_rfl) h2 h4
  have hpc : IsProbabilityMeasure (chordal k w) := StageLaw.isProbabilityMeasure_chordal hk.1 hw.1
  have hpo : IsProbabilityMeasure (chordal k (oword k s w 0)) := StageLaw.isProbabilityMeasure_chordal hk.1 ho.1
  have hJ : Jw k s w 0 = (w.field k).map fun h => (graphPath k w h, lin2 k s w 0 h) := by
    unfold Jw
    refine Measure.restrict_eq_self_of_ae_mem ((ae_map_iff (hL.prodMk hR).aemeasurable (measurable_fst hG)).2 ?_)
    exact (ae_chordal hk.1 hw.1).1 (hae₁.mono fun c h => h.2.2.1)
  have hJ₁ : Jw k s w 0 = chordal k w ⊗ₘ K₁ := hJ.trans hm₁
  have hJ₂ : Jw k s w 0 = (chordal k (oword k s w 0) ⊗ₘ K₂).map Prod.swap := by
    rw [← hm₂, Measure.map_map measurable_swap (hR.prodMk hL)]
    exact hJ
  refine ⟨by rw [hJ₁]; infer_instance, ⟨K₁, fun Ψ hΨ => ?_, ?_⟩,
    ⟨K₂, K₂.measurable, fun Y => prob_le_one, fun Ψ hΨ => ?_, ?_⟩⟩
  · rw [hJ₁] at hΨ ⊢
    exact lint_comp hΨ
  · filter_upwards [hae₁] with c ⟨_, hLc, hg, _, hK⟩
    refine ⟨fun h => absurd hg h, fun _ => ⟨0, by simp, ?_, ?_⟩⟩
    · rw [realPt_zero]
      exact (side1_pk hLc hg).ends.1
    · rw [aff_zero']
      exact hK
  · simp only [aff_zero', N1_1.map_id]
    rw [hJ₂] at hΨ ⊢
    rw [lintegral_map' hΨ measurable_swap.aemeasurable]
    exact lint_comp (hΨ.comp_measurable measurable_swap)
  · have hpp : IsProbabilityMeasure (paired k (oword k s w 0)) :=
      N4_5K.isProb_paired hk (N5_2.ready_of_legal ho)
    filter_upwards [hae₂, ae_region hk (N5_2.ready_of_legal ho) s] with Y ⟨hgY, hLY, hg, hleg, hK⟩
      ⟨a, haY, hReg, _, _, hfit⟩
    have hF : Fit s (oword k s w 0) a := hfit (by rw [haY]; exact hgY.1) (by rw [haY]; exact hg.2.2)
    have hlife : a.life = ⊤ := by
      by_contra hne
      have h5 := N7_3Fin.finish_eq hF.gen
      rw [ite_eq_right hne, haY, hg.1] at h5
      exact OnePoint.coe_ne_infty _ h5.symm
    have hrch : rch s a = (pk s.opp Y).chart := by
      unfold rch
      rw [ite_eq_left hlife, haY]
    have hout' : hout k s (oword k s w 0) a =
        fun y => (pk s.opp Y).pocketHeights (oword k s w 0) k y + -hh k s := by
      unfold hout rht
      rw [ite_eq_left hlife, haY]
    refine .inr ⟨a, 0, haY, hReg, hF, by simp, ?_, ?_, ?_⟩
    · rw [hrch, neg_zero, realPt_zero]
      exact (side1_pk hLY hg).ends.1
    · rw [hout']
      exact N5_2.ready_of_legal hleg
    · rw [hrch, hout', hK, aff_zero']
      congr 1
      refine (Measure.restrict_eq_self_of_ae_mem ?_).symm
      have hq := side1_pk hLY hg
      have hqs := pk_side hq
      refine (ae_gd hk hleg fun r h0 => ?_).mono fun m hm => hm.2.2
      have h6 := (cum_pocket hk.1 ho.1 hro hq.chord (-hh k s) h0).2
      rw [hqs, opp_opp, e2] at h6
      rw [h6, ha]
      linarith

/-- **The pair law for constant words and two lines from one point.** -/
theorem pair_const {k : ℝ} {s : Side} {w : Word} (hk : ordinary k) (hw : w.legal) (hr : Raywise w)
    (hcan : N7_4Fin.can k w = w) (ho : (oword k s w 0).legal) : ∃ J, PairLaw k s w 0 J :=
  ⟨_, pair_const_jw hk hw hr ho⟩

end IGBlueprint.Lib.N7_4Fin
