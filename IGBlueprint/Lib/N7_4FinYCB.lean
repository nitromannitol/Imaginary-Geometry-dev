import IGBlueprint.Lib.N7_4FinYCA

/-!
# Node 7.4: the pair of lines from any kernel for the first line given the second one

`jw_ext`: for a second launch away from the first one, the joint law is the integral of any kernel of the form
`ExtF`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N7_3Fin (Emb Fit Facts realPt_inj realPt_mem)
open IGBlueprint.Lib.N17_2Chart (aff)

variable {k : ℝ} {s : Side} {w : Word} {e : ℝ}

/-- The conditional law of the first line given the second one. -/
theorem jw_cond (hk : ordinary k) (h41 : Local41 k) (hw : w.ready) (hcan : can k w = w)
    (he : 0 < s.sign * e) (ho : (oword k s w e).ready) (hlow : Low k s w e) :
    ∃ J₀ : Curve → Measure Curve,
      (∀ Ψ : Curve × Curve → ℝ≥0∞, Measurable Ψ →
        ∫⁻ z, Ψ z ∂Jw k s w e = ∫⁻ Y, ∫⁻ c, Ψ (c, Y.map (aff 1 e)) ∂J₀ Y ∂chordal k (oword k s w e)) ∧
      ∀ᵐ Y ∂chordal k (oword k s w e), ∃ a, a.path = Y ∧ a ∈ N8_1Fin.Reg ∧ Facts (oword k s w e) a ∧
        (¬ Fit s (oword k s w e) a → J₀ Y = 0) ∧
        (Fit s (oword k s w e) a → ∃ o, s.sign * o ≤ 0 ∧ rch s a (realPt o) = realPt (-e) ∧
          Emb (rch s a) ∧
          J₀ Y = ((chordal k (wdOf k (hout k s (oword k s w e) a) o)).restrict (Gd s)).map
            fun m => m.map (aff 1 e ∘ rch s a ∘ aff 1 o)) := by
  have hpw : IsProbabilityMeasure (paired k w) := N4_5K.isProb_paired hk hw
  have hpo : IsProbabilityMeasure (paired k (oword k s w e)) := N4_5K.isProb_paired hk ho
  have hG := measurableSet_gd s
  have hG' : MeasurableSet (Prod.fst ⁻¹' Gd s : Set (Curve × Curve)) := measurable_fst hG
  have hb : Measurable fun g => graphPath k w (back k s e g) := (meas_graph hk.1 hw.1).comp (meas_back e)
  have hf2 : Measurable fun p : Curve × HField => (graphPath k w (back k s e p.2), p.1.map (aff 1 e)) :=
    (hb.comp measurable_snd).prodMk
      ((N61_1.measurable_cmap (N17_2Chart.continuous_aff one_pos e)).comp measurable_fst)
  refine ⟨fun Y => (((paired k (oword k s w e)).condKernel Y).map
      fun g => graphPath k w (back k s e g)).restrict (Gd s), ?_, ?_⟩
  · intro Ψ hΨ
    rw [jw_snd hk.1 hw.1]
    rw [disint hf2 hG' hΨ.aemeasurable, N15_6.paired_fst hk.1 ho.1]
    refine lintegral_congr fun Y => ?_
    have h1 : ((paired k (oword k s w e)).condKernel Y).map
        (fun ω => (graphPath k w (back k s e ω), Y.map (aff 1 e))) =
        (((paired k (oword k s w e)).condKernel Y).map fun g => graphPath k w (back k s e g)).map
          fun c => (c, Y.map (aff 1 e)) := by
      rw [Measure.map_map measurable_prodMk_right hb]; rfl
    rw [h1, (measurableEmbedding_prod_mk_right (Y.map (aff 1 e))).restrict_map,
      (measurableEmbedding_prod_mk_right (Y.map (aff 1 e))).lintegral_map]
    rfl
  · obtain ⟨Φ⟩ := nonempty_fam h41 (show (can k w).ready by rw [hcan]; exact hw)
    have hA : ∀ᵐ h ∂w.field k, (Φ.good h ∧ Line (graphPath k (can k w) h)) ∧
        (graphPath k w h ∈ Gd s → Sep k s w e (graphPath k w h) h) := by
      have h1 := (Φ.ae_good hk.1 (show (can k w).ordered by rw [hcan]; exact hw.1)).and
        (ae_line hk (show (can k w).ready by rw [hcan]; exact hw))
      rw [show (can k w).field k = w.field k by rw [hcan]] at h1
      exact h1.and (ae_graph hk.1 hw.1 (sep_paired hk h41 hw he ho hlow))
    rw [← back_law (s := s) hk.1 w e] at hA
    have hA1 := ae_of_ae_map (meas_back e).aemeasurable hA
    rw [← N4_1.paired_snd' hk.1 ho.1] at hA1
    have hA2 := ae_of_ae_map measurable_snd.aemeasurable hA1
    have hg0 : ∀ᵐ p ∂paired k (oword k s w e), graphPath k (oword k s w e) p.2 = p.1 := by
      rw [← graph_pair hk.1 ho.1]
      have h1 : Measurable fun g : HField => (graphPath k (oword k s w e) g, g) :=
        (meas_graph hk.1 ho.1).prodMk measurable_id
      have h2 : MeasurableSet {p : Curve × HField | graphPath k (oword k s w e) p.2 = p.1} :=
        measurableSet_eq_fun ((meas_graph hk.1 ho.1).comp measurable_snd) measurable_fst
      exact (ae_map_iff h1.aemeasurable h2).2 (Eventually.of_forall fun g => rfl)
    have hA3 := N6_3Fin.ae_condKernel (hA2.and hg0)
    have hcp := N6_3Fin.completed_pocket hk ho
    rw [N15_6.paired_fst hk.1 ho.1] at hA3 hcp
    filter_upwards [hA3, hcp, ae_region hk ho s] with Y hA3 hcp hR
    obtain ⟨a, ha, hRg, hfa, hem, hfit⟩ := hR
    refine ⟨a, ha, hRg, hfa, fun hF => ?_, fun hF => ?_⟩
    · refine Measure.restrict_eq_zero.2 ?_
      rw [Measure.map_apply hb hG]
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [hA3] with g hg hgd
      have h1 := hg.1.2 hgd
      unfold Sep at h1
      rw [up_back, show graphPath k (oword k s w e) g = Y from hg.2] at h1
      exact hF (hfit (by rw [ha]; exact h1.1) (by rw [ha]; exact h1.2.1))
    · obtain ⟨y₁, J, hB⟩ := reg_all hk.1 hF
      obtain ⟨o, hoy, hor⟩ := hB.root he
      have hor' := outer_word hk.1 hw hcan hB hoy hor
      obtain ⟨hm, hlaw⟩ := outer_law hk.1 (μ := (paired k (oword k s w e)).condKernel Y) ho hRg hF hfa hem
        (fun hf p hp => hcp (by rw [← ha]; exact hf) p (by rw [← ha]; exact hp)) (-hh k s) o
      refine ⟨o, (hoy.trans_le hB.le).le, hor, hB.data.emb, ?_⟩
      refine two_lines hk h41 hw hcan he hB hoy hor Φ hm hlaw (meas_back e) (up_back e) ?_ ?_
      · filter_upwards [hA3] with g hg using hg.1.1
      · filter_upwards [hA3] with g hg hgd
        have h1 := hg.1.2 hgd
        unfold Sep at h1
        rw [up_back, show graphPath k (oword k s w e) g = Y from hg.2] at h1
        rw [ha]
        exact sep_points hg.1.1.2 (by rw [hcan]) hgd he h1.2.1 h1.2.2

/-- **The joint law from a kernel for the first line given the second one.** -/
theorem jw_ext (hk : ordinary k) (h41 : N5_2Fin.Local41 k) (he : 0 < s.sign * e) (h : St k s w e)
    {J₂ : Curve → Measure Curve} (hJ : ExtF k s w e J₂) {Ψ : Curve × Curve → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ z, Ψ z ∂Jw k s w e =
      ∫⁻ Y, ∫⁻ c, Ψ (c, Y.map (aff 1 e)) ∂J₂ Y ∂chordal k (oword k s w e) := by
  obtain ⟨J₀, h1, h2⟩ := jw_cond hk h41 h.rdy h.can he h.out h.low
  rw [h1 Ψ hΨ]
  refine lintegral_congr_ae ?_
  filter_upwards [h2, hJ.2.2] with Y ⟨a, ha, haR, haF, a0, a1⟩ ⟨b, hb, hbR, hbF, b0, b1⟩
  obtain rfl : a = b := facts_eq haF hbF haR (ha.trans hb.symm)
  have e1 : J₀ Y = J₂ Y := by
    by_cases hF : Fit s (oword k s w e) a
    · obtain ⟨o, -, ho2, hE, ho3⟩ := a1 hF
      obtain ⟨o', -, ho2', -, ho3'⟩ := b1 hF
      obtain rfl : o = o' := realPt_inj (hE.inj (realPt_mem _) (realPt_mem _) (ho2.trans ho2'.symm))
      rw [ho3, ho3']
    · rw [a0 hF, b0 hF]
  rw [e1]

end IGBlueprint.Lib.N7_4Fin
