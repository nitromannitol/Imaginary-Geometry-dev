import IGBlueprint.Lib.N7_4FinN
import IGBlueprint.Lib.N14_1Meas

/-!
# Node 7.4: the pair law for a second launch away from the first

`pair_law`: the joint law of the first and the second line in both orders of exposure.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N7_3Fin (Emb Side1 Walk Cls Fit FRel Trav Last Facts EndMean shut realPt_inj realPt_mem
  mem_opp sign_opp sign_ne)
open IGBlueprint.Lib.N17_2Chart (aff)

variable {k : ℝ} {s : Side} {w : Word} {e : ℝ}

/-- The field of the first line, read from the field of the second. -/
def back (k : ℝ) (s : Side) (e : ℝ) (g : HField) : HField := shift (shiftField (-e) g) (-hh k s)

theorem meas_back (e : ℝ) : Measurable (back k s e) := by
  have h : back k s e = fun g => shiftField (-e) (shift g (-hh k s)) :=
    funext fun g => (shiftField_shift _ _ _).symm
  rw [h]
  exact measurable_up _ _

theorem back_up (e : ℝ) (h : HField) : back k s e (shiftField e (shift h (hh k s))) = h := by
  unfold back
  have h1 := shiftField_undo (-e) (shift h (hh k s))
  rw [neg_neg] at h1
  rw [h1, shift_undo]

theorem up_back (e : ℝ) (g : HField) : shiftField e (shift (back k s e g) (hh k s)) = g := by
  unfold back
  have h1 := shift_undo (shiftField (-e) g) (-hh k s)
  rw [neg_neg] at h1
  rw [h1, shiftField_undo]

theorem back_law (hk : 0 < k) (w : Word) (e : ℝ) : ((oword k s w e).field k).map (back k s e) = w.field k := by
  rw [← oword_law hk s w e, Measure.map_map (meas_back e) (measurable_up _ _)]
  have : back k s e ∘ (fun h => shiftField e (shift h (hh k s))) = id := funext fun h => back_up e h
  rw [this, Measure.map_id]

theorem jw_snd (hk : 0 < k) {w : Word} (hw : w.ordered) (e : ℝ) :
    Jw k s w e = ((paired k (oword k s w e)).map fun p =>
      (graphPath k w (back k s e p.2), p.1.map (aff 1 e))).restrict (Prod.fst ⁻¹' Gd s) := by
  have ho : (oword k s w e).ordered := N5_2.word_ordered _ _ _ _
  have h1 : Measurable fun g : HField => (graphPath k (oword k s w e) g, g) :=
    (meas_graph hk ho).prodMk measurable_id
  have h2 : Measurable fun p : Curve × HField =>
      (graphPath k w (back k s e p.2), p.1.map (aff 1 e)) :=
    ((meas_graph hk hw).comp ((meas_back e).comp measurable_snd)).prodMk
      ((N61_1.measurable_cmap (N17_2Chart.continuous_aff one_pos e)).comp measurable_fst)
  have h3 : Measurable fun h : HField => shiftField e (shift h (hh k s)) := measurable_up _ _
  unfold Jw
  rw [← graph_pair hk ho, Measure.map_map h2 h1, ← oword_law hk s w e, Measure.map_map (h2.comp h1) h3]
  congr 2
  funext h
  show _ = (graphPath k w (back k s e (shiftField e (shift h (hh k s)))), _)
  rw [back_up]
  rfl

/-- The second line is simple and misses the first and the opposite ray. -/
def Sep (k : ℝ) (s : Side) (w : Word) (e : ℝ) (c : Curve) (h : HField) : Prop :=
  (graphPath k (oword k s w e) (shiftField e (shift h (hh k s)))).Simple ∧
    Disjoint (graphPath k (oword k s w e) (shiftField e (shift h (hh k s)))).trace s.opp.physicalRay ∧
      Disjoint c.openTrace ((graphPath k (oword k s w e) (shiftField e (shift h (hh k s)))).map (aff 1 e)).trace

theorem sep_points {c d Y : Curve} (hd : Line d) (hcd : d = c) (hg : c ∈ Gd s) (he : 0 < s.sign * e)
    (h1 : Disjoint Y.trace s.opp.physicalRay) (h2 : Disjoint c.openTrace (Y.map (aff 1 e)).trace) :
    ∀ p ∈ c.trace, p ≠ pole → p ∉ (Y.map (aff 1 e)).trace := by
  subst hcd
  rintro _ ⟨t, ht, rfl⟩ hp
  rcases ht.1.eq_or_lt with h3 | h3
  · rw [← h3, hd.zero, (map_facts' (N17_2Chart.continuous_aff one_pos e).continuousOn).2.2]
    rintro ⟨q, hq, h4⟩
    refine disjoint_left.1 h1 hq ⟨-e, ?_, ?_⟩
    · show 0 < s.opp.sign * -e
      rw [sign_opp]; linarith [neg_mul_neg s.sign e]
    · have h5 := aff_undo (-e) q
      rw [neg_neg, h4, ← N7_3Fin.realPt_zero, aff_real, zero_add] at h5
      exact h5
  · rcases ht.2.eq_or_lt with h4 | h4
    · exact absurd (h4 ▸ hg.1) hp
    · exact disjoint_left.1 h2 ⟨t, ⟨h3, h4⟩, rfl⟩

theorem sep_paired (hk : ordinary k) (h41 : Local41 k) (hw : w.ready) (he : 0 < s.sign * e)
    (ho : (oword k s w e).ready) (hlow : Low k s w e) :
    ∀ᵐ p ∂paired k w, p.1 ∈ Gd s → Sep k s w e p.1 p.2 := by
  have hpw : IsProbabilityMeasure (paired k w) := N4_5K.isProb_paired hk hw
  have hY : Measurable fun p : Curve × HField =>
      graphPath k (oword k s w e) (shiftField e (shift p.2 (hh k s))) :=
    (meas_graph hk.1 ho.1).comp ((measurable_up _ _).comp measurable_snd)
  have hm : MeasurableSet {p : Curve × HField | p.1 ∈ Gd s → Sep k s w e p.1 p.2} := by
    have h1 : MeasurableSet {p : Curve × HField | p.1 ∈ Gd s} := measurable_fst (measurableSet_gd s)
    have h2 : MeasurableSet {p : Curve × HField | Sep k s w e p.1 p.2} :=
      (hY N4_5I.measurableSet_simple).inter ((hY (N7_2Fin.measurableSet_av s.opp)).inter
        ((measurable_fst.prodMk ((N61_1.measurable_cmap (N17_2Chart.continuous_aff one_pos e)).comp hY))
          N14_1.measurableSet_disjoint_openTrace))
    exact h1.imp h2
  have hρ : paired k w = (paired k w).fst ⊗ₘ (paired k w).condKernel :=
    ((paired k w).disintegrate (paired k w).condKernel).symm
  rw [hρ, Measure.ae_compProd_iff hm, Measure.fst, N15_6.paired_fst hk.1 hw.1]
  filter_upwards [side_facts hk h41 hw he ho hlow, ae_line' hk hw] with c hc hL
  by_cases hg : c ∈ Gd s
  swap
  · exact Eventually.of_forall fun h hc => absurd hc hg
  filter_upwards [hc hg] with h hh _
  refine ⟨hh.1, hh.2.1, disjoint_left.2 ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact hh.2.2 _ ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩ (hL.alive t ⟨ht.1.le, ht.2⟩)

/-- **The two orders of exposure**, for a second launch away from the first. -/
theorem pair_law (hk : ordinary k) (h41 : Local41 k) (hw : w.ready) (hcan : can k w = w)
    (he : 0 < s.sign * e) (ho : (oword k s w e).ready) (hlow : Low k s w e) :
    PairLaw k s w e (Jw k s w e) := by
  have hpw : IsProbabilityMeasure (paired k w) := N4_5K.isProb_paired hk hw
  have hpo : IsProbabilityMeasure (paired k (oword k s w e)) := N4_5K.isProb_paired hk ho
  have hG := measurableSet_gd s
  have hG' : MeasurableSet (Prod.fst ⁻¹' Gd s : Set (Curve × Curve)) := measurable_fst hG
  have hl2 := meas_lin2 (s := s) hk.1 w e
  have hf1 : Measurable fun p : Curve × HField => (p.1, lin2 k s w e p.2) :=
    measurable_fst.prodMk (hl2.comp measurable_snd)
  have hb : Measurable fun g => graphPath k w (back k s e g) := (meas_graph hk.1 hw.1).comp (meas_back e)
  have hf2 : Measurable fun p : Curve × HField => (graphPath k w (back k s e p.2), p.1.map (aff 1 e)) :=
    (hb.comp measurable_snd).prodMk
      ((N61_1.measurable_cmap (N17_2Chart.continuous_aff one_pos e)).comp measurable_fst)
  refine ⟨?_, ?_, ?_⟩
  · have h1 : IsFiniteMeasure ((paired k w).map fun p => (p.1, lin2 k s w e p.2)) :=
      Measure.isFiniteMeasure_map _ _
    rw [jw_fst hk.1 hw.1]
    infer_instance
  · refine ⟨fun c => if c ∈ Gd s then ((paired k w).condKernel c).map (lin2 k s w e) else 0, ?_, ?_⟩
    · intro Ψ hΨ
      rw [jw_fst hk.1 hw.1] at hΨ ⊢
      rw [disint hf1 hG' hΨ, N15_6.paired_fst hk.1 hw.1]
      refine lintegral_congr fun c => ?_
      have h1 : ((paired k w).condKernel c).map (fun ω => (c, lin2 k s w e ω)) =
          (((paired k w).condKernel c).map (lin2 k s w e)).map (Prod.mk c) := by
        rw [Measure.map_map measurable_prodMk_left hl2]; rfl
      rw [h1, (measurableEmbedding_prodMk_left c).restrict_map,
        (measurableEmbedding_prodMk_left c).lintegral_map]
      by_cases hc : c ∈ Gd s
      · have h2 : Prod.mk c ⁻¹' (Prod.fst ⁻¹' Gd s : Set (Curve × Curve)) = univ := by ext; simp [hc]
        rw [h2, Measure.restrict_univ]
        show _ = ∫⁻ Y, Ψ (c, Y) ∂(if c ∈ Gd s then ((paired k w).condKernel c).map (lin2 k s w e) else 0)
        rw [ite_eq_left hc]
      · have h2 : Prod.mk c ⁻¹' (Prod.fst ⁻¹' Gd s : Set (Curve × Curve)) = ∅ := by ext; simp [hc]
        rw [h2, Measure.restrict_empty]
        show _ = ∫⁻ Y, Ψ (c, Y) ∂(if c ∈ Gd s then ((paired k w).condKernel c).map (lin2 k s w e) else 0)
        rw [ite_eq_right hc]
    · filter_upwards [inner_law hk h41 hw he ho hlow] with c hc
      refine ⟨fun h => ite_eq_right h, fun h => ?_⟩
      obtain ⟨x₀, h1, h2, h3⟩ := hc h
      exact ⟨x₀, h1, h2, (ite_eq_left h).trans h3⟩
  · refine ⟨fun Y => (((paired k (oword k s w e)).condKernel Y).map
      fun g => graphPath k w (back k s e g)).restrict (Gd s), ?_, fun Y => ?_, ?_, ?_⟩
    · have hrs : Measurable fun μ : Measure Curve => μ.restrict (Gd s) :=
        Measure.measurable_of_measurable_coe _ fun A hA => by
          simp only [Measure.restrict_apply hA]
          exact Measure.measurable_coe (hA.inter hG)
      exact hrs.comp ((Measure.measurable_map _ hb).comp
        (paired k (oword k s w e)).condKernel.measurable)
    · refine (Measure.restrict_apply_le _ _).trans ?_
      rw [Measure.map_apply hb MeasurableSet.univ]
      exact prob_le_one
    · intro Ψ hΨ
      rw [jw_snd hk.1 hw.1] at hΨ ⊢
      rw [disint hf2 hG' hΨ, N15_6.paired_fst hk.1 ho.1]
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
      -- facts on the field, read on the fibres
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
      by_cases hF : Fit s (oword k s w e) a
      · right
        obtain ⟨y₁, J, hB⟩ := reg_all hk.1 hF
        obtain ⟨o, hoy, hor⟩ := hB.root he
        have hor' := outer_word hk.1 hw hcan hB hoy hor
        obtain ⟨hm, hlaw⟩ := outer_law hk.1 (μ := (paired k (oword k s w e)).condKernel Y) ho hRg hF hfa hem
          (fun hf p hp => hcp (by rw [← ha]; exact hf) p (by rw [← ha]; exact hp)) (-hh k s) o
        refine ⟨a, o, ha, hRg, hF, (hoy.trans_le hB.le).le, hor, hor', ?_⟩
        refine two_lines hk h41 hw hcan he hB hoy hor Φ hm hlaw (meas_back e) (up_back e) ?_ ?_
        · filter_upwards [hA3] with g hg using hg.1.1
        · filter_upwards [hA3] with g hg hgd
          have h1 := hg.1.2 hgd
          unfold Sep at h1
          rw [up_back, show graphPath k (oword k s w e) g = Y from hg.2] at h1
          rw [ha]
          exact sep_points hg.1.1.2 (by rw [hcan]) hgd he h1.2.1 h1.2.2
      · left
        refine Measure.restrict_eq_zero.2 ?_
        rw [Measure.map_apply hb hG]
        refine measure_eq_zero_iff_ae_notMem.2 ?_
        filter_upwards [hA3] with g hg hgd
        have h1 := hg.1.2 hgd
        unfold Sep at h1
        rw [up_back, show graphPath k (oword k s w e) g = Y from hg.2] at h1
        exact hF (hfit (by rw [ha]; exact h1.1) (by rw [ha]; exact h1.2.1))

end IGBlueprint.Lib.N7_4Fin
