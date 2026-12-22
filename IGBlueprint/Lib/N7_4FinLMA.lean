import IGBlueprint.Lib.N7_4FinLM
import IGBlueprint.Lib.N7_4FinPCB
import IGBlueprint.Lib.N7_4FinBD
import IGBlueprint.Lib.N7_4FinYCA
import IGBlueprint.Lib.N7_4FinW

/-!
# Node 7.4: the law of two cut lines is above the law of the pair

`YCut`, `MCut`: the cuts of the second and of the first line, as statements. `line_A`, `line_B`: a mean over
the two lines cut at the exit of a ball is at most `lawA`, and at most `lawB`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_2Fin (shiftField)
open IGBlueprint.Lib.N17_2Chart (aff)
open IGBlueprint.Lib.N7_3Fin (realPt_zero)
open IGBlueprint.Lib.N8_3Fin (cut farSet isClosed_farSet measurable_cut pt_mem_farSet)
open IGBlueprint.Lib.N10_6Fin (ES ES_spec)
open IGBlueprint.Lib.N10_7Fin (exitS exitS_valid exit_spec)

variable {k : ℝ} {s : Side} {w : Word} {e : ℝ}

/-- **The restart of the second line** (`y_cut`), as a statement. -/
def YCut (k : ℝ) : Prop :=
  ordinary k → N5_2Fin.Local41 k → ∀ {s : Side} {w : Word} {e : ℝ} {F : Set Sph}, 0 ≤ s.sign * e → St k s w e →
    IsClosed F → pt 0 ∉ F →
    (∀ᵐ b ∂stageLaw k (oword k s w e), Cl F s.opp b) → ∀ {J₂ : Curve → Measure Curve}, ExtF k s w e J₂ →
    ∀ {Ψ : Curve × Curve → ℝ≥0∞}, Measurable Ψ →
    ∫⁻ Y, ∫⁻ c, Ψ (c, Y.map (aff 1 e)) ∂J₂ Y ∂chordal k (oword k s w e) =
      ∫⁻ b, ∫⁻ z, Ψ (z.1.map (yC s e b (cT F b)),
          ((b.segment (cT F b)).map (aff 1 e)).join (z.2.map (yC s e b (cT F b))))
        ∂Jw k s (yW k s w e b (cT F b)) (yE s e b (cT F b)) ∂stageLaw k (oword k s w e)

/-- **The restart of the first line** (`m_cut`), as a statement. -/
def MCut (k : ℝ) : Prop :=
  ordinary k → N5_2Fin.Local41 k → ∀ {s : Side} {w : Word} {e : ℝ} {F : Set Sph}, 0 ≤ s.sign * e → St k s w e →
    IsClosed F → pt 0 ∉ F →
    (∀ᵐ a ∂stageLaw k w, Cl F s a) → ∀ {J : Measure (Curve × Curve)} [IsFiniteMeasure J], FstLaw k s w e J →
    ∀ {Ψ : Curve × Curve → ℝ≥0∞}, Measurable Ψ →
    ∫⁻ z, Ψ z ∂J =
      ∫⁻ a, ∫⁻ z, Ψ ((a.segment (cT F a)).join (z.1.map (a.zipChart (cT F a))),
          z.2.map (a.zipChart (cT F a)))
        ∂Jw k s (mW k w a (cT F a)) (mE s e a (cT F a)) ∂stageLaw k w

/-! ### A cut of a joined curve -/

/-- A joined curve whose first piece ends in `F`, cut at `F`. -/
theorem join_through {A B : Curve} (hab : A.finish = B.start) {F : Set Sph} (hF : IsClosed F)
    (hA : A.finish ∈ F) : (A.join B).through F = A.through F := by
  rw [WindSwap.join_eq hab]
  obtain ⟨σ, h1, h2⟩ := raw_first (WindSwap.pj hab) hF
  let m : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hm : WindSwap.pj hab m ∈ F := by
    rw [N7_3Fin.pj_apply, ite_eq_left (le_refl (1 / 2 : ℝ)), show 2 * (m : ℝ) = 1 by
      show (2 : ℝ) * (1 / 2) = 1; norm_num]
    exact hA
  have hσ : σ ≤ m := not_lt.1 fun h => h1 m h hm
  have hp : WindSwap.pj hab σ ∈ F := h2.elim id fun h => by
    have h3 : (σ : ℝ) ≤ 1 / 2 := hσ
    rw [h, Icc.coe_one] at h3
    norm_num at h3
  rw [← raw_through _ hσ h1 hp]
  congr 1
  refine Eq.trans (congrArg Curve.ofRaw (ContinuousMap.ext fun u => ?_)) (N17_2Chart.ofRaw_rep A)
  show WindSwap.pj hab (N6_1C.tmul m u) = A.rep u
  have h3 : ((N6_1C.tmul m u : unitInterval) : ℝ) = 1 / 2 * u := rfl
  rw [N7_3Fin.pj_apply, h3, ite_eq_left (by linarith [u.2.2]), ← N1_2.run_eq_rep]
  congr 1
  ring

/-- A curve cut twice at the same set. -/
theorem through_idem {c : Curve} (hc : c.trace ⊆ closure half) {F : Set Sph} (hF : IsClosed F) :
    (c.through F).through F = c.through F := by
  have h := cut_map (f := id) hc continuousOn_id hF hF fun q _ h => h
  rwa [N1_1.map_id, N1_1.map_id] at h

/-- The piece of a stage up to its exit from a ball. -/
theorem seg_facts {R : ℝ} (hR : 0 < R) {a : Stage} (ha : a ∈ ES (exitS R)) :
    a.segment (exT R a) = cut R a.path ∧ (a.segment (exT R a)).finish = a.zipChart (exT R a) (pt 0) ∧
      (a.segment (exT R a)).finish ∈ farSet R ∧ cut R (a.segment (exT R a)) = cut R a.path := by
  have hn := near_of hR ha
  have h1 : a.segment (exT R a) = cut R a.path := (ES_spec (exitS_valid R) ha).2.2.1
  have h2 : (a.segment (exT R a)).finish = pt (a.η (exT R a)) := by
    rw [N8_2Fin.segment_raw (N2_5.continuous_eta_of_generated hn.gst.1), N4_3Rep.finish_ofRaw]
    show pt (a.η ((exT R a : ℝ) * ((1 : unitInterval) : ℝ)).toNNReal) = _
    rw [Icc.coe_one, mul_one, Real.toNNReal_coe]
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [h2, (N10_7Fin.zp_stage hn.gst hn.pos hn.lt).2.1]
  · rw [h2, pt_mem_farSet]
    exact (exit_spec hR ha).2.2.ge
  · rw [h1]
    exact through_idem (N4_1.trace_path_subset hn.gst.1) (isClosed_farSet R)

theorem cut_seg_join {R : ℝ} (hR : 0 < R) {a : Stage} (ha : a ∈ ES (exitS R)) {B : Curve}
    (hB : B.start = a.zipChart (exT R a) (pt 0)) : cut R ((a.segment (exT R a)).join B) = cut R a.path := by
  obtain ⟨-, h2, h3, h4⟩ := seg_facts hR ha
  exact (join_through (h2.trans hB.symm) (isClosed_farSet R) h3).trans h4

/-! ### The two lines of a joint law -/

theorem meas_two (hk : 0 < k) (hw : w.ordered) (e : ℝ) :
    Measurable fun h : HField => (graphPath k w h, lin2 k s w e h) :=
  (meas_graph hk hw).prodMk (meas_lin2 hk w e)

/-- The law of the second line. -/
theorem lin2_law (hk : 0 < k) (s : Side) (w : Word) (e : ℝ) :
    (w.field k).map (fun h => graphPath k (oword k s w e) (shiftField e (shift h (hh k s)))) =
      chordal k (oword k s w e) := by
  have ho : (oword k s w e).ordered := N5_2.word_ordered _ _ _ _
  rw [← chordal_map hk ho, ← oword_law hk s w e, Measure.map_map (meas_graph hk ho) (measurable_up _ _)]
  rfl

/-- What holds for almost every first line and almost every second line holds for almost every pair. -/
theorem ae_jw (hk : 0 < k) (hw : w.ordered) (e : ℝ) {P Q : Curve → Prop} (hP : ∀ᵐ c ∂chordal k w, P c)
    (hQ : ∀ᵐ Y ∂chordal k (oword k s w e), Q (Y.map (aff 1 e))) : ∀ᵐ z ∂Jw k s w e, P z.1 ∧ Q z.2 := by
  have : IsProbabilityMeasure (w.field k) := N7_1F.isProb_word k w
  have ho : (oword k s w e).ordered := N5_2.word_ordered _ _ _ _
  refine ae_restrict_of_ae (AeFactor.ae_map_of_ae (meas_two hk hw e) (p := fun z => P z.1 ∧ Q z.2) ?_)
  have h1 := (ae_chordal hk hw).1 hP
  rw [← lin2_law hk s w e] at hQ
  have h2 := ae_of_ae_map ((meas_graph hk ho).comp (measurable_up (hh k s) e)).aemeasurable hQ
  filter_upwards [h1, h2] with h h3 h4 using ⟨h3, h4⟩

/-- Means over the first line. -/
theorem jw_fst_le (hk : 0 < k) (hw : w.ordered) (e : ℝ) {H : Curve → ℝ≥0∞}
    (hH : AEMeasurable H (chordal k w)) : ∫⁻ z, H z.1 ∂Jw k s w e ≤ ∫⁻ c, H c ∂chordal k w := by
  refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans
    ((lintegral_map_le _ (meas_two hk hw e).aemeasurable).trans (le_of_eq ?_))
  rw [← chordal_map hk hw] at hH ⊢
  exact (lintegral_map' hH (meas_graph hk hw).aemeasurable).symm

/-- Means over the second line. -/
theorem jw_snd_le (hk : 0 < k) (hw : w.ordered) (e : ℝ) {H : Curve → ℝ≥0∞}
    (hH : AEMeasurable (fun Y => H (Y.map (aff 1 e))) (chordal k (oword k s w e))) :
    ∫⁻ z, H z.2 ∂Jw k s w e ≤ ∫⁻ Y, H (Y.map (aff 1 e)) ∂chordal k (oword k s w e) := by
  have ho : (oword k s w e).ordered := N5_2.word_ordered _ _ _ _
  refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans
    ((lintegral_map_le _ (meas_two hk hw e).aemeasurable).trans (le_of_eq ?_))
  rw [← lin2_law hk s w e] at hH ⊢
  exact (lintegral_map' hH ((meas_graph hk ho).comp (measurable_up (hh k s) e)).aemeasurable).symm

/-- Almost every path starts at the origin. -/
theorem ae_start (hk : 0 < k) (hw : w.ordered) :
    ∀ᵐ c ∂chordal k w, c.trace ⊆ closure half ∧ c.start = pt 0 := by
  refine (N3_2.ae_trace hk hw).and ?_
  have := PathMeasurable.sph_borel
  refine (ae_map_iff (PathMeasurable.aemeasurable_path hk hw)
    (N1_1.measurable_start (isClosed_singleton (x := pt 0)).measurableSet)).2 ?_
  filter_upwards [N10_6Fin.ae_Gd hk hw] with a ha
  exact (N4_3Start.path_start (N10_6Fin.Gd.gst ha).1).trans realPt_zero

/-! ### The bounds -/

/-- **The pair cut at a small radius is below `lawA`.** -/
theorem line_A (hk : ordinary k) (h41 : N5_2Fin.Local41 k) (hm : MCut k) (h : St k s w 0) {R : ℝ} (hR : 0 < R)
    (hc : ∀ᵐ a ∂stageLaw k w, Cl (farSet R) s a) {J : Measure (Curve × Curve)} [IsFiniteMeasure J]
    (hJ : FstLaw k s w 0 J) {G : Curve × Curve → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ z, G (cut R z.1, cut R z.2) ∂J ≤ lawA k s w R G := by
  have hF0 : pt 0 ∉ farSet R := fun h => by
    rw [pt_mem_farSet, norm_zero] at h; linarith
  have hC := measurable_cut R
  rw [hm hk h41 (by simp) h (isClosed_farSet R) hF0 hc hJ (Ψ := fun z => G (cut R z.1, cut R z.2))
    (hG.comp ((hC.comp measurable_fst).prodMk (hC.comp measurable_snd)))]
  refine lintegral_mono_ae ?_
  filter_upwards [hc, N7_2Fin.ae_facts hk h.rdy] with a ha hf
  have ha' : a ∈ ES (exitS R) := ha.1
  have hn := near_of hR ha'
  show ∫⁻ z, G (cut R ((a.segment (exT R a)).join (z.1.map (a.zipChart (exT R a)))),
      cut R (z.2.map (a.zipChart (exT R a)))) ∂Jw k s (mW k w a (exT R a)) (mE s 0 a (exT R a)) ≤
    ∫⁻ Y, G (cut R a.path, cut R (Y.map (a.zipChart (exT R a) ∘ aff 1 (flk s a (exT R a)))))
      ∂chordal k (sw k s (hh k s) w a (exT R a))
  set T := exT R a
  have hro : (a.reword w T).ordered := by
    rw [reword_eq hn.gst.2.1 hn.gst.2.2 hf.2.2.2.2.1 hn.lt]
    exact im_ordered (N10_6Fin.contRD hn.gst) T.coe_nonneg h.rdy.1
  have hE : mE s 0 a T = flk s a T := by
    cases s
    · show -InteractingSLE.MartChar.RealFlow.rightImg (fun s => -a.toDrive.realDriver s) (-0) T -
        a.toDrive.realDriver T = _
      rw [neg_zero]; rfl
    · rfl
  have hmo : (mW k w a T).ordered := N5_2.word_ordered _ _ _ _
  have hO : oword k s (mW k w a T) (mE s 0 a T) = sw k s (hh k s) w a T := by
    rw [oword_eq, hE]
    unfold mW sw
    rw [(can_facts hk.1 hro).2.2.1]
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hz : ContinuousOn (a.zipChart T) (closure half) := (N10_7Fin.zp_stage hn.gst hn.pos hn.lt).1.cont
  have hmm : ∀ Y : Curve, Y.trace ⊆ closure half →
      (Y.map (aff 1 (mE s 0 a T))).map (a.zipChart T) = Y.map (a.zipChart T ∘ aff 1 (flk s a T)) :=
    fun Y hY => by
      rw [N17_2Chart.map_map hK hK hY (N17_2Chart.continuous_aff one_pos _).continuousOn
        (N17_2Chart.mapsTo_aff one_pos _) hz, hE]
  have ht2 := N3_2.ae_trace hk.1 (N5_2.word_ordered _ _ _ _ : (oword k s (mW k w a T) (mE s 0 a T)).ordered)
  have hae : ∀ᵐ Y ∂chordal k (oword k s (mW k w a T) (mE s 0 a T)),
      G (cut R a.path, cut R ((Y.map (aff 1 (mE s 0 a T))).map (a.zipChart T))) =
        G (cut R a.path, cut R (Y.map (a.zipChart T ∘ aff 1 (flk s a T)))) :=
    ht2.mono fun Y hY => by rw [hmm Y hY]
  have hG' : Measurable fun y => G (cut R a.path, cut R y) := hG.comp (measurable_prodMk_left.comp hC)
  calc _ = ∫⁻ z, G (cut R a.path, cut R (z.2.map (a.zipChart T)))
        ∂Jw k s (mW k w a T) (mE s 0 a T) := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_jw (Q := fun _ => True) hk.1 hmo (mE s 0 a T) (ae_start hk.1 hmo)
          (Eventually.of_forall fun _ => trivial)] with z hz'
        have h1 := (N7_3Fin.map_facts hz'.1.1 hz).1
        rw [hz'.1.2] at h1
        rw [cut_seg_join hR ha' h1]
    _ ≤ ∫⁻ Y, G (cut R a.path, cut R ((Y.map (aff 1 (mE s 0 a T))).map (a.zipChart T)))
        ∂chordal k (oword k s (mW k w a T) (mE s 0 a T)) := by
        refine jw_snd_le hk.1 hmo (mE s 0 a T)
          (H := fun y => G (cut R a.path, cut R (y.map (a.zipChart T)))) ?_
        exact (hG'.comp_aemeasurable (N17_2Chart.aemeasurable_map hK (hn.chart_cont _) ht2)).congr
          (hae.mono fun Y hY => hY.symm)
    _ = _ := by rw [lintegral_congr_ae hae, hO]

/-- **The pair in the other order, cut at a small radius, is below `lawB`.** -/
theorem line_B (hk : ordinary k) (h41 : N5_2Fin.Local41 k) (hy : YCut k) (h : St k s w 0) {R : ℝ} (hR : 0 < R)
    (hc : ∀ᵐ b ∂stageLaw k (oword k s w 0), Cl (farSet R) s.opp b) {J₂ : Curve → Measure Curve}
    (hJ : ExtF k s w 0 J₂) {G : Curve × Curve → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ Y, ∫⁻ c, G (cut R c, cut R Y) ∂J₂ Y ∂chordal k (oword k s w 0) ≤ lawB k s w R G := by
  have hF0 : pt 0 ∉ farSet R := fun h => by
    rw [pt_mem_farSet, norm_zero] at h; linarith
  have hC := measurable_cut R
  have h1 := hy hk h41 (by simp) h (isClosed_farSet R) hF0 hc hJ (Ψ := fun z => G (cut R z.1, cut R z.2))
    (hG.comp ((hC.comp measurable_fst).prodMk (hC.comp measurable_snd)))
  simp only [aff_zero', N1_1.map_id] at h1
  rw [h1]
  refine lintegral_mono_ae ?_
  filter_upwards [hc] with b hb
  have hb' : b ∈ ES (exitS R) := hb.1
  have hn := near_of hR hb'
  have hE : -yE s 0 b (exT R b) = flk s.opp b (exT R b) := by
    unfold yE
    rw [neg_neg, neg_zero]
    cases s
    · rfl
    · show -InteractingSLE.MartChar.RealFlow.rightImg (fun s => -b.toDrive.realDriver s) (-0) (exT R b) -
        b.toDrive.realDriver (exT R b) = _
      rw [neg_zero]; rfl
  have hW : yW k s w 0 b (exT R b) = sw k s.opp (-hh k s) (oword k s w 0) b (exT R b) := by
    unfold yW; rw [hE]; rfl
  have hyC : yC s 0 b (exT R b) = b.zipChart (exT R b) ∘ aff 1 (flk s.opp b (exT R b)) := by
    unfold yC; rw [hE, aff_zero']; rfl
  show ∫⁻ z, G (cut R (z.1.map (yC s 0 b (exT R b))),
      cut R ((b.segment (exT R b)).join (z.2.map (yC s 0 b (exT R b)))))
        ∂Jw k s (yW k s w 0 b (exT R b)) (yE s 0 b (exT R b)) ≤ _
  have hE' : yE s 0 b (exT R b) = -flk s.opp b (exT R b) := by rw [← hE, neg_neg]
  rw [hyC, hW, hE']
  set T := exT R b
  set v := sw k s.opp (-hh k s) (oword k s w 0) b T
  have hvo : v.ordered := N5_2.word_ordered _ _ _ _
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hz := hn.chart_cont (flk s.opp b T)
  have hG' : Measurable fun x => G (cut R x, cut R b.path) := hG.comp (measurable_prodMk_right.comp hC)
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (jw_fst_le hk.1 hvo (-flk s.opp b T)
    (H := fun c => G (cut R (c.map (b.zipChart T ∘ aff 1 (flk s.opp b T))), cut R b.path))
    (hG'.comp_aemeasurable (N17_2Chart.aemeasurable_map hK hz (N3_2.ae_trace hk.1 hvo))))
  have h2 : ∀ᵐ Y ∂chordal k (oword k s v (-flk s.opp b T)), (Y.map (aff 1 (-flk s.opp b T))).trace ⊆
      closure half ∧ (Y.map (aff 1 (-flk s.opp b T))).start = realPt (-flk s.opp b T) := by
    filter_upwards [ae_start hk.1 (N5_2.word_ordered _ _ _ _ : (oword k s v (-flk s.opp b T)).ordered)]
      with Y ⟨h3, h4⟩
    obtain ⟨h5, -, h6⟩ := N7_3Fin.map_facts h3
      (N17_2Chart.continuous_aff one_pos (-flk s.opp b T)).continuousOn
    refine ⟨?_, ?_⟩
    · rw [h6]
      exact (image_mono h3).trans (N17_2Chart.mapsTo_aff one_pos _).image_subset
    · rw [h5, h4, ← realPt_zero, aff_real, zero_add]
  filter_upwards [ae_jw (P := fun _ => True) (Q := fun Y => Y.trace ⊆ closure half ∧
    Y.start = realPt (-flk s.opp b T)) hk.1 hvo _ (Eventually.of_forall fun _ => trivial) h2] with z hz'
  have h7 := (N7_3Fin.map_facts hz'.2.1 hz).1
  rw [hz'.2.2, Function.comp_apply, aff_real, neg_add_cancel, realPt_zero] at h7
  rw [cut_seg_join hR hb' h7]

end IGBlueprint.Lib.N7_4Fin
