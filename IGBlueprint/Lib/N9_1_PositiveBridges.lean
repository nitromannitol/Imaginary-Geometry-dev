import IGBlueprint.Lib.N6_3Field
import IGBlueprint.Lib.N6_3Init
import IGBlueprint.Lib.N6_3Match
import IGBlueprint.Lib.N7_1All
import IGBlueprint.Lib.N7_1
import IGBlueprint.Profiles
import IGBlueprint.Lib.N9_1_PositiveGerm
import IGBlueprint.Lib.N9_1_PositiveRun

/-!
# Node 9.1: end triviality from terminal identification
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_1

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N6_3 IGBlueprint.Lib.StageMarkov

/-- Exact `0 < k` version of `N6_3.chart_ident0`. -/
theorem chart_ident0_pos {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.legal) {w' : Word}
    (hw' : w'.legal) (hid : TermIdent k w') (hL : w'.total .left = w.total .left)
    (hR : w'.total .right = w.total .right) {f : SphereMap}
    (hf : KeepsTarget0 k (w.total .right) (w.total .left) f) (G : Set Curve)
    (hG : Germ stubSeq G) :
    chordal k w' ((fun x : Curve => x.rev.map f) ⁻¹' G) =
      termRef k (w.total .right) (w.total .left) G := by
  obtain ⟨hfc, hft⟩ := hf
  haveI := StageLaw.isProbabilityMeasure_chordal hk hw'.1
  haveI := isProbabilityMeasure_ref (a := w.total .right) (b := w.total .left) hk
  have h01 := zeroOne_exchange fun T hT =>
    adj_germ_zeroOne k _ _ hk (total_gt hw .right) (total_gt hw .left) T hT
  have hm : Measurable fun x : Curve => x.rev.map f :=
    (N61_1.measurable_cmap hfc).comp N17_2Rev.continuous_rev.measurable
  haveI : IsProbabilityMeasure ((chordal k w').map fun x : Curve => x.rev.map f) :=
    inferInstance
  have hval : ∀ G, Germ stubSeq G → ((chordal k w').map fun x : Curve => x.rev.map f) G =
      termRef k (w.total .right) (w.total .left) ((fun c : Curve => c.map f) ⁻¹' G) := by
    intro G hG
    have hGf := (hft G hG).1
    rw [Measure.map_apply hm (germ_measurable (measurable_stub _) hG)]
    have e1 : chordal k w' ((fun x : Curve => x.rev.map f) ⁻¹' G) =
        chordal k w' (Curve.rev ⁻¹' (S0 ∩ (fun c : Curve => c.map f) ⁻¹' G)) := by
      refine measure_congr (Filter.eventuallyEq_set.2 ?_)
      filter_upwards [ae_finish_legal hk hw'] with c hc
      simp only [mem_preimage, mem_inter_iff, S0, mem_setOf_eq, start_rev, hc, true_and]
    have e2 : termRef k (w.total .right) (w.total .left) (S0 ∩ (fun c : Curve => c.map f) ⁻¹' G) =
        termRef k (w.total .right) (w.total .left) ((fun c : Curve => c.map f) ⁻¹' G) := by
      refine measure_congr (Filter.eventuallyEq_set.2 ?_)
      filter_upwards [ae_start_termRef hk (w.total .right) (w.total .left)] with c hc
      simp only [mem_inter_iff, hc, true_and]
    rw [e1, hid _ hGf, hL, hR, e2]
  have h := eq_of_null h01 (fun G hG h0 => by rw [hval G hG]; exact (hft G hG).2 h0) G hG
  rw [← h, Measure.map_apply hm (germ_measurable (measurable_stub _) hG)]

/-- Exact `0 < k` version of `N6_3Field.n6_3_of_hid`. -/
theorem endTrivial_of_hid_pos {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.legal)
    (hid : ∀ w' : Word, w'.legal → TermIdent k w') :
    EndTrivial (chordal k w) ∧ CommonGerm (twoEnds (chordal k w)) (endReference k w) := by
  have hlife := ae_life_legal hk hw
  have hsemi := N6_3Arg.hsemi_of_rest hw (N6_3Field.hrest_of hk hw)
  have hnull : ∀ t : ℝ≥0, 0 < t → RunAe k w fun a => ∀ G, Germ stubSeq G →
      termRef k (w.total .right) (w.total .left) G = 0 →
        termRef k (w.total .right) (w.total .left)
          ((fun c : Curve => c.map (N6_3Inv.uzChart a.toDrive.realDriver t)) ⁻¹' G) = 0 :=
    fun t ht =>
      ((uzChart_cont_run hk hw ht).and
        ((hsemi t ht).mono fun _ h => openLaunch_of_seg (N6_3Nest.segLaunch_of_semi h))).mono
        fun _ h G hG h0 =>
          null_of_open hk (total_gt hw .right) (total_gt hw .left) h.1 h.2 G hG h0
  have hG1 : ∀ T, Germ stubSeq T →
      ZeroOne (adjLaw k (w.cum .left 0) (w.cum .right 0)) T ∧
      ZeroOne (adjLaw k (w.total .right) (w.total .left)) T := fun T hT =>
    ⟨adj_germ_zeroOne k _ _ hk (hw.2 .left 0 le_rfl) (hw.2 .right 0 le_rfl) T hT,
     adj_germ_zeroOne k _ _ hk (total_gt hw .right) (total_gt hw .left) T hT⟩
  refine n6_3_of_bridges k w hk hG1 (fun T hT => init_germ_pos hk hw T hT) fun N E hE hs => ?_
  let t : ℝ≥0 := (rad N ^ 2).toNNReal
  have ht : 0 < t := Real.toNNReal_pos.2 (pow_pos (rad_pos N) 2)
  have hchart : RunAe k w fun a => ∃ f : SphereMap,
      KeepsTarget0 k (w.total .right) (w.total .left) f ∧ ∀ x, regRead t a x = x.rev.map f :=
    ((((uzChart_cont_run hk hw ht).and (germ_run hk hw ht)).and
      (hnull t ht)).and (regRead_run hk hw ht)).mono fun _ h =>
        ⟨_, ⟨h.1.1.1, fun G hG => ⟨h.1.1.2 G hG, h.1.2 G hG⟩⟩, fun x => by rw [h.2]; rfl⟩
  have hker : RunAe k w fun a => ∀ G, Germ stubSeq G →
      rker hk w t a (regRead t a ⁻¹' G) = termRef k (w.total .right) (w.total .left) G := by
    refine ((((RunAe.of_ae hlife).and (RunAe.of_ae (ae_legal_reword hk hw t hlife))).and hchart).and
      (RunAe.of_ae (ae_rker hk hw.1 ht))).mono ?_
    rintro a ⟨⟨⟨hl, hleg⟩, hch⟩, hr⟩ G hG
    have htl : (t : ℝ≥0∞) < a.life := by rw [hl]; exact ENNReal.coe_lt_top
    obtain ⟨f, hf, hΘ⟩ := hch
    have e : regRead t a = fun x : Curve => x.rev.map f := funext hΘ
    rw [← hr htl, e]
    exact chart_ident0_pos hk hw (hleg htl) (hid _ (hleg htl)) (total_reword a w t .left)
      (total_reword a w t .right) hf G hG
  have hpath : RunAe k w fun a => ∀ G, Germ stubSeq G →
      (a.path.rev ∈ G ↔ regRead t a (rpath w t a) ∈ G) :=
    ((hpath_run hk hw ht).and (regRead_run hk hw ht)).mono fun _ h G hG => by
      rw [h.2]; exact h.1 G hG
  exact hterm_run_pos hk hw N ht le_rfl hlife (regRead t) (measurable_regRead w ht)
    hpath hker E hE hs

end IGBlueprint.Lib.N9_1
