import IGBlueprint.Lib.N61_1RestartCover
import IGBlueprint.Lib.N61_1PastBoxes
import IGBlueprint.Lib.N61_1L
import IGBlueprint.Lib.N6_3Init
import IGBlueprint.Lib.N2_1

/-! A strict record away from the original marks admits a late rational restart
even if the path has already entered some original force neighbourhood. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace IGBlueprint.Lib.N61_1
open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N2_9
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

open IGBlueprint.Lib.StageMarkov

theorem ae_no_record {q : ℝ} {w : Word} (hq : 0 < q) (hw : w.legal)
    {N : Set ℝ} (hn : volume N = 0) :
    ∀ᵐ a ∂stageLaw q w, Continuous a.W → (∀ s i, Continuous (a.V s i)) →
      a.W 0 = 0 → a.generated → a.toDrive.transports w →
      ∀ s r x, skips (Curve.ofRaw (PathMeasurable.raw a)) s r x →
        x ∉ w.marks → x ∉ N := by
  have hall : ∀ᵐ a ∂stageLaw q w, ∀ p : ℚ, let t := (p : ℝ).toNNReal
      0 < t → (t : ℝ≥0∞) < a.life → Continuous a.W →
      ∀ x ∈ N, x ∈ alive a.toDrive.realDriver t → ∀ s r,
      skips (rpath w t a) s r (bmap a.toDrive.realDriver t x) →
      ¬ (∀ m ∈ (a.reword w t).marks, m ≠ 0 →
          realPt m ∉ (rpath w t a).run '' Icc (0 : ℝ) r) := by
    refine ae_all_iff.mpr fun p => ?_
    let t := (p : ℝ).toNNReal
    by_cases ht : 0 < t
    · filter_upwards [ae_legal_reword' hq hw t, ae_avoid_separated q hq hw.1 ht hn]
        with a hleg havo
      exact fun _ hl hW => havo hl hW (hleg hl)
    · exact Eventually.of_forall fun _ hp => (ht hp).elim
  filter_upwards [ae_life_top hq hw,hall] with a hl ha hW hV hw0 hg htr s r x hs hm hx
  have hskip := skipT_of_skips (PathMeasurable.good_of_generated hg) hl hs
  obtain ⟨p,hp,hx',u,hu,hmiss⟩ := restart_skip_cover hW hV hw0 hg hl htr hskip hm
  exact ha p hp (by rw [hl]; exact ENNReal.coe_lt_top) hW x hx hx' s u hu hmiss

theorem ae_jump_null {q : ℝ} {w : Word} (hq : 0 < q) (hw : w.legal)
    (N : Set ℝ) (hN : volume N = 0) :
    ∀ᵐ A ∂chordal q w, ∀ s t x, skips A s t x → x ∉ w.marks → x ∉ N := by
  let M := toMeasurable volume N \ w.marks
  have hm : MeasurableSet w.marks := by
    have h : w.marks = (markSet w : Set ℝ) := Set.ext fun _ => mem_markSet.symm
    rw [h]
    exact (markSet w).finite_toSet.measurableSet
  have hM : MeasurableSet M := (measurableSet_toMeasurable volume N).diff hm
  have h0 : volume M = 0 :=
    measure_mono_null diff_subset (by rw [measure_toMeasurable,hN])
  suffices h : ∀ᵐ A ∂chordal q w, A ∉ Bad M by
    filter_upwards [h] with A hA s t x hs hx hxN
    exact hA (mem_Bad hs ⟨subset_toMeasurable volume N hxN, hx⟩)
  obtain ⟨e,X,hR,hXa,hμ⟩ := Classical.epsilon_spec (StageLaw.exists_isStageLaw hq hw.1)
  have he : e.law.map X = stageLaw q w := hμ
  have hgood := ae_no_record hq hw h0
  rw [← he] at hgood
  rw [N6_3.chordal_eq_raw hq hw.1 (e := e) hR]
  refine (ae_map_iff (PathMeasurable.measurable_path'.comp hR.1).aemeasurable
    (measurableSet_Bad hM).compl).mpr ?_
  obtain ⟨F,B,hE⟩ := hR.2.1
  filter_upwards [ae_of_ae_map hXa hgood, hR.2.2, N2_1.ae_reciprocal_transports hE,
    hE.2.2.2.2.2] with ω ha hfg htr hi
  intro hb
  obtain ⟨s,t,x,hs,hx⟩ := exists_of_mem_Bad hb
  exact ha hfg.1.1 hfg.1.2.1 hi.1 hfg.2 htr.2 s t x hs hx.2 hx

end IGBlueprint.Lib.N61_1
