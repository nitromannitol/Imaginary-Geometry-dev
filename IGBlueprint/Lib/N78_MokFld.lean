import IGBlueprint.Lib.N78_MokTxt
import IGBlueprint.Lib.N79_1RulFre
import IGBlueprint.Lib.N79_1RulAtm
import IGBlueprint.Lib.N78_MokCnt
import IGBlueprint.Lib.N56_3FinStrand

/-!
# Node 78.1, one cut: the fields of the pieces

`fieldStep`: a line with the law `Joined` has fields in the complete chambers, with independent pairs (piece, field), such that each piece is the flow
line of its field. The law is a law on curves only, so the fields have to be functions of the line: they are made from the last piece, which has no
atoms and is independent of the other pieces (`N79_1Rul.exists_partners`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mok
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib
open IGBlueprint.Lib.N79_1Rul
open IGBlueprint.Lib.N17_2Layout (mapK mapK_of measurable_mapK)

attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] N22_1Fin.fldStd

/-- The law of (piece in the chamber, field in the half-plane). -/
def raw (q : ℝ) (D : Chamber) (w : Word) : Measure (Curve × HField) := (paired q w).map (Prod.map (mapK D.chart) id)

variable {q : ℝ} {D : Chamber} {w : Word}

theorem raw_meas (hD : D.marked) : Measurable (Prod.map (mapK D.chart) (id : HField → HField)) :=
  (measurable_mapK (chart_cont hD)).prodMap measurable_id

theorem raw_prob (hq : 0 < q) (hw : w.ordered) (hD : D.marked) : IsProbabilityMeasure (raw q D w) := by
  have := N4_1.isProbabilityMeasure_paired hq hw
  exact (Measure.isProbabilityMeasure_map_iff (raw_meas hD).aemeasurable).2 inferInstance

theorem raw_fst (hq : 0 < q) (hw : w.ordered) (hD : D.marked) : (raw q D w).map Prod.fst = inChart D.chart (chordal q w) := by
  have hm := measurable_mapK (chart_cont hD)
  rw [raw, Measure.map_map measurable_fst (raw_meas hD),
    show Prod.fst ∘ Prod.map (mapK D.chart) (id : HField → HField) = mapK D.chart ∘ Prod.fst from rfl,
    ← Measure.map_map hm measurable_fst, N15_6.paired_fst hq hw]
  exact Measure.map_congr ((N3_2.ae_trace hq hw).mono fun c hc => mapK_of hc)

theorem raw_snd (hq : 0 < q) (hw : w.ordered) (hD : D.marked) : (raw q D w).map Prod.snd = w.field q := by
  rw [raw, Measure.map_map measurable_snd (raw_meas hD),
    show Prod.snd ∘ Prod.map (mapK D.chart) (id : HField → HField) = Prod.snd from rfl, N4_1.paired_snd' hq hw]

/-- Read back in the chart, the piece is the flow line of the field. -/
theorem raw_graph (hq : 0 < q) (hw : w.ordered) (hD : D.marked) :
    ∀ᵐ x ∂raw q D w, x.1.map (InverseOn D.chart (closure half)) = graphPath q w x.2 := by
  have hG := N15_6.fieldGraph_graphPath hq hw
  have ht : ∀ᵐ x ∂paired q w, x.1.trace ⊆ closure half := by
    have := N3_2.ae_trace hq hw
    rw [← N15_6.paired_fst hq hw] at this
    exact ae_of_ae_map measurable_fst.aemeasurable this
  have hK : IsCompact (D.chart '' closure half) := isCompact_half.image_of_continuousOn (chart_cont hD)
  -- a measurable form of the statement
  have hS : MeasurableSet {x : Curve × HField | mapK D.chart (graphPath q w x.2) = x.1 ∧ (graphPath q w x.2).trace ⊆ closure half} := by
    have hB : StandardBorelSpace Curve := N56_3Fin.borel_curve
    let _ := upgradeStandardBorel Curve
    have h1 : Measurable fun x : Curve × HField => graphPath q w x.2 := hG.1.comp measurable_snd
    exact (measurableSet_eq_fun ((measurable_mapK (chart_cont hD)).comp h1) measurable_fst).inter
      (h1 (measurable_trace isClosed_closure))
  have h2 : ∀ᵐ x ∂raw q D w, mapK D.chart (graphPath q w x.2) = x.1 ∧ (graphPath q w x.2).trace ⊆ closure half := by
    refine (ae_map_iff (raw_meas hD).aemeasurable hS).2 ?_
    filter_upwards [hG.2, ht] with x h3 h4
    show mapK D.chart (graphPath q w x.2) = mapK D.chart x.1 ∧ _
    have h5 : graphPath q w (Prod.map (mapK D.chart) (id : HField → HField) x).2 = x.1 := h3
    show _ ∧ (graphPath q w (Prod.map (mapK D.chart) (id : HField → HField) x).2).trace ⊆ _
    rw [h5, h3]; exact ⟨rfl, h4⟩
  filter_upwards [h2] with x hx
  rw [← hx.1, mapK_of hx.2, map_back hD hx.2]

theorem fieldStep : FieldStep := by
  intro p hp j w hw ν hν ⟨h1, h2, ⟨D₀, hD₀, he, w₀, hw₀, h3, h4⟩, h5, h6⟩
  obtain ⟨hI, hs, -, ⟨B, hB, hBj⟩, -⟩ := hw
  have hq : p.q ∈ Ioo 0 4 := hp.1
  -- the partner of the held line
  obtain ⟨X, hX⟩ : ∃ X : Curve, w.1.crossing (if (!j) then (w.2, X) else (X, w.2)) := by
    cases j
    · exact ⟨B.2, by rw [← hBj]; exact hB⟩
    · exact ⟨B.1, by rw [← hBj]; exact hB⟩
  have hpole : pole ∉ closure D₀.U := (Piece.chamberPart w.1 hI hs w.2 X (!j) hX D₀ hD₀ he).2.2.2
  have hoff : D₀.enter ∉ w.1.oneEdge := (Piece.passesPart w.1 hI hs w.2 X (!j) hX.1 D₀ hD₀ he).2
  have hm₀ : D₀.marked := hD₀.2.1
  have h00 : pt 0 ∈ closure half := (congrArg pt Complex.ofReal_zero : realPt 0 = pt 0) ▸ N9_8.realPt_mem_closure_half 0
  have hent : D₀.enter ∉ edge' w.1 := fun h => h.elim
    (fun h' => hpole (h' ▸ chart_image hm₀ ⟨pt 0, h00, chart_zero hm₀⟩)) hoff
  -- the law of the rest and its atoms
  have hrest : ν.map (fun B => B.after (B.through {D₀.enter})) = (inChart D₀.chart (chordal p.q w₀)).map (fun B => B.through w.1.oneEdge) := by
    ext E hE
    rw [Measure.map_apply_of_aemeasurable h4.2.1 hE]
    have := h4.2.2.2.2 univ E MeasurableSet.univ hE
    simp only [mem_univ, true_and, preimage_univ, Measure.restrict_univ, lintegral_const, measure_univ, mul_one] at this
    exact this
  have hatom : ∀ c, ν.map (fun B => B.after (B.through {D₀.enter})) {c} = 0 := fun c => by
    have hf : Measurable fun c : Curve => (mapK D₀.chart c).through (edge' w.1) :=
      (measurable_edge w.1).comp (measurable_mapK (chart_cont hm₀))
    rw [hrest, last_law hm₀ hpole hq.1 hw₀.1.1, Measure.map_apply hf (N1_2.measurableSet_singleton_curve c)]
    refine measure_mono_null ?_ (ae_iff.1 ((atomStep p.q w₀ D₀.chart D₀.U (edge' w.1) D₀.enter D₀.leave hq hw₀.1 (chart_strip hm₀)
      (isClosed_edge' w.1) hent c).and (N3_2.ae_trace hq.1 hw₀.1.1)))
    intro a ha h7
    refine h7.1 ?_
    rw [← mapK_of h7.2]; exact ha
  have hc : Countable (full w.1 w.2 (!j)) := (full_countable hI hs hX.1).to_subtype
  have hJ : ∀ D : full w.1 w.2 (!j), IsProbabilityMeasure (raw p.q D.1 (w.1.word p (!j) w.2 D.1)) := fun D =>
    raw_prob hq.1 (h1 D.1 D.2).1 D.2.1.2.1
  have hBo : StandardBorelSpace Curve := N56_3Fin.borel_curve
  obtain ⟨G, hG, hG'⟩ := exists_partners (ν := ν) (X := fun (D : full w.1 w.2 (!j)) (B : Curve) => D.1.piece B)
    (fun D => (measurable_piece D.1).aemeasurable) (measurable_rest D₀.enter).aemeasurable h2 hatom h3
    (fun D => raw p.q D.1 (w.1.word p (!j) w.2 D.1)) (fun D => by rw [raw_fst hq.1 (h1 D.1 D.2).1 D.2.1.2.1, (h1 D.1 D.2).2.2])
  refine ⟨⟨fun D b => if hD : D ∈ full w.1 w.2 (!j) then G ⟨D, hD⟩ b else 0, fun D hD => ?_, ?_⟩, ⟨D₀, hD₀, he, w₀, hw₀, h4⟩, h5, h6⟩
  · obtain ⟨a1, a2⟩ := hG ⟨D, hD⟩
    have a3 := raw_graph hq.1 (h1 D hD).1 hD.1.2.1
    have e : (fun b => if hD : D ∈ full w.1 w.2 (!j) then G ⟨D, hD⟩ b else 0) = G ⟨D, hD⟩ := funext fun b => dite_eq_left (show D ∈ full w.1 w.2 (!j) from hD)
    show _ ∧ HasLawOn ν (fun b => if hD : D ∈ full w.1 w.2 (!j) then G ⟨D, hD⟩ b else 0) _ ∧ ∀ᵐ B ∂ν, _ = graphPath _ _
      ((fun b => if hD : D ∈ full w.1 w.2 (!j) then G ⟨D, hD⟩ b else 0) B)
    rw [e]
    refine ⟨(h1 D hD).1, ⟨measurable_snd.comp_aemeasurable a1, ?_⟩, ?_⟩
    · rw [← raw_snd hq.1 (h1 D hD).1 hD.1.2.1, ← a2, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable a1]; rfl
    · rw [← a2] at a3
      exact ae_of_ae_map a1 a3
  · have e : (fun (D : full w.1 w.2 (!j)) (b : Curve) => (D.1.piece b, if hD : D.1 ∈ full w.1 w.2 (!j) then G ⟨D.1, hD⟩ b else 0)) =
        fun (D : full w.1 w.2 (!j)) (b : Curve) => (D.1.piece b, G D b) :=
      funext fun D => funext fun b => congrArg (Prod.mk (D.1.piece b)) (dite_eq_left D.2)
    exact e ▸ hG'

end IGBlueprint.Lib.N78_Mok
