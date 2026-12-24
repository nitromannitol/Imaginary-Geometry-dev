import IGBlueprint.Lib.N79_1DmgFld
import IGBlueprint.Lib.N79_1DmgWrd
import IGBlueprint.Lib.N79_1DltMap
import IGBlueprint.Lib.N5_3GraphDilation

/-!
# `ChordStep` of node 79.1

`chordStep`: the chord of the field in the image disk is the image of the chord in the disk of `J`. The two readings differ by a scaling and a constant (`read_rel`), the
constant is 0 and the words have the same graph (`same_word`), and the graph is equivariant under scaling (`graphPath_dilation`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Dmg

open IGBlueprint IGBlueprint.Lib N79_1Rul N79_1Dlv
open InteractingSLE.Sec7.Lemma725RefFull (dilField measurable_dilField)

/-- A word of the rule for line 2 has at 0 the weights of `p.word`. -/
theorem start_cum {p : PairParameters} {I : AnnularCut} {A : Curve} {D : Chamber} {w : Word} (hD : D ∈ complete I A true ∨ IsLast I A true D)
    (hw : rightWord p I A true D w) (he : D.enter ∉ I.oneEdge) (s : Side) : w.cum s 0 = p.word.cum s 0 := by
  rcases hD with h | h
  · rw [hw.2.1 h]; rfl
  · refine (hw.2.2 h).2.1 s 0 le_rfl ?_
    have e : realPt (s.sign * 0) = pt 0 := by unfold realPt; simp
    rw [e, chart_zero h.1.2.1]; exact he

theorem ae_trace_graph {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.ordered) : ∀ᵐ h ∂w.field q, (graphPath q w h).trace ⊆ closure half := by
  have h := N3_2.ae_trace hq hw
  rw [← law_graph hq hw] at h
  exact ae_of_ae_map (N15_6.fieldGraph_graphPath hq hw).1.aemeasurable h

/-- **`ChordStep`.** -/
theorem chordStep : ChordStep := by
  intro p hp I J A B C T Φ Φc _ R _ _ D hD hpole hent hD' hst κ hκ a a' w w' ha ha' hw hw' hl hl'
  have hq : 0 < p.q := hp.1.1
  have mJ : 0 < J.modulus := R.grown.markJ.2.2.2.1
  have dJ : D ∈ J.disks C true := hD.elim (fun h => h.1) fun h => h.1
  have dI : image Φc D ∈ I.disks B true := hD'.elim (fun h => h.1) fun h => h.1
  have hlid := disk_lid mJ dJ hpole
  have hent' : (image Φc D).enter ∉ I.oneEdge := fun h =>
    hent ((edge_iff R.closes mJ (hlid (N79_1Rul.Nea.ends_closure dJ.2.1).1)).2 h)
  obtain ⟨c, hc, he⟩ := chart_rel dI hst
  have hci : 0 < c⁻¹ := inv_pos.2 hc
  obtain ⟨K, hK⟩ := read_rel (p := p) R dJ dI hc hci he ha ha'
  set X : Fld I.window → HField := fun h => readDisk p J true D a (restrictField J.window h) with hX
  have l1 : HasLawOn κ (fun h => dilField hci (X h)) ((N61_1.wdil c⁻¹ w).field p.q) := by
    refine ⟨(measurable_dilField hci).comp_aemeasurable hl.1, ?_⟩
    rw [← N5_3.word_field_dilation hq hci hw.1.1, ← hl.2, AEMeasurable.map_map_of_aemeasurable (measurable_dilField hci).aemeasurable hl.1]
    rfl
  have l2 : HasLawOn κ (fun h => shift (dilField hci (X h)) K) (w'.field p.q) := by
    rw [← funext hK]; exact hl'
  obtain ⟨hK0, hgr⟩ := same_word hq (N61_1.ordered_wdil hci hw.1.1) hw'.1.1 (fun s => by
    rw [N61_1.cum_wdil_zero hci, start_cum hD hw hent, start_cum hD' hw' hent']) l1 l2
  have t1 := (N5_3.graphPath_dilation hq hw.1.1 hci).and (ae_trace_graph hq hw.1.1)
  rw [← hl.2] at t1
  filter_upwards [ae_of_ae_map hl.1 t1] with h ⟨e1, e2⟩
  show (graphPath p.q w' (readDisk p I true (image Φc D) a' h)).map (image Φc D).chart = ((graphPath p.q w (X h)).map D.chart).map (read Φc)
  rw [hK h, hK0, N25_2Pin.shift_zero, hgr, e1,
    N17_2Chart.map_map isCompact_half isCompact_half e2 (N17_2Rev.continuous_dilation hci).continuousOn (fun x hx => N15_6P.dil_closure hci hx) (chart_cont dI.2.1),
    N17_2Chart.map_map isCompact_half isClosed_closure.isCompact e2 (chart_cont dJ.2.1) (fun x hx => chart_image dJ.2.1 ⟨x, hx, rfl⟩)
      ((cont_lid R.closes mJ).mono hlid)]
  refine N79_1Dlt.map_congr' fun x hx => ?_
  show (image Φc D).chart (dilation c⁻¹ x) = _
  rw [he (N15_6P.dil_closure hci (e2 hx))]
  show (read Φc ∘ D.chart) (dilation c (dilation c⁻¹ x)) = _
  rw [PocketExist.dilation_inv hc]

end IGBlueprint.Lib.N79_1Dmg
