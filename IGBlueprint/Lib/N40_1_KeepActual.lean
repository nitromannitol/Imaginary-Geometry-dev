import IGBlueprint.Lib.N40_1_GoodTurn

/-! The Borel reading agrees with the actual switch on a regular sample. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N40_1

theorem KeepActual {k : ℝ} (i : Switch) (d : SwitchState) (hl : d.done = false)
    (hg : Good40 k i.1 (input40 k d)) :
    (d.available k i ↔ input40 k d ∈ keep40 k i) ∧
    (d.available k i → input40 k (SwitchState.step k d i) =
      (next40 k i (input40 k d),active40 k i (input40 k d))) := by
  have hturn : turn40 k i.1 (input40 k d).1 = d.turn k i.1 := rfl
  have hfield : field40 k i.1 (input40 k d) = shift d.h (i.1*chi k) := by
    change shift (shift d.h (d.last*chi k)) ((i.1-d.last)*chi k) = _
    rw [N21_2.shift_shift_window]
    congr 1
    ring
  by_cases hr : (d.turn k i.1).ready
  swap
  · have h1 : ¬ d.available k i := fun h => hr h.1.2
    have h2 : input40 k d ∉ keep40 k i := fun h => hr h.1
    exact ⟨iff_of_false h1 h2,fun h => absurd h h1⟩
  have hgood : N42_1GeomCarrier.Good k (d.turn k i.1,d.strand k i.1) := by
    have h := hg hr
    rw [hfield,hturn] at h
    exact h
  obtain ⟨hreg,-,-,-⟩ := N42_1GeomCarrier.good_spec hgood
  have hW : Continuous (d.strand k i.1).W := hreg.1.1
  have hV : ∀ s j, Continuous ((d.strand k i.1).V s j) := hreg.1.2.1
  have hη : Continuous (d.strand k i.1).η := N4_3Start.eta_continuous hreg.2.1
  have h0 : (d.strand k i.1).W 0 = 0 := hreg.2.2.1
  have hstage : stage40 k i.1 (input40 k d) = d.strand k i.1 := by
    unfold stage40 N42_1SampleClosed.sample
    rw [hfield,hturn]
    exact N42_1StageCode.decode_encode hW hV hη
  have htest : test40 k i (input40 k d) = i.2 d.record (d.strand k i.1) := by
    unfold test40
    rw [hstage]
    rfl
  have hav : d.available k i ↔ input40 k d ∈ keep40 k i := by
    change (((d.done = false) ∧ (d.turn k i.1).ready) ∧ _ ∧ _ ∧ _) ↔
      ((d.turn k i.1).ready ∧ 0 < test40 k i (input40 k d) ∧
        test40 k i (input40 k d) < (stage40 k i.1 (input40 k d)).life ∧
        (stage40 k i.1 (input40 k d)).η (test40 k i (input40 k d)).toNNReal ∈ H)
    rw [htest,hstage]
    exact ⟨fun h => ⟨hr,h.2⟩,fun h => ⟨⟨hl,hr⟩,h.2⟩⟩
  refine ⟨hav,fun h => ?_⟩
  rw [step_of_available k d i h]
  set a := d.strand k i.1 with ha
  set t := (i.2 d.record a).toNNReal with ht
  have hnext : next40 k i (input40 k d) =
      (d.record ++ [(i.1,RootData.stopped a t)],a.reword (d.turn k i.1) t,i.1) := by
    unfold next40
    rw [htest,hstage,hturn,← ht]
    dsimp only
    rw [N42_1WordReads.rewordC_eq hreg.1 t]
    rfl
  have hact : active40 k i (input40 k d) = a.active k (shift d.h (i.1*chi k)) t := by
    unfold active40
    rw [htest,hstage,hfield,← ht]
    exact N62_4.activeCode_eq hW h0
  rw [hnext,hact]
  refine Prod.ext rfl ?_
  change shift (a.active k d.h t) (i.1*chi k) = a.active k (shift d.h (i.1*chi k)) t
  rw [← N42_1FieldUpdate.field_of_stopped hW h0 t k d.h,
    ← N42_1FieldUpdate.field_of_stopped hW h0 t k (shift d.h (i.1*chi k)),
    N42_1AdvanceField.recField_shift]

end IGBlueprint.Lib.N40_1
