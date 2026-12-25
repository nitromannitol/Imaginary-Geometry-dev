import IGBlueprint.Lib.N56_3FinStrand
import IGBlueprint.Lib.N69_3FinJhl
import IGBlueprint.Lib.N77_3FinSecond
import IGBlueprint.Lib.N79_1FstGen
import IGBlueprint.Lib.N80_4FinChn

/-! # 13-F, sixth part: the piece of a curve in a chosen component, read in its chart, is measurable in all data -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S13F

open IGBlueprint.Lib

section
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
local instance : CompactSpace N42_1ChartRead.K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact

theorem branch_reader {Y : Type} [MeasurableSpace Y] {q : Y → Pocket} (hq : Measurable q) {c : Y → Curve}
    (hc : Measurable c) : ∃ Φ : Y × Curve → Curve, Measurable Φ ∧ ∀ z u, (q z).ofChord (c z) → (q z).follows u →
      Φ (z, u) = (q z).branch u := by
  set M := {z | (q z).ofChord (c z)} with hM
  have hMm : MeasurableSet M := IGBlueprint.Lib.N34_4.OfChordMeas.measurableSet_ofChord hq hc
  have hchart : ∀ x, Measurable fun z => (q z).chart x := fun x => by
    have htup : Measurable fun y => ((q y).side, (q y).first, (q y).last, (q y).dom, (q y).chart, (q y).arg,
        decide (ContinuousOn (q y).chart (closure half) ∧ ContinuousOn (q y).arg H)) :=
      (comap_measurable (fun p : Pocket => (p.side, p.first, p.last, p.dom, p.chart, p.arg,
        decide (ContinuousOn p.chart (closure half) ∧ ContinuousOn p.arg H)))).comp hq
    exact (measurable_pi_apply x).comp htup.snd.snd.snd.snd.fst
  have hcont : ∀ z ∈ M, ContinuousOn (q z).chart (closure half) := fun z hz => N5_3Fin.chart_cont hz
  let C : Y → C(N42_1ChartRead.K, Sph) := fun z =>
    if h : z ∈ M then ⟨fun x => (q z).chart x, (hcont z h).domRestrict⟩ else ContinuousMap.const _ pole
  have hCe : ∀ z ∈ M, ∀ x : N42_1ChartRead.K, C z x = (q z).chart x := fun z hz x => by
    show (if h : z ∈ M then (⟨fun x => (q z).chart x, (hcont z h).domRestrict⟩ : C(N42_1ChartRead.K, Sph))
      else ContinuousMap.const _ pole) x = _
    rw [dite_eq_left hz]; rfl
  have hC : Measurable C := ContinuousMap.measurable_iff_eval.2 fun x => by
    have e : (fun z => C z x) = fun z => if z ∈ M then (q z).chart x else pole := funext fun z => by
      by_cases hz : z ∈ M
      · rw [hCe z hz, ite_eq_left hz]
      · rw [ite_eq_right hz]
        show (if h : z ∈ M then (⟨fun x => (q z).chart x, (hcont z h).domRestrict⟩ : C(N42_1ChartRead.K, Sph))
          else ContinuousMap.const _ pole) x = _
        rw [dite_eq_right hz]; rfl
    rw [e]
    exact Measurable.ite hMm (hchart x) measurable_const
  obtain ⟨U, hU, hUe⟩ := N34_4.exists_measurable_unmap
  have h0 : (pt 0 : Sph) ∈ closure half := N34_3.zero_mem_closure_half
  have h1 : (pole : Sph) ∈ closure half := N1_1.pole_mem_closure_half
  refine ⟨fun w => U (C w.1, w.2.between (C w.1 ⟨pt 0, h0⟩) (C w.1 ⟨pole, h1⟩)),
    N34_4.measurable_chartPiece (B := Curve.between) (C := fun w : Y × Curve => C w.1) (Q := fun w : Y × Curve => w.2) hU
      N14_1.measurable_between_points (hC.comp measurable_fst) measurable_snd _ _, fun z u hz hf => ?_⟩
  show U (C z, u.between (C z ⟨pt 0, h0⟩) (C z ⟨pole, h1⟩)) = _
  rw [hCe z hz, hCe z hz]
  refine N34_4.unmap_chart hUe (C z) (q z).chart (hCe z hz) (hcont z hz) hz.2.2.2.2.1.2 _ ?_
  rw [N6_6Branch.closed_image hz]
  exact hf.2

end

end MoT.S13F
