import IGBlueprint.Lib.N78_MctPts
import IGBlueprint.Lib.N78_MspStp
import IGBlueprint.Lib.N78_KmeEnd
import IGBlueprint.Lib.N78_XoneCut
import IGBlueprint.Lib.N30_4FinMix
import IGBlueprint.Lib.N26_1Capacity

/-!
# Node 78.1, the Markov step: `StopStep`

The boundary line, stopped at its first hit of a fixed closed set, is a local record of the field. The harmonic part is `E3.flowMean`
of the stopped line (`N78_Kme.flowMean_stopped`); here this statement about the pair of the line and the field is read on the space of the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N78_Mst

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N78_Mct

theorem moving_ready (p : PairParameters) (hp : p.good) (j : Bool) : (movingWord p j).ready := by
  cases j
  · exact N5_2.ready_of_legal (N78_XoneCut.word_legal p hp)
  · exact N5_2.ready_of_legal (N78_XoneCut.word_legal p.swap ⟨hp.1, by
      have h1 := hp.2.1
      have h2 := hp.2.2
      constructor <;> show _ < _ <;> simp only [PairParameters.swap] <;> linarith⟩)

/-- The law of the pair, read on the space of the field. -/
theorem paired_eq {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.ordered) (hG : FieldGraph q w (graphPath q w)) :
    paired q w = (w.field q).map fun h => (graphPath q w h, h) := by
  have hm : Measurable fun h : HField => (graphPath q w h, h) := hG.1.prodMk measurable_id
  rw [← N37_3.paired_snd hq hw, Measure.map_map hm measurable_snd]
  refine Eq.trans Measure.map_id.symm (Measure.map_congr ?_)
  filter_upwards [hG.2] with x hx
  exact Prod.ext hx.symm rfl

theorem green_nonneg (φ : HTest) (c : Curve) : 0 ≤ greenCov (points hWin \ pt ⁻¹' c.trace) φ φ := by
  have hc : IsClosed (pt ⁻¹' c.trace : Set ℂ) := (N37_3.isCompact_trace c).isClosed.preimage OnePoint.continuous_coe
  exact N26_1Fin.greenCov_nonneg (U := hWin) (A := N26_1Fin.sv hWin _ hc) N37_3.hWin_adm (N26_1Fin.sv_le hc) φ

/-- **A graph path stopped at a closed set is a local record**, for every ready word. -/
theorem stop_loc {q : ℝ} (hq : 0 < q) (hq4 : q < 4) {w : Word} (hw : w.ready) (hG : FieldGraph q w (graphPath q w)) {F : Set Sph}
    (hF : IsClosed F) :
    LocalLines (w.field q) id (fun h => (graphPath q w h).through F) (fun c : Curve => pt ⁻¹' c.trace) (flowMean q w) := by
  obtain ⟨hM, hreg, hchar⟩ := N78_Kme.flowMean_stopped q hq hq4 w hw F hF
  have hP : IsProbabilityMeasure (w.field q) := N15_8Fin.isProb_field q w
  have hm : Measurable fun h : HField => (graphPath q w h, h) := hG.1.prodMk measurable_id
  have hT : Measurable fun c : Curve => c.through F := CurveMeas.measurable_part.comp
    (measurable_id.prodMk (measurable_const.prodMk (N37_3.measurable_firstTime hF)))
  have hL : Measurable fun h : HField => (graphPath q w h).through F := hT.comp hG.1
  have hpq := paired_eq hq hw.1 hG
  have hc : ∀ φ : HTest, Measurable fun c : Curve =>
      charGaussian (regular hWin (flowMean q w c) φ) (greenCov (points hWin \ pt ⁻¹' c.trace) φ φ) := fun φ =>
    N30_4Fin.measurable_charGaussian ((LQGMetric.measurable_distOn_apply φ).comp hM)
      (N26_1.measurable_greenCov_self_curve N6_4Fin.greenian_hWin φ)
  refine ⟨?_, _, hL, .rfl, (hM.comp hL).aemeasurable, fun B hB => ⟨_, ⟨_, hM hB, rfl⟩, .of_forall fun _ => Iff.rfl⟩, fun φ => ?_⟩
  · rw [hpq] at hreg
    exact (ae_of_ae_map hm.aemeasurable hreg).mono fun _ h => h.2
  · have hcL := (hc φ).comp hL
    have hci : Integrable (fun h : HField => cis (h φ)) (w.field q) :=
      N42_1Fin.integrable_cis (LQGMetric.measurable_distOn_apply φ).aestronglyMeasurable
    have hgi : Integrable (fun h : HField => charGaussian (regular hWin (flowMean q w ((graphPath q w h).through F)) φ)
        (greenCov (points hWin \ pt ⁻¹' ((graphPath q w h).through F).trace) φ φ)) (w.field q) :=
      Integrable.of_bound hcL.aestronglyMeasurable 1 (.of_forall fun h => N4_1Kernel.norm_charGaussian_le (green_nonneg φ _))
    refine (ae_eq_condExp_of_forall_setIntegral_eq hL.comap_le hci (fun _ _ _ => hgi.integrableOn) ?_ ?_).symm
    · rintro _ ⟨E, hE, rfl⟩ -
      have h1 := hchar φ E hE
      have hEm : MeasurableSet ((fun x : Curve × HField => x.1.through F) ⁻¹' E) := (hT.comp measurable_fst) hE
      rw [hpq, setIntegral_map hEm ?_ hm.aemeasurable, setIntegral_map hEm ?_ hm.aemeasurable] at h1
      · exact h1.symm
      · exact ((hc φ).comp (hT.comp measurable_fst)).aestronglyMeasurable
      · exact (N42_1Fin.integrable_cis (P := (w.field q).map _)
          ((LQGMetric.measurable_distOn_apply φ).comp measurable_snd).aestronglyMeasurable).aestronglyMeasurable
    · exact ((hc φ).comp (comap_measurable _)).stronglyMeasurable.aestronglyMeasurable

/-- **`StopStep`.** -/
theorem stopStep : StopStep := fun p hp j _ hF =>
  ⟨_, stop_loc hp.1.1 hp.1.2 (moving_ready p hp j) (N78_Msp.graphStep p hp j) hF⟩

end IGBlueprint.Lib.N78_Mst
