import IGBlueprint.Lib.N28_2LocalBankGraph
import IGBlueprint.Lib.N28_2UniformBankContinuation

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- A single conull carrier for two dominated localReference observations
supports every common receiving bank chart, including charts chosen
using those very observations. Only the original full reference
marginals are completed. -/
theorem ae_uniform_local_bank_continuation {k v : ℝ} (hk : flowing k)
    {s : Side} {w w' : Word} (hw : w.ready) (hw' : w'.ready) (hO : hCap 2≤hWin)
    {J : Measure ((Curve×Fld (hCap 2))×(Curve×Fld (hCap 2)))} [IsProbabilityMeasure J]
    (hJA : J.map Prod.fst≪localReference k w)
    (hJB : J.map Prod.snd≪localReference k w') :
    ∀ᵐ p∂J,∀ C : Cap,∀ A B : BankView,C.valid → A.w=w → B.w=w' →
      A.good C v s → B.good C v s →
      (∀ x∈Ioo C.l C.r,∃ l,Tendsto A.a (𝓝[points C.inside] (x:ℂ)) (𝓝 l) ∧
        Tendsto B.a (𝓝[points C.inside] (x:ℂ)) (𝓝 l)) →
      MapsTo (localCoord A.f) (points C.inside) (points (hCap 2)) →
      MapsTo (localCoord B.f) (points C.inside) (points (hCap 2)) →
      coordField C.inside (localCoord A.f) A.a (chi k) p.1.2 =
        coordField C.inside (localCoord B.f) B.a (chi k) p.2.2 →
      BankView.agreesPast C A B p.1.1 p.2.1 := by
  let F := fun p : Curve×HField => (p.1.through (outerCircle 1),restrictField (hCap 2) p.2)
  have hF : Measurable F := ((N6_1C.measurable_through
    (N6_3Nest.isOpen_pt_image Metric.isOpen_ball).isClosed_compl).comp measurable_fst).prodMk
      ((N25_2.measurable_restrictField hO).comp measurable_snd)
  have ho : ordinary k := ⟨hk.1,hk.2.le⟩
  letI := N4_5K.isProb_paired ho hw
  letI := N4_5K.isProb_paired ho hw'
  obtain ⟨Q,hQ,hQJ,hQA,hQB,hMatch⟩ := complete_two_reference_reads
    (P:=J) (μ₁:=paired k w) (μ₂:=paired k w')
    measurable_fst measurable_snd hF hF hJA hJB
  letI := hQ
  let R := fun z : (((Curve×Fld (hCap 2))×(Curve×Fld (hCap 2)))×(Curve×HField))×(Curve×HField) =>
    (z.1.2,z.2)
  have hR : Measurable R := (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hRA : (Q.map R).map Prod.fst≪paired k w := by
    rw [Measure.map_map measurable_fst hR]
    exact hQA
  have hRB : (Q.map R).map Prod.snd≪paired k w' := by
    rw [Measure.map_map measurable_snd hR]
    exact hQB
  have hGraph := ae_uniform_bank_continuation ho hw hw' s v hRA hRB
  have hFull := ae_of_ae_map hR.aemeasurable hGraph
  have hSimpleA := ae_of_ae_map (measurable_snd.comp measurable_fst).aemeasurable
    (hQA.ae_le (ae_paired_simple_start hk hw))
  have hSimpleB := ae_of_ae_map measurable_snd.aemeasurable
    (hQB.ae_le (ae_paired_simple_start hk hw'))
  let Good := fun p : (Curve×Fld (hCap 2))×(Curve×Fld (hCap 2)) =>
    ∀ C : Cap,∀ A B : BankView,C.valid → A.w=w → B.w=w' →
      A.good C v s → B.good C v s →
      (∀ x∈Ioo C.l C.r,∃ l,Tendsto A.a (𝓝[points C.inside] (x:ℂ)) (𝓝 l) ∧
        Tendsto B.a (𝓝[points C.inside] (x:ℂ)) (𝓝 l)) →
      MapsTo (localCoord A.f) (points C.inside) (points (hCap 2)) →
      MapsTo (localCoord B.f) (points C.inside) (points (hCap 2)) →
      coordField C.inside (localCoord A.f) A.a (chi k) p.1.2 =
        coordField C.inside (localCoord B.f) B.a (chi k) p.2.2 →
      BankView.agreesPast C A B p.1.1 p.2.1
  have hDesc : ∀ᵐ z∂Q,Good z.1.1 := by
    filter_upwards [hMatch,hFull,hSimpleA,hSimpleB] with z hz hg ha hb
    intro C A B hC hAw hBw hA hB hlift hAO hBO hh
    obtain ⟨hza,hzb⟩ := hz
    have hreadA := congrArg Prod.snd hza
    have hreadB := congrArg Prod.snd hzb
    change restrictField (hCap 2) z.1.2.2=z.1.1.1.2 at hreadA
    change restrictField (hCap 2) z.2.2=z.1.1.2.2 at hreadB
    rw [←hreadA,←hreadB,bank_read_restrict hO hA hAO,bank_read_restrict hO hB hBO] at hh
    have hcurveA := congrArg Prod.fst hza
    have hcurveB := congrArg Prod.fst hzb
    change z.1.2.1.through (outerCircle 1)=z.1.1.1.1 at hcurveA
    change z.2.1.through (outerCircle 1)=z.1.1.2.1 at hcurveB
    rw [←hcurveA,←hcurveB,Curve.through,Curve.through]
    exact agreesPast_prefix hA hB ha.1 hb.1 (first_outer_pos ha.2) (first_outer_pos hb.2)
      (hg C A B hC hAw hBw hA hB hlift hh)
  exact hQJ ▸ N21_2.ae_map_pred_standard (measurable_fst.comp measurable_fst) hDesc

end IGBlueprint.Lib.N28_2
