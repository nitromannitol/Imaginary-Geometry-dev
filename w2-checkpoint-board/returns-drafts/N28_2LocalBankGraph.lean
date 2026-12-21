import IGBlueprint.Lib.N28_2BankTruncated
import IGBlueprint.Lib.N28_2TwoReferenceCompletion
import IGBlueprint.Lib.N21_2AeDescendPred
import IGBlueprint.Lib.N5_2FiniteSimple
import IGBlueprint.Lib.N15_1Back
import IGBlueprint.Lib.N6_3Nest
import IGBlueprint.S27Order
import IGBlueprint.S04Local

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

theorem first_outer_pos {c : Curve} (hc : c.start=pt 0) :
    c.firstTime (outerCircle 1)∈Ioc (0:ℝ) 1 := by
  refine ⟨?_,N2_9.firstTime_le_one c _⟩
  have hclosed : IsClosed (outerCircle 1) :=
    (N6_3Nest.isOpen_pt_image Metric.isOpen_ball).isClosed_compl
  by_cases h : ∃ u : unitInterval,c.rep u∈outerCircle 1
  · obtain ⟨u,hu,hm⟩ := N2_9.exists_first hclosed c h
    rw [←hu]
    rcases eq_or_lt_of_le u.2.1 with h0|h0
    · exfalso
      rw [show u=0 from Subtype.ext h0.symm,←N6_3.start_eq_rep,hc] at hm
      exact hm (mem_image_of_mem _ (by simp))
    · exact h0
  · push_neg at h
    rw [N2_9.firstTime_eq_one h]
    exact one_pos

/-- Actual side-record observations have starting-point and simplicity
properties inherited from their ready full chord reference. -/
theorem ae_paired_simple_start {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ready) :
    ∀ᵐ p ∂paired k w,p.1.Simple ∧ p.1.start=pt 0 := by
  have h : ∀ᵐ c ∂chordal k w,c.Simple ∧ c.start=pt 0 :=
    (N5_2.ae_chordal_simple_ready hk hw).and (N15_1.ae_start_ready hk.1 hw)
  exact ae_of_ae_map measurable_fst.aemeasurable
    ((N4_5ZT.paired_fst hk.1 hw.1).symm ▸ h)

/-- The strict bank continuation theorem applies to any joint coupling
of two actual retained-window references with dominated marginals.
Full reference completions preserve their joint law, and the common
outgoing piece can be shortened before either original cap exit. -/
theorem ae_local_bank_continuation {k v : ℝ} (hk : flowing k) (hv : -2<v)
    {s : Side} {C : Cap} {A B : BankView} (hC : C.valid)
    (hA : A.good C v s) (hB : B.good C v s)
    (hlift : ∀ x∈Ioo C.l C.r,∃ l,
      Tendsto A.a (𝓝[points C.inside] (x:ℂ)) (𝓝 l) ∧
      Tendsto B.a (𝓝[points C.inside] (x:ℂ)) (𝓝 l))
    (hO : hCap 2≤hWin)
    (hAO : MapsTo (localCoord A.f) (points C.inside) (points (hCap 2)))
    (hBO : MapsTo (localCoord B.f) (points C.inside) (points (hCap 2)))
    {J : Measure ((Curve×Fld (hCap 2))×(Curve×Fld (hCap 2)))} [IsProbabilityMeasure J]
    (hJA : J.map Prod.fst≪localReference k A.w)
    (hJB : J.map Prod.snd≪localReference k B.w) :
    ∀ᵐ p∂J,coordField C.inside (localCoord A.f) A.a (chi k) p.1.2 =
      coordField C.inside (localCoord B.f) B.a (chi k) p.2.2 →
      BankView.agreesPast C A B p.1.1 p.2.1 := by
  let F := fun p : Curve×HField => (p.1.through (outerCircle 1),restrictField (hCap 2) p.2)
  have hF : Measurable F := ((N6_1C.measurable_through
    (N6_3Nest.isOpen_pt_image Metric.isOpen_ball).isClosed_compl).comp measurable_fst).prodMk
      ((N25_2.measurable_restrictField hO).comp measurable_snd)
  have ho : ordinary k := ⟨hk.1,hk.2.le⟩
  letI := N4_5K.isProb_paired ho hA.1
  letI := N4_5K.isProb_paired ho hB.1
  obtain ⟨Q,hQ,hQJ,hQA,hQB,hMatch⟩ := complete_two_reference_reads
    (P:=J) (μ₁:=paired k A.w) (μ₂:=paired k B.w)
    measurable_fst measurable_snd hF hF hJA hJB
  letI := hQ
  let R := fun z : (((Curve×Fld (hCap 2))×(Curve×Fld (hCap 2)))×(Curve×HField))×(Curve×HField) =>
    (z.1.2,z.2)
  have hR : Measurable R := (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hRA : (Q.map R).map Prod.fst≪paired k A.w := by
    rw [Measure.map_map measurable_fst hR]
    exact hQA
  have hRB : (Q.map R).map Prod.snd≪paired k B.w := by
    rw [Measure.map_map measurable_snd hR]
    exact hQB
  have hGraph := (n4_6 k ho s v hv).2 C A B hC hA hB hlift
    (Q.map R) ((Measure.isProbabilityMeasure_map_iff hR.aemeasurable).2 inferInstance) hRA hRB
  have hFull := ae_of_ae_map hR.aemeasurable hGraph
  have hSimpleA := ae_of_ae_map (measurable_snd.comp measurable_fst).aemeasurable
    (hQA.ae_le (ae_paired_simple_start hk hA.1))
  have hSimpleB := ae_of_ae_map measurable_snd.aemeasurable
    (hQB.ae_le (ae_paired_simple_start hk hB.1))
  have hDesc : ∀ᵐ z∂Q, (fun p : (Curve×Fld (hCap 2))×(Curve×Fld (hCap 2)) =>
      coordField C.inside (localCoord A.f) A.a (chi k) p.1.2 =
        coordField C.inside (localCoord B.f) B.a (chi k) p.2.2 →
        BankView.agreesPast C A B p.1.1 p.2.1) z.1.1 := by
    filter_upwards [hMatch,hFull,hSimpleA,hSimpleB] with z hz hg ha hb h
    obtain ⟨hza,hzb⟩ := hz
    have hreadA := congrArg Prod.snd hza
    have hreadB := congrArg Prod.snd hzb
    change restrictField (hCap 2) z.1.2.2=z.1.1.1.2 at hreadA
    change restrictField (hCap 2) z.2.2=z.1.1.2.2 at hreadB
    rw [←hreadA,←hreadB,bank_read_restrict hO hA hAO,bank_read_restrict hO hB hBO] at h
    have hcurveA := congrArg Prod.fst hza
    have hcurveB := congrArg Prod.fst hzb
    change z.1.2.1.through (outerCircle 1)=z.1.1.1.1 at hcurveA
    change z.2.1.through (outerCircle 1)=z.1.1.2.1 at hcurveB
    rw [←hcurveA,←hcurveB,Curve.through,Curve.through]
    exact agreesPast_prefix hA hB ha.1 hb.1 (first_outer_pos ha.2) (first_outer_pos hb.2) (hg h)
  exact hQJ ▸ N21_2.ae_map_pred_standard (measurable_fst.comp measurable_fst) hDesc

end IGBlueprint.Lib.N28_2
