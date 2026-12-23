import IGBlueprint.Lib.N27_4_ArcRead
import IGBlueprint.Lib.N65_4FinT8
import IGBlueprint.Lib.N35_3FinZerCut
import IGBlueprint.Lib.N24_1MeasurableCut
import IGBlueprint.Lib.N65_1FinArmAvo
import IGBlueprint.Lib.N79_1Transfer
import IGBlueprint.Lib.N37_4FinTipChr
import IGBlueprint.Lib.N37_4FinBnkFaiA
import IGBlueprint.Lib.N27_1CapChart
import IGBlueprint.Lib.N35_2Fin

/-!
# The transfer from the stopped chordal pair to a cap

Copies of `sub_trace`, `circle_closed`, `through_piece`, `read_meas`, `cap_transfer` of `N79_1FedLaw` with the same words; that module reaches the node
files of sections 78 and 79 through its imports, this one does not.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Mkf

open IGBlueprint

variable {o : Opening}

theorem sub_trace {a b : Curve} (h : a.subarc b) : a.trace ⊆ b.trace := by
  obtain ⟨u, hu, v, hv, rfl⟩ := h
  rw [N15_1.trace_part b hu.1 hv.1 hv.2]
  exact image_mono (Icc_subset_Icc hu.1 hv.2)

theorem circle_closed (R : ℝ) : IsClosed (outerCircle R) := by
  unfold outerCircle
  exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).isClosed_compl

/-- A simple curve from 0, stopped at a circle, is a piece of positive length. -/
theorem through_piece {C : Curve} {R : ℝ} (hC : C.Simple) (h0 : C.run 0 = pt 0) (hR : 0 < R) :
    (C.through (outerCircle R)).Simple ∧ (C.through (outerCircle R)).subarc C := by
  have h1 : 0 < C.firstTime (outerCircle R) := N27_4.firstTime_pos (circle_closed R) (by
    rw [h0]; exact fun h => h ⟨0, mem_ball_self hR, rfl⟩)
  have h2 := N37_3.firstTime_mem C (outerCircle R)
  have h3 : C.through (outerCircle R) = C.part 0 (C.firstTime (outerCircle R)) := by
    have h4 := N65_4Fin.through_part C (outerCircle R) (t := 1) ⟨zero_le_one, le_rfl⟩
    rwa [N1_1.part_zero_one, mul_one] at h4
  rw [h3]
  exact ⟨N4_5B.simple_part hC le_rfl h1 h2.2, 0, ⟨le_rfl, zero_le_one⟩, _, ⟨h2.1, h2.2⟩, rfl⟩

/-- The path and the field of a cap are read measurably. -/
theorem read_meas {q C : ℝ} {L : CircleWord → Measure DiskPair} (hq : 0 < q) (hL : DiskKernels q 0 C L) (hv : o.valid) :
    AEMeasurable (fun x : DiskPair => (o.cut x.1, o.localField q 0 C x.2)) (L o.a) := by
  obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls hv.1
  have h1 : ∀ᵐ x ∂L o.a, N24_1Fin.Reg o x.1 := by
    refine ae_of_ae_map (f := Prod.fst) (p := fun r => N24_1Fin.Reg o r) measurable_fst.aemeasurable ?_
    rw [(hL.2 _ hv.1.1).1.1]
    exact (N24_2Fin.ae_rg (μ := 0/Real.sqrt q) hq hε hcl).mono fun r hr => hr.reg rfl
  refine ⟨fun x => (N24_1.cutM o x.1, o.localField q 0 C x.2),
    ((N24_1.measurable_cutM o).comp measurable_fst).prodMk ((N35_3Zer.measurable_localField hv q C).comp measurable_snd), ?_⟩
  filter_upwards [h1] with x hx
  exact Prod.ext (N24_1.cutM_eq hv.2.1 hv.2.2.1 hx.valid hx.life hx.cont hx.zero) rfl

/-- **The transfer** from the stopped chordal pair to the cap. -/
theorem cap_transfer {q b C : ℝ} {J : Measure DiskPair} (hq : flowing q) (hv : o.valid) (hg : o.graph q b C J)
    (h2 : AEMeasurable (fun x : DiskPair => (o.cut x.1, o.localField q b C x.2)) J) {Z : Curve × Fld (hCap (2*o.R)) → Prop} (hZ : ∀ᵐ k ∂paired q o.word, Z (k.1.through (outerCircle o.R), restrictField (hCap (2*o.R)) k.2)) :
    ∀ᵐ y ∂J, Z (o.cut y.1, o.localField q b C y.2) := by
  have hleg := N24_1.opening_word_legal hv
  have : IsProbabilityMeasure (paired q o.word) := N4_1.isProbabilityMeasure_paired hq.1 hleg.1
  have hm : Measurable fun x : Curve × HField => (x.1.through (outerCircle o.R), restrictField (hCap (2*o.R)) x.2) :=
    ((N2_9.measurable_through (circle_closed _)).comp measurable_fst).prodMk ((N79Transfer.measurable_restrict (fun z hz => (N24_1Fin.mem_hCap.1 hz).1)).comp measurable_snd)
  have h1 : ∀ᵐ z ∂o.reference q, Z z := by
    unfold Opening.reference
    exact N22_1Fin.ae_map_of_ae' hm (N37_4Fin.stdAe_std _) (N37_4Fin.stdAe_std _) hZ
  exact ae_of_ae_map h2 (hg.2.1.1.ae_le h1)

end IGBlueprint.Lib.N79_1Mkf
