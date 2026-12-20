import IGBlueprint.Lib.N5_2ThresholdProfile
import IGBlueprint.Lib.N5_4Mirror
import IGBlueprint.Lib.N1_1LiftMeas

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open scoped NNReal ENNReal Classical ComplexConjugate

namespace IGBlueprint.Lib.N5_2
open IGBlueprint

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- A finite terminal stage has its genuine Loewner endpoint as the
endpoint of the quotient curve. -/
theorem finish_stage {a : Stage} (ha : a∈PathMeasurable.good) (hf : a.life<⊤) :
    a.path.finish=pt (a.η a.life.toNNReal) := by
  rw [PathMeasurable.path_eq_raw ha,N4_3Rep.finish_ofRaw,PathMeasurable.raw_apply,if_pos ha]
  change a.fromTime 1=pt (a.η a.life.toNNReal)
  simp [Stage.fromTime,Stage.endPoint,hf.ne]

/-- The pure right threshold profile gives a chordal curve whose
finite endpoint is a real point strictly beyond the outermost site. -/
theorem ae_chordal_landing_right {q : ℝ} (hq : flowing q) {w : Word} (hw : w.ordered)
    {R : ℝ} (hR : 0<R) (hmax : ∀ i : Fin w.right.length,w.xR i ≤ R)
    (hcut : w.cum .right R= -2) (hprev : ∀ r,0 ≤ r → r<R → -2<w.cum .right r)
    (hleft : ∀ r,0 ≤ r → -2<w.cum .left r) :
    ∀ᵐ c ∂chordal q w,c.finish≠pole ∧ (value c.finish).im=0 ∧ R<(value c.finish).re := by
  have hF : Measurable fun c : Curve=>c.finish := N1_1.measurable_run 1
  have hV := N1_1.measurable_value.comp hF
  have hM : MeasurableSet {c : Curve | c.finish≠pole ∧ (value c.finish).im=0 ∧ R<(value c.finish).re} :=
    ((measurableSet_eq_fun hF measurable_const).compl).inter
      ((measurableSet_eq_fun (Complex.continuous_im.measurable.comp hV) measurable_const).inter
        (measurableSet_lt measurable_const (Complex.continuous_re.measurable.comp hV)))
  unfold chordal
  apply (ae_map_iff (PathMeasurable.aemeasurable_path hq.1 hw) hM).2
  filter_upwards [ae_terminal_of_right_profile hq hw hR hmax hcut hprev hleft,
    N3_2.ae_good (N2_6.isStageLaw_stageLaw hq.1 hw)] with a ha hg
  rw [finish_stage hg ha.1]
  exact ⟨OnePoint.coe_ne_infty _,ha.2.1,ha.2.2⟩

/-- Reflection gives the corresponding landing strictly to the left
of the outermost illegal site. -/
theorem ae_chordal_landing_left {q : ℝ} (hq : flowing q) {w : Word} (hw : w.ordered)
    {R : ℝ} (hR : 0<R) (hmax : ∀ i : Fin w.left.length,-w.xL i ≤ R)
    (hcut : w.cum .left R= -2) (hprev : ∀ r,0 ≤ r → r<R → -2<w.cum .left r)
    (hright : ∀ r,0 ≤ r → -2<w.cum .right r) :
    ∀ᵐ c ∂chordal q w,c.finish≠pole ∧ (value c.finish).im=0 ∧ (value c.finish).re< -R := by
  have h := ae_chordal_landing_right hq (N15_3.ordered_swap hw) hR (R := R)
      (fun i=>by rw [N15_3.xR_swap]; exact hmax _)
      (by rw [N5_4.cum_swap]; exact hcut)
      (fun r hr hR=>by rw [N5_4.cum_swap]; exact hprev r hr hR)
      (fun r hr=>by rw [N5_4.cum_swap]; exact hright r hr)
  rw [N15_3.chordal_swap hq.1 hw] at h
  have h' := ae_of_ae_map (N1_1.measurable_cmap N1_1.iso_mirror).aemeasurable h
  filter_upwards [h'] with c hc
  rw [N15_3.finish_cmap] at hc
  have hfin : c.finish≠pole := by intro he; rw [he] at hc; exact hc.1 rfl
  have he : c.finish=pt (value c.finish) := (N17_2Chart.pt_value hfin).symm
  rw [he,N1_1.mirror_pt] at hc
  refine ⟨hfin,?_,?_⟩
  · have hh := hc.2.1
    change (-(star (value c.finish))).im=0 at hh
    simpa [Complex.neg_im,Complex.conj_im] using hh
  · have hh := hc.2.2
    change R< (-(star (value c.finish))).re at hh
    change R< - (conj (value c.finish)).re at hh
    rw [Complex.conj_re] at hh
    linarith

end IGBlueprint.Lib.N5_2
