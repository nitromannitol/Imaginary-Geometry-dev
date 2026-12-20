import IGBlueprint.Lib.N5_2FullBoundary
import IGBlueprint.Lib.N5_2PocketField
import IGBlueprint.Lib.N5_2Ready
import IGBlueprint.Lib.N7_1Flow
import IGBlueprint.Lib.N7_1Norm

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N15_4

open IGBlueprint IGBlueprint.Lib InteractingSLE N5_2

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- The ordinary word's normalized boundary datum preserves its cumulative
weights and directed chord law, including passive and combined force sites. -/
theorem wordSteps_normalized {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    ((wordSteps k w).word k 0 0).ordered ∧
      (∀ s r, ((wordSteps k w).word k 0 0).cum s r = w.cum s r) ∧
      chordal k ((wordSteps k w).word k 0 0) = chordal k w := by
  have he : wordSteps k w = N7_1H.stepsOf k w := by
    have hmarks : (wordSteps k w).changes = N7_1H.marksF w :=
      Finset.coe_injective ((wordSteps_marks k w).trans (N7_1H.coe_marksF w).symm)
    change Steps.mk (w.heights k) (wordSteps k w).changes = Steps.mk (w.heights k) (N7_1H.marksF w)
    rw [hmarks]
  rw [he]
  exact N7_1N.norm_word hk hw

/-- Completed curves of actual boundary lines are a.e. measurable even when
remote force positions can kill the line after it leaves the test cap. -/
theorem aemeasurable_boundary_completion {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k x θ : ℝ} (hk : 0 < k) {D : Steps} {h : Ω → HField}
    {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞}
    (hF : IsFlowLine k D.value D.changes x θ P h η ζ) :
    AEMeasurable (fun ω => completedTrace (η ω) (ζ ω)) P := by
  let w := D.word k x θ
  have hw := word_ordered D k x θ
  have htr := ae_transient hk hw hF
  have hco := ae_continuousOn hF
  obtain ⟨h',F,W,VL,VR,B,hT,hC,hgen⟩ := hF
  obtain ⟨-,hC',-⟩ := signed_flow hC hgen
  obtain ⟨e,X,h₂,F₂,B₂,hP₂,hXm,hC₂,hr₂,hLaw⟩ := N2_3.isCoupledLaw_data (N4_1.coupled_spec hk hw)
  letI := hP₂
  have hdet : LP.HasFieldDeterminedHistories.{0} k w.xL w.xR w.ρL w.ρR :=
    Exist.Param12.hasFieldDeterminedHistories N2_3.theorem12 N2_3.theorem13 hk hw
  obtain ⟨Ψ,hΨ,g₁,g₂⟩ := Determination.exists_common_graph hdet hC' hC₂
  let G : HField → Curve := fun f => (historyCurve ((Ψ f).1,(Ψ f).2.1)).map (translate x)
  have hG : Measurable G := (N17_2Chart.continuous_mapCurve (continuous_translate _)).measurable.comp
    (measurable_historyCurve.comp ((measurable_fst.comp hΨ).prodMk (measurable_fst.comp (measurable_snd.comp hΨ))))
  refine (hG.comp hC'.2.1).aemeasurable.congr ?_
  filter_upwards [hco,htr,g₁,hC.1.2.2.2.2,hgen] with ω hc ht hg hp hη
  change (historyCurve ((Ψ (h' ω)).1,(Ψ (h' ω)).2.1)).map (translate x)=completedTrace (η ω) (ζ ω)
  rw [hg.1]
  change (historyCurve (ζ ω,(Ψ (h' ω)).2.1)).map (translate x) = completedTrace (η ω) (ζ ω)
  rw [historyCurve_eq_completed hη hp.2.2.2.1 hp.1 (regular_sub_any ⟨hc,ht⟩ x) (fun t ht=>(hg.2 t ht).1)]
  have he := map_translate_ct (regular_sub_any ⟨hc,ht⟩ x) (-x)
  simp only [Complex.ofReal_neg,neg_neg] at he
  rw [he]
  congr 1
  funext t
  push_cast
  ring

/-- Realize two driven paths on the actual original field, with the correct
boundary-line pairing at zero and at the test seed. -/
theorem actual_lines {k x : ℝ} (hk : 0 < k) {w : Word} (hw : w.legal) :
    ∃ A B : HField → Curve,
      BoundaryLine k (wordSteps k w) 0 0 (w.field k) id A ∧
      BoundaryLine k (wordSteps k w) x 0 (w.field k) id B ∧
      (w.field k).map A = chordal k w := by
  have hP : IsProbabilityMeasure (w.field k) := by
    haveI : IsProbabilityMeasure (paired k w) := N4_1.isProbabilityMeasure_paired hk hw.1
    rw [←N4_1.paired_snd' hk hw.1]
    infer_instance
  letI := hP
  let D := wordSteps k w
  have hD : D.valid := wordSteps_valid k w
  have hh : IsGFFWithBoundaryData (w.field k) id D.value D.changes :=
    gff_wordSteps hk hw.1 measurable_id Measure.map_id
  obtain ⟨hord,hcum,hlaw⟩ := wordSteps_normalized hk hw.1
  have hleg : (D.word k 0 0).legal := ⟨hord,fun s r hr=>by rw [hcum]; exact hw.2 s r hr⟩
  obtain ⟨A,hA,hAm,hAlaw⟩ := N7_1L.boundaryLine_of hk hD hleg hh
  obtain ⟨η,ζ,hF⟩ := N7_1L.exists_isFlowLine_pos hk hD (x := x) (θ := 0) hh
  let B := fun H => completedTrace (η H) (ζ H)
  refine ⟨A,B,hA,⟨aemeasurable_boundary_completion hk hF,η,ζ,hF,Eventually.of_forall fun _=>rfl⟩,?_⟩
  exact hAlaw.trans hlaw

end IGBlueprint.Lib.N15_4
