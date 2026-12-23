import IGBlueprint.Lib.N71_2FinCho
import IGBlueprint.Lib.N4_6BoundaryFamily
import IGBlueprint.Lib.N57_1Fin
import IGBlueprint.Lib.N6_5FinSame

/-!
# Node 71.2: the clock of the ordinary chord

`ae_stage`: under the coupled law the stage is good and its tips are interior off a null set of times, with image of area zero (`TipStep` and the
countable cover of 71.2). `ae_pole`: the path of the field to infinity has the capacity clock. Node 35.3 is not used here.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N71_2Fin

open IGBlueprint InteractingSLE
open IGBlueprint.Lib
open IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N2_3KK
open Sec2.Assembly Exist.Param12

/-- **The null tips under the coupled law.** -/
theorem ae_stage (hTip : TipStep.{0}) {K : ℝ} (hK : 4 < K) {w : Word} (hw : w.ordered) :
    ∀ᵐ p ∂coupled K w, p.1 ∈ StrongMarkov.GoodSt → Tips ⊤ p.1.η := by
  have hK0 : 0 < K := by linarith
  obtain ⟨ν, hπ⟩ := exists_canonCond (ρL := w.ρL) (ρR := w.ρR) hK0 hw
  let π : Measure (XCode w.left.length w.right.length × LQGMetric.DistOn upperHalfPlaneOpens) := ν
  have : IsProbabilityMeasure π := by unfold π; infer_instance
  let P := liftμ.{0} π
  let Ω := ULift.{0} (XCode w.left.length w.right.length) × LQGMetric.DistOn upperHalfPlaneOpens
  have : IsProbabilityMeasure P := by unfold P liftμ; infer_instance
  let Q : Ω → Stage := stageOfC w (fun t p => Wl t p.1) (fun i t p => cvL p.1.down i t) (fun j t p => cvR p.1.down j t) (fun p => cζ p.1.down)
  have hC := isOptionalHullCoupling_canon hK0 hπ
  have hE := (StageLaw.evolves_driveOf hK0 hC.1).1
  have hT := ae_tips hTip hK hE.2
  have hA (ω : Ω) : Q ω = (stageN (wdOf w) ω.1.down) := by
    unfold Q stageOfC stageN
    congr 1
  have hlift : ∀ᵐ ω ∂P, Q ω ∈ StrongMarkov.GoodSt → Tips ⊤ (Q ω).η := by
    filter_upwards [hT] with ω h1 h2
    have h3 := h1 (Q ω).η h2.1.1
    have h4 : (Q ω).life = ⊤ := h2.2.1
    exact h4 ▸ h3
  refine ae_coupled_of_canon hK0 hw hπ ?_
  simp only [hA] at hlift
  unfold P at hlift
  rw [liftμ, measurableEmbedding_liftUp.ae_map_iff] at hlift
  exact hlift

/-- A property of the path of the stage holds for the chord. -/
theorem ae_chordal {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered) {p : Curve → Prop} (h : ∀ᵐ x ∂coupled K w, p x.1.path) :
    ∀ᵐ c ∂chordal K w, p c := by
  obtain ⟨ν, hπ⟩ := exists_canonCond (ρL := w.ρL) (ρR := w.ρR) hK hw
  let π : Measure (XCode w.left.length w.right.length × LQGMetric.DistOn upperHalfPlaneOpens) := ν
  have : IsProbabilityMeasure π := by unfold π; infer_instance
  let _ : StandardBorelSpace (XCode w.left.length w.right.length × LQGMetric.DistOn upperHalfPlaneOpens) := StandardBorelSpace.prod
  have hR : Measurable fun a : Stage => Curve.ofRaw (PathMeasurable.raw a) := PathMeasurable.measurable_path'
  have hf : Measurable fun y : XCode w.left.length w.right.length × LQGMetric.DistOn upperHalfPlaneOpens =>
      (stageN (wdOf w) y.1, (y.2 : HField)) := (measurable_stageN.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd
  have hg := N37_3.ae_good2 hK hw
  have e1 : chordal K w = (coupled K w).map fun a : Stage × HField => Curve.ofRaw (PathMeasurable.raw a.1) := by
    rw [← N15_6.paired_fst hK hw]
    unfold paired
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (N37_3.aemeasurable_pathPair hK hw)]
    refine Measure.map_congr ?_
    filter_upwards [hg] with a ha
    exact PathMeasurable.path_eq_raw ha.1
  have h2 : ∀ᵐ x ∂coupled K w, p (Curve.ofRaw (PathMeasurable.raw x.1)) := by
    filter_upwards [h, hg] with x h1 h2
    rw [← PathMeasurable.path_eq_raw h2.1]; exact h1
  rw [coupled_eq_canon hK hw hπ] at e1 h2
  have hRf : Measurable fun a : Stage × HField => Curve.ofRaw (PathMeasurable.raw a.1) := hR.comp measurable_fst
  rw [e1, Measure.map_map hRf hf]
  exact AeFactor.ae_map_of_ae (hRf.comp hf) (ae_of_ae_map hf.aemeasurable h2)

/-- **The path to infinity has the capacity clock.** -/
theorem ae_pole (hTip : TipStep.{0}) {K : ℝ} (hK : 4 < K) {w : Word} (hw : w.legal) :
    ∀ᵐ g ∂w.field K, ∃ τ, Par capV pole (graphPath K w g) τ 0 := by
  have hK0 : 0 < K := by linarith
  have hG := N6_5Fin.ae_goodSt_legal hK0 hw
  rw [← N15_6.coupled_fst hK0 hw.1] at hG
  refine N57_1Fin.of_graph (p := fun c => ∃ τ, Par capV pole c τ 0) hK0 hw.1 (N15_6.fieldGraph_graphPath hK0 hw.1) (ae_chordal hK0 hw.1 ?_)
  filter_upwards [ae_stage hTip hK hw.1, ae_of_ae_map measurable_fst.aemeasurable hG] with x h1 h2
  exact chord_par h2 (h1 h2)

end IGBlueprint.Lib.N71_2Fin
