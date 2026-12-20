import IGBlueprint.Lib.N4_6BoundaryFamily
import IGBlueprint.Lib.N4_6ReceiverCharts
import IGBlueprint.Lib.N2_8Transfer
import IGBlueprint.Lib.N6_2Runs
import IGBlueprint.Lib.N2_6Core

/-! Transfer the actual generated stage and all its receiving tests to the
curve-and-field marginal without requiring the test event to be Borel. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N4_6BankSample

open IGBlueprint InteractingSLE IGBlueprint.Lib.N4_6
open IGBlueprint.Lib.N2_3KK IGBlueprint.Lib.N4_6Gen
open IGBlueprint.Lib.N4_6RestartGen IGBlueprint.Lib.N4_6LandingStop
open IGBlueprint.Lib.N2_8 IGBlueprint.Lib.N4_6ReceiverCharts
open Sec2.Assembly Exist.Param12

/-- A property of the actual stage almost surely under the coupled law
has a stage witness almost surely under the paired law. -/
theorem ae_paired_exists_stage {k : ℝ} {w : Word} (hk : 0 < k) (hw : w.ordered)
    {Q : Stage → HField → Prop} (hQ : ∀ᵐ p ∂coupled k w, Q p.1 p.2) :
    ∀ᵐ z ∂paired k w, ∃ a : Stage, a.path = z.1 ∧ Q a z.2 := by
  obtain ⟨ν,hπ⟩ := exists_canonCond (ρL := w.ρL) (ρR := w.ρR) hk hw
  let π : Measure (XCode w.left.length w.right.length × LQGMetric.DistOn upperHalfPlaneOpens) := ν
  haveI : IsProbabilityMeasure π := by unfold π; infer_instance
  let _ : StandardBorelSpace (XCode w.left.length w.right.length × LQGMetric.DistOn upperHalfPlaneOpens) :=
    StandardBorelSpace.prod
  let f : XCode w.left.length w.right.length × LQGMetric.DistOn upperHalfPlaneOpens → Stage × HField :=
    fun y => (stageN (wdOf w) y.1,y.2)
  have hfm : Measurable f := (measurable_stageN.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd
  have he : coupled k w = π.map f := coupled_eq_canon hk hw hπ
  have hpath := IGBlueprint.Lib.N2_3.ae_path_coupled hk hw
  rw [he] at hQ hpath
  have h₀ := ae_of_ae_map hfm.aemeasurable hQ
  have h₁ := ae_of_ae_map hfm.aemeasurable hpath
  rw [paired_eq_map_raw hk hw,he,Measure.map_map measurable_rawPair hfm]
  have hM : Measurable (rawPair ∘ f) := measurable_rawPair.comp hfm
  have hS : ∀ᵐ y ∂π, ∃ a : Stage, a.path = (rawPair (f y)).1 ∧ Q a (rawPair (f y)).2 := by
    filter_upwards [h₀,h₁] with y hy hpath
    exact ⟨(f y).1,hpath,hy⟩
  exact ae_map_of_injOn hM (e := id) measurable_id
    (C := univ) MeasurableSet.univ (fun _ _ _ _ h => h) (ae_of_all _ fun _ => mem_univ _) hS

/-- The original bank sample is generating, simple up to its finite clock,
and its frozen force processes satisfy the actual integrated equations. -/
theorem ae_bank_stage {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready) :
    ∀ᵐ p ∂coupled k w, p.1.generated ∧ Continuous p.1.W ∧ p.1.W 0 = 0 ∧
      0 < p.1.life ∧ SimpleStage p.1 ∧
      ∃ B : ℝ≥0 → ℝ, IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR p.1.W
        (fun i => p.1.toDrive.left w i) (fun j => p.1.toDrive.right w j) B p.1.life := by
  obtain ⟨ν,hπ⟩ := exists_canonCond (ρL := w.ρL) (ρR := w.ρR) hk.1 hw.1
  let π : Measure (XCode w.left.length w.right.length × LQGMetric.DistOn upperHalfPlaneOpens) := ν
  haveI : IsProbabilityMeasure π := by unfold π; infer_instance
  let P := liftμ.{0} π
  let Ω := ULift.{0} (XCode w.left.length w.right.length) × LQGMetric.DistOn upperHalfPlaneOpens
  haveI : StandardBorelSpace Ω := standardBorel_lift _ _
  haveI : IsProbabilityMeasure P := by unfold P liftμ; infer_instance
  let W (t : ℝ≥0) (p : Ω) := Wl t p.1
  let VL (i : Fin w.left.length) (t : ℝ≥0) (p : Ω) := cvL p.1.down i t
  let VR (j : Fin w.right.length) (t : ℝ≥0) (p : Ω) := cvR p.1.down j t
  let B (t : ℝ≥0) (p : Ω) := cb p.1.down t
  let ζ (p : Ω) := cζ p.1.down
  let A := stageOfC w W VL VR ζ
  let h : Ω → HField := fun p => p.2
  have hC := isOptionalHullCoupling_canon hk.1 hπ
  have hμ := isCoupledLaw_of_coupling hk.1 hw.1 hC
  have he : coupled k w = P.map fun ω => (A ω,h ω) :=
    IGBlueprint.Lib.N2_3.isCoupledLaw_unique hk.1 hw.1
      (Classical.epsilon_spec (IGBlueprint.Lib.N2_3.exists_isCoupledLaw hk.1 hw.1)) hμ
  have hAm : Measurable A := measurable_stageOfC hC
  have hGen := ae_stageOfC_gen hk.1 hw.1 hC
  have hGood := ae_good_stageOfC hk.1 hC
  have hF : (coupled k w).map Prod.fst = stageLaw k w := by
    obtain ⟨e,X,h',⟨hXm,⟨F,B',hP',hSC,-⟩,hfg⟩,hmap,he'⟩ := hμ
    have hS : IsStageLaw k w (e.law.map X) :=
      ⟨e,X,⟨hXm,⟨F,B',hP',hSC.1⟩,hfg⟩,hXm.aemeasurable,rfl⟩
    rw [he,← he', AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hmap]
    exact IGBlueprint.Lib.N2_3.isStageLaw_unique hk.1 hw.1 hS (IGBlueprint.Lib.N2_6.isStageLaw_stageLaw hk.1 hw.1)
  have hSimple := N2_8Four.n2_8_of_transfer k w hk hw (N2_8Transfer.simpleTransfer hk hw)
  rw [← hF,he,Measure.map_map measurable_fst (hAm.prodMk measurable_snd)] at hSimple
  have hSimple' := ae_of_ae_map hAm.aemeasurable hSimple
  rw [he]
  refine ae_map_stage (hAm.prodMk measurable_snd) (hGen.mono fun _ ha => ha.1.1) ?_
  filter_upwards [hGen,hGood,hSimple'] with ω hg hgood hs
  have hp : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR (A ω).W
      (fun i => (A ω).toDrive.left w i) (fun j => (A ω).toDrive.right w j) (fun t => B t ω) (A ω).life := hgood.2.1
  exact ⟨generated_of_mem hg,hg.1.1.1,hg.1.2.1,N6_2Runs.life_pos hp hw.2,hs,⟨_,hp⟩⟩

end IGBlueprint.Lib.N4_6BankSample
