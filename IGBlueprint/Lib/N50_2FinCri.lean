import IGBlueprint.Lib.N50_2FinNea
import IGBlueprint.Lib.N50_2FinSpl
import IGBlueprint.Lib.N50_2FinDefs
import IGBlueprint.Lib.N4_6BankSample
import IGBlueprint.Lib.N42_4FinChd
import IGBlueprint.Lib.N37_3Stage

/-!
# Node 50.2: the stage of the critical pair, almost surely

`Stg K g`: the stage which is read from the field `g` is good, its path is the graph of `g`, its forces solve the equations, and at the time at
which it swallows a label its lifted future is the joint graph of the restarted word (`stg_ae`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.StrongMarkov (GoodSt)
open IGBlueprint.Lib.N2_3KK IGBlueprint.Lib.N4_6Gen
open IGBlueprint.Lib.N4_6RestartGen IGBlueprint.Lib.N4_6LandingStop
open IGBlueprint.Lib.N4_6
open InteractingSLE.Sec2.Assembly InteractingSLE.Exist.Param12
open InteractingSLE

/-- **The forces of the stage solve the equations**, almost surely. -/
theorem ae_sle {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    ∀ᵐ p ∂coupled k w, ∃ B : ℝ≥0 → ℝ, IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR p.1.W
        (fun i => p.1.toDrive.left w i) (fun j => p.1.toDrive.right w j) B p.1.life := by
  obtain ⟨ν,hπ⟩ := exists_canonCond (ρL := w.ρL) (ρR := w.ρR) hk hw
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
  have hC := isOptionalHullCoupling_canon hk hπ
  have hμ := isCoupledLaw_of_coupling hk hw hC
  have he : coupled k w = P.map fun ω => (A ω,h ω) :=
    IGBlueprint.Lib.N2_3.isCoupledLaw_unique hk hw
      (Classical.epsilon_spec (IGBlueprint.Lib.N2_3.exists_isCoupledLaw hk hw)) hμ
  have hAm : Measurable A := measurable_stageOfC hC
  have hGen := ae_stageOfC_gen hk hw hC
  have hGood := ae_good_stageOfC hk hC
  rw [he]
  refine ae_map_stage (hAm.prodMk measurable_snd) (hGen.mono fun _ ha => ha.1.1) ?_
  filter_upwards [hGood] with ω hgood
  exact ⟨fun t => B t ω, hgood.2.1⟩

/-- **From the coupling to the field.** -/
theorem crit_ae {K : ℝ} (hK : 4 < K) {P : Stage × HField → Prop} (h : ∀ᵐ a ∂coupled K (criticalPair K), P a) :
    ∀ᵐ g ∂(criticalPair K).field K, P (criticalStage K g, g) := by
  have hK0 : 0 < K := by linarith
  have hw := (N42_4Fin.crit_legal hK).1
  have hE : Measurable (criticalStage K) ∧ (∀ᵐ a ∂coupled K (criticalPair K), criticalStage K a.2 = a.1) :=
    Classical.epsilon_spec (N37_3Stage.exists_stageGraph hK0 hw)
  obtain ⟨hG, hs⟩ := hE
  obtain ⟨N, h1, h2, h3⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have h4 : MeasurableSet {g : HField | (criticalStage K g, g) ∉ N} := (hG.prodMk measurable_id h2).compl
  have h5 : ∀ᵐ g ∂(criticalPair K).field K, (criticalStage K g, g) ∉ N := by
    rw [← N37_3.coupled_snd hK0 hw, ae_map_iff measurable_snd.aemeasurable h4]
    filter_upwards [hs, measure_eq_zero_iff_ae_notMem.1 h3] with a ha hb
    rw [ha]; exact hb
  filter_upwards [h5] with g hg
  by_contra hn
  exact hg (h1 hn)

/-- What holds for the stage of almost every field. -/
structure Stg (K : ℝ) (g : HField) : Prop where
  good : criticalStage K g ∈ GoodSt
  path : (criticalStage K g).path = graphPath K (criticalPair K) g
  sle : ∃ B : ℝ≥0 → ℝ, IsIntegratedSLEPath K (criticalPair K).xL (criticalPair K).xR (criticalPair K).ρL (criticalPair K).ρR (criticalStage K g).W
    (fun i => (criticalStage K g).toDrive.left (criticalPair K) i) (fun j => (criticalStage K g).toDrive.right (criticalPair K) j) B
    (criticalStage K g).life
  gra : ∀ y ∈ H, ∀ t : ℝ≥0, swE y (criticalStage K g) = t → (criticalStage K g).η t ≠ y →
    ((criticalStage K g).reword (criticalPair K) t).ordered ∧
      jointGraph ((K, (criticalStage K g).reword (criticalPair K) t), (criticalStage K g).active K g t) = (criticalStage K g).liftedFuture t

theorem stg_ae {K : ℝ} (hK : 4 < K) : ∀ᵐ g ∂(criticalPair K).field K, Stg K g := by
  have hK0 : 0 < K := by linarith
  have hw := (N42_4Fin.crit_legal hK).1
  have hs : -2 < ∑ i, min ((criticalPair K).ρL i) 0 := by
    show -2 < ∑ i : Fin 1, min ((criticalPair K).ρL i) 0
    rw [Fin.sum_univ_one]
    exact lt_min (N42_4Fin.crit_gt hK) (by norm_num)
  have hs' : -2 < ∑ i, min ((criticalPair K).ρR i) 0 := by
    show -2 < ∑ i : Fin 1, min ((criticalPair K).ρR i) 0
    rw [Fin.sum_univ_one]
    exact lt_min (N42_4Fin.crit_gt hK) (by norm_num)
  have h1 : ∀ᵐ p ∂coupled K (criticalPair K), p.1 ∈ GoodSt := by
    have := StrongMarkov.ae_goodSt hK0 hw hs hs'
    rw [← N15_6.coupled_fst hK0 hw] at this
    exact ae_of_ae_map measurable_fst.aemeasurable this
  have h2 : ∀ᵐ p ∂coupled K (criticalPair K), graphPath K (criticalPair K) p.2 = p.1.path :=
    ae_of_ae_map (N37_3.aemeasurable_pathPair hK0 hw) (N15_6.fieldGraph_graphPath hK0 hw).2
  have h3 : ∀ᵐ p ∂coupled K (criticalPair K), ∀ n : ℕ, TopologicalSpace.denseSeq ℂ n ∈ H → ∀ t : ℝ≥0,
      swE (TopologicalSpace.denseSeq ℂ n) p.1 = t → (p.1.reword (criticalPair K) t).ordered ∧
        jointGraph ((K, p.1.reword (criticalPair K) t), p.1.active K p.2 t) = p.1.liftedFuture t := by
    refine ae_all_iff.2 fun n => ?_
    by_cases hn : TopologicalSpace.denseSeq ℂ n ∈ H
    · exact (ae_graph_sw hK0 hw hn).mono fun p hp _ => hp
    · exact ae_of_all _ fun p h => absurd h hn
  filter_upwards [crit_ae hK h1, crit_ae hK h2, crit_ae hK h3, crit_ae hK (ae_sle hK0 hw)] with g a1 a2 a3 a4
  refine ⟨a1, a2.symm, a4, fun y hy t ht hne => ?_⟩
  obtain ⟨ε, hε, hB⟩ := near_label a1 hy ht hne
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_mem_open isOpen_ball ⟨y, mem_ball_self hε⟩
  obtain ⟨h5, h6⟩ := hB _ hn
  exact a3 n h5 t h6

end IGBlueprint.Lib.N50_2Fin
