import IGBlueprint.Lib.N4_6BoundaryFamily
import IGBlueprint.Lib.N4_6Receiving
import IGBlueprint.Lib.N4_6RestartFamily
import IGBlueprint.Lib.N4_6HistoryRead
import IGBlueprint.Lib.N4_6Active

/-! The countable landing-end stopping family supports all countably many
past-readable receiving charts on the original coupled law. On each genuine
landing we also retain the actual generating restarted stage and the
measurable history that determines the receiving geometry. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N62_4

open IGBlueprint InteractingSLE InteractingSLE.LocalExt
open IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N4_6ReceivingLaw
open IGBlueprint.Lib.N4_6RestartGen IGBlueprint.Lib.N4_6RestartActual
open IGBlueprint.Lib.N4_6HistoryRead IGBlueprint.Lib.N4_6Active
open IGBlueprint.Lib.N4_6LandingStop IGBlueprint.Lib.N4_6Gen IGBlueprint.Lib.N2_3KK
open Sec2.Assembly Exist.Param12
open QuantumZipper (Hbar)

open IGBlueprint.Lib.N4_6BoundaryFamily IGBlueprint.Lib.N4_6Receiving
open InteractingSLE.Exist.Staged IGBlueprint.Lib.N15_1M

/-- A jointly Borel carrier of full measure at every ready word transfers to all
actual ready stopped words in a countable family. -/
theorem ae_restart_carrier {k : ℝ} {nL nR : ℕ} {Ω ι : Type} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Countable ι] {m : ι → MeasurableSpace Ω} (R : ∀ i, Restart k nL nR (m i) P)
    {E : Set (Word × (Curve × HField))} (hE : MeasurableSet E)
    (hfull : ∀ u, u.ready → ∀ᵐ z ∂paired k u, (u,z) ∈ E) :
    ∀ᵐ ω ∂P, ∀ i, ω ∈ (R i).F → ((R i).u ω).ready → ((R i).u ω,(R i).Y ω) ∈ E := by
  let d (i : ι) (ω : Ω) : WordData nL nR := encN nL nR ((R i).u ω)
  let D : Set (WordData nL nR × (Curve × HField)) :=
    (fun p : WordData nL nR × (Curve × HField) => (wordOf p.1,p.2)) ⁻¹' E
  have hD : MeasurableSet D := ((measurable_wordOf.comp measurable_fst).prodMk measurable_snd) hE
  have hd (i : ι) : Measurable[m i] (d i) := (measurable_encN nL nR).comp (R i).mu
  have he (i : ι) (ω : Ω) : wordOf (d i ω) = (R i).u ω :=
    wordOf_encN ((R i).lenL ω) ((R i).lenR ω)
  filter_upwards [ae_receiving_tests R d hd (fun _ => D) (fun _ => hD)] with ω hω i hF hr
  have h := hω i hF hr.1
    ((hfull _ hr).mono fun z hz => show (wordOf (d i ω),z) ∈ E from (he i ω).symm ▸ hz)
  change (wordOf (d i ω),(R i).Y ω) ∈ E at h
  rwa [he] at h

/-- The same full Borel carrier holds at every genuine landing end, with the
actual restarted stage and stopped geometric history retained. -/
theorem ae_landing_carrier {k : ℝ} {w : Word} (hk : 0 < k) (hw : w.ordered)
    {s : Side} {v : ℝ} {E : Set (Word × (Curve × HField))} (hE : MeasurableSet E)
    (hfull : ∀ u, u.ready → ∀ᵐ z ∂paired k u, (u,z) ∈ E) :
    ∀ᵐ p ∂coupled k w, ∀ t : ℝ≥0, p.1.landingEnd w s v t →
      ∃ K : DrivingHist w.left.length w.right.length, ∃ b : Stage,
        histPrefix K = p.1.segment t ∧ histChart K = N37_3.lchart p.1.toDrive.realDriver t ∧
        b.generated ∧ Continuous b.W ∧ b.W 0 = 0 ∧ b.life = p.1.life-t ∧
        (∀ u : ℝ≥0, (u : ℝ≥0∞) < b.life → b.W u = p.1.W (t+u)-p.1.W t) ∧
        b.path = p.1.liftedFuture t ∧
        (p.1.reword w t,(b.path,p.1.active k p.2 t)) ∈ E := by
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
  let Q := stageOfC w W VL VR ζ
  let h : Ω → HField := fun p => p.2
  have hC := isOptionalHullCoupling_canon hk hπ
  have hX : IsMeasurableKilledDriving W VL VR ζ := InteractingSLE.Coupling.IsIntegratedSLEEvolution.isMeasurableKilledDriving hC.1
  let T (i : ℚ × ℕ) (ω : Ω) := landingStopN (Q ω) (i.1 : ℝ).toNNReal i.2
  have hs (i : ℚ × ℕ) : IsStoppingTime (drivingFiltration P hX) fun ω => (T i ω : WithTop ℝ≥0) :=
    isStoppingTime_landingStopN hk hw hC hX _ _
  choose K hKm R hR using fun i => restart_identified_with_history hk hw hC hX (T i) (hs i)
  have hGraph := ae_restart_carrier R hE hfull
  have hA (ω : Ω) : Q ω = (canonPair w (ω.1.down,ω.2)).1 := by
    unfold Q canonPair stageOfC stageN
    congr 1
  have hGen := ae_stageOfC_gen hk hw hC
  have hGood := ae_good_stageOfC hk hC
  have hlift : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (Q ω).landingEnd w s v t →
      ∃ K₀ : DrivingHist w.left.length w.right.length, ∃ b : Stage,
        histPrefix K₀ = (Q ω).segment t ∧ histChart K₀ = N37_3.lchart (Q ω).toDrive.realDriver t ∧
        b.generated ∧ Continuous b.W ∧ b.W 0 = 0 ∧ b.life = (Q ω).life-t ∧
        (∀ u : ℝ≥0, (u : ℝ≥0∞) < b.life → b.W u = (Q ω).W (t+u)-(Q ω).W t) ∧
        b.path = (Q ω).liftedFuture t ∧
        ((Q ω).reword w t,(b.path,(Q ω).active k (h ω) t)) ∈ E := by
    filter_upwards [ae_all_iff.2 hR,hGraph,hGen,hGood,hC.1.2.2.2.2] with ω hRω hGω hg hgood hp t ht
    have hgen := generated_of_mem hg
    obtain ⟨ht0,htalive,j,hj⟩ := exists_landing_stop_index hgen ht
    have htζ : (t : ℝ≥0∞) < ζ ω := htalive
    have hTe : T j ω = t := hj
    obtain ⟨hK,hb,hbW,hb0,hbl,hshift,hRF,hRu,hRY⟩ :=
      hRω j (hTe.symm ▸ ht0) (hTe.symm ▸ htζ)
    let b := pvStage w W VL VR ζ (T j) ω
    rw [hTe] at hbl hshift hRu hRY
    have hp' : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR (fun t => W t ω)
        (fun i t => VL i t ω) (fun i t => VR i t ω) (fun t => B t ω) (ζ ω) := hp
    have hprefix := histPrefix_eq (T := T j) hgen hp' hgood (hTe.symm ▸ ht0) (hTe.symm ▸ htζ)
    have hchart := histChart_eq_stage (T := T j) hp' hgood (hTe.symm ▸ htζ)
    rw [← hK,hTe] at hprefix hchart
    have hpath := (N4_6Lifted.liftedFuture_eq hgen hb hg.1.1.1 hbW hg.1.2.1 hb0 ht0 htalive hbl hshift).symm
    refine ⟨K j ω,b,hprefix,hchart,hb,hbW,hb0,hbl,hshift,hpath,?_⟩
    have hready : ((Q ω).reword w t).ready := ready_reword_of_path hgood.2.1 htalive
    have h := hGω j hRF (hRu.symm ▸ hready)
    rw [hRu,hRY,← hpath] at h
    exact h
  refine ae_coupled_of_canon hk hw hπ ?_
  have hLift := hlift
  -- Change the lifted property into the corresponding canonical-pair event.
  simp only [hA] at hLift
  unfold P at hLift
  rw [Exist.Param12.liftμ,Exist.Param12.measurableEmbedding_liftUp.ae_map_iff] at hLift
  exact hLift

end IGBlueprint.Lib.N62_4
