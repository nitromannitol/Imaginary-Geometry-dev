import IGBlueprint.Lib.N62_4RestartCarrier
import IGBlueprint.Lib.N62_4RestartRead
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

open N42_1WordReads

/-- The jointly Borel sample test for all capped positive live landing cuts. -/
def restartCarrier (k : ℝ) (E : Set (Word × (Curve × HField))) : Set (Word × (Stage × HField)) :=
  {p | p.2.1 ∈ Gen ∧ ∀ j : ℚ × ℕ,
    let t := landingCode (j.1:ℝ).toNNReal j.2 p.2.1
    0<t → (t:ℝ≥0∞)<p.2.1.life → futureStage p.2.1 t∈Gen ∧
      (rewordC p.2.1 p.1 t,(futureCode p.2.1 t,activeCode k p.2.1 p.2.2 t))∈E}

theorem measurableSet_restartCarrier (k : ℝ) {E : Set (Word × (Curve × HField))} (hE : MeasurableSet E) :
    MeasurableSet (restartCarrier k E) := by
  let P := Word × (Stage × HField)
  have h (j : ℚ × ℕ) : MeasurableSet {p : P |
    let t := landingCode (j.1:ℝ).toNNReal j.2 p.2.1
    0<t → (t:ℝ≥0∞)<p.2.1.life → futureStage p.2.1 t∈Gen ∧
      (rewordC p.2.1 p.1 t,(futureCode p.2.1 t,activeCode k p.2.1 p.2.2 t))∈E} := by
    let T (p : P) := landingCode (j.1:ℝ).toNNReal j.2 p.2.1
    have hT : Measurable T := (measurable_landingCode _ _).comp measurable_snd.fst
    let A (p : P) := (p.2.1,T p)
    have hA : Measurable A := measurable_snd.fst.prodMk hT
    have hgen := measurable_futureStage.comp hA measurableSet_gen
    have htest := ((measurable_rewordC.comp (hA.prodMk measurable_fst)).prodMk
      ((measurable_futureCode.comp hA).prodMk ((measurable_activeCode k).comp (hA.prodMk measurable_snd.snd)))) hE
    have hm := (measurableSet_lt (measurable_const (a := (0:ℝ≥0))) hT).compl.union
      ((measurableSet_lt (measurable_coe_nnreal_ennreal.comp hT) (PathMeasurable.measurable_life.comp measurable_snd.fst)).compl.union (hgen.inter htest))
    convert hm using 1
    ext p
    simp [T,A,imp_iff_not_or]
  have he : restartCarrier k E={p : P | p.2.1∈Gen} ∩ ⋂ j : ℚ × ℕ,{p : P |
    let t := landingCode (j.1:ℝ).toNNReal j.2 p.2.1
    0<t → (t:ℝ≥0∞)<p.2.1.life → futureStage p.2.1 t∈Gen ∧
      (rewordC p.2.1 p.1 t,(futureCode p.2.1 t,activeCode k p.2.1 p.2.2 t))∈E} := by
    ext p
    simp only [mem_inter_iff,mem_iInter]
    rfl
  rw [he]
  exact (measurable_snd.fst measurableSet_gen).inter (MeasurableSet.iInter h)

/-- Actual conditional paired laws imply the jointly Borel test at all
countably many positive live cuts. -/
theorem ae_restartCarrier {k : ℝ} {w : Word} (hk : 0<k) (hw : w.ordered)
    {E : Set (Word × (Curve × HField))} (hE : MeasurableSet E)
    (hfull : ∀ u,u.ready → ∀ᵐ z ∂paired k u,(u,z)∈E) :
    ∀ᵐ p ∂coupled k w,(w,p)∈restartCarrier k E := by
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
  have hlift : ∀ᵐ ω ∂P,(w,(Q ω,h ω))∈restartCarrier k E := by
    filter_upwards [ae_all_iff.2 hR,hGraph,hGen,hGood,hC.1.2.2.2.2] with ω hRω hGω hg hgood hp
    refine ⟨hg,?_⟩
    intro j
    have hTe : landingCode (j.1:ℝ).toNNReal j.2 (Q ω)=T j ω := landingCode_eq hg.1.1.2.2 _ _
    dsimp only
    rw [hTe]
    intro ht0 htζ
    obtain ⟨hK,hb,hbW,hb0,hbl,hshift,hRF,hRu,hRY⟩ := hRω j ht0 htζ
    let b := pvStage w W VL VR ζ (T j) ω
    have hp' : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR (fun t=>W t ω)
      (fun i t=>VL i t ω) (fun j t=>VR j t ω) (fun t=>B t ω) (ζ ω) := hp
    have hWb : b.W=fun u=>(Q ω).W (T j ω+u)-(Q ω).W (T j ω) := pvStage_driver_eq hp' hgood htζ
    have hηb : b.η=StageLaw.ctrace b.toDrive := rfl
    have hfgen := futureStage_gen hgood.1.1 hb hWb hbl hηb
    have hpath := (N4_6Lifted.liftedFuture_eq (generated_of_mem hg) hb hg.1.1.1 hbW hg.1.2.1 hb0 ht0 htζ hbl hshift).symm
    have hfut := (futureCode_eq hgood.1.1 hb hWb hbl hηb).trans hpath
    have hactive := activeCode_eq (k:=k) (h:=h ω) (t:=T j ω) hg.1.1.1 hg.1.2.1
    have hready := ready_reword_of_path hgood.2.1 htζ
    have h := hGω j hRF (hRu.symm ▸ hready)
    refine ⟨hfgen,?_⟩
    rw [rewordC_eq hgood.1,hfut,hactive]
    rwa [hRu,hRY] at h
  refine ae_coupled_of_canon hk hw hπ ?_
  have hLift := hlift
  simp only [hA] at hLift
  unfold P at hLift
  rw [Exist.Param12.liftμ,Exist.Param12.measurableEmbedding_liftUp.ae_map_iff] at hLift
  exact hLift

/-- On the Borel carrier the actual geometric lifted future and active field
obey the test at every genuine landing. No conditional law is needed for
this implication after the sample has been fixed. -/
theorem restartCarrier_landing {k : ℝ} {w : Word} {a : Stage} {h : HField}
    {E : Set (Word × (Curve × HField))} (hp : (w,(a,h))∈restartCarrier k E)
    {s : Side} {v : ℝ} {t : ℝ≥0} (ht : a.landingEnd w s v t) :
    (a.reword w t,(a.liftedFuture t,a.active k h t))∈E := by
  obtain ⟨ha,hTest⟩ := hp
  have hg := generated_of_mem ha
  obtain ⟨ht0,htL,j,hj⟩ := exists_landing_stop_index hg ht
  have he : landingCode (j.1:ℝ).toNNReal j.2 a=t := (landingCode_eq ha.1.1.2.2 _ _).trans hj
  have hT := hTest j
  rw [he] at hT
  obtain ⟨hb,hE⟩ := hT ht0 htL
  let b := futureStage a t
  have hbg := generated_of_mem hb
  have hW : ∀ u : ℝ≥0, (u:ℝ≥0∞)<b.life → b.W u=a.W (t+u)-a.W t := by
    intro u _
    simp [b,futureStage,futureDrive,StageLaw.reg_eq ha.1.1.1]
  have hl : b.life=a.life-t := rfl
  have hpath := N4_6Lifted.liftedFuture_eq hg hbg ha.1.1.1 hb.1.1.1 ha.1.2.1 hb.1.2.1 ht0 htL hl hW
  have hread : futureCode a t=b.path := (PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hbg)).symm
  have hword : rewordC a w t=a.reword w t := by
    unfold rewordC Stage.reword
    simp_rw [StageLaw.reg_eq ha.1.1.1,StageLaw.reg_eq (ha.1.1.2.1 _ _)]
    rfl
  rw [hword,hread,←hpath,activeCode_eq ha.1.1.1 ha.1.2.1] at hE
  exact hE

end IGBlueprint.Lib.N62_4
