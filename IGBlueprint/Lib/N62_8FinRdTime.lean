import IGBlueprint.Lib.N62_4RestartTest
import IGBlueprint.Lib.N62_8FinRdCar
import IGBlueprint.Lib.N62_4RestartCarrier
import IGBlueprint.Lib.N62_4RestartRead
import IGBlueprint.Lib.N4_6Receiving
import IGBlueprint.Lib.N4_6RestartFamily
import IGBlueprint.Lib.N4_6HistoryRead
import IGBlueprint.Lib.N4_6Active

/-!
# Node 62.8: the sample test at all rational times

`timeCarrier k E`: at every positive rational time before the end, the remaining word, the lifted future and the active field
lie in `E`. The proof is the one of `N62_4.timeCarrier`, with constant times instead of the landing times.
`ae_reads`: almost surely the field has the boundary heights at all rational times.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N62_8Fin

open IGBlueprint IGBlueprint.Lib.N62_4 InteractingSLE InteractingSLE.LocalExt
open IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N4_6ReceivingLaw
open IGBlueprint.Lib.N4_6RestartGen IGBlueprint.Lib.N4_6RestartActual
open IGBlueprint.Lib.N4_6HistoryRead IGBlueprint.Lib.N4_6Active
open IGBlueprint.Lib.N4_6LandingStop IGBlueprint.Lib.N4_6Gen IGBlueprint.Lib.N2_3KK
open Sec2.Assembly Exist.Param12
open QuantumZipper (Hbar)

open IGBlueprint.Lib.N4_6BoundaryFamily IGBlueprint.Lib.N4_6Receiving
open InteractingSLE.Exist.Staged IGBlueprint.Lib.N15_1M

open N42_1WordReads

/-- The jointly Borel sample test at all positive rational times before the end. -/
def timeCarrier (k : ℝ) (E : Set (Word × (Curve × HField))) : Set (Word × (Stage × HField)) :=
  {p | p.2.1 ∈ Gen ∧ ∀ j : ℚ,
    let t := (j:ℝ).toNNReal
    0<t → (t:ℝ≥0∞)<p.2.1.life → futureStage p.2.1 t∈Gen ∧
      (rewordC p.2.1 p.1 t,(futureCode p.2.1 t,activeCode k p.2.1 p.2.2 t))∈E}

theorem measurableSet_timeCarrier (k : ℝ) {E : Set (Word × (Curve × HField))} (hE : MeasurableSet E) :
    MeasurableSet (timeCarrier k E) := by
  let P := Word × (Stage × HField)
  have h (j : ℚ) : MeasurableSet {p : P |
    let t := (j:ℝ).toNNReal
    0<t → (t:ℝ≥0∞)<p.2.1.life → futureStage p.2.1 t∈Gen ∧
      (rewordC p.2.1 p.1 t,(futureCode p.2.1 t,activeCode k p.2.1 p.2.2 t))∈E} := by
    let T (p : P) := (j:ℝ).toNNReal
    have hT : Measurable T := measurable_const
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
  have he : timeCarrier k E={p : P | p.2.1∈Gen} ∩ ⋂ j : ℚ,{p : P |
    let t := (j:ℝ).toNNReal
    0<t → (t:ℝ≥0∞)<p.2.1.life → futureStage p.2.1 t∈Gen ∧
      (rewordC p.2.1 p.1 t,(futureCode p.2.1 t,activeCode k p.2.1 p.2.2 t))∈E} := by
    ext p
    simp only [mem_inter_iff,mem_iInter]
    rfl
  rw [he]
  exact (measurable_snd.fst measurableSet_gen).inter (MeasurableSet.iInter h)

/-- Actual conditional paired laws imply the jointly Borel test at all
positive rational times. -/
theorem ae_timeCarrier {k : ℝ} {w : Word} (hk : 0<k) (hw : w.ordered)
    {E : Set (Word × (Curve × HField))} (hE : MeasurableSet E)
    (hfull : ∀ u,u.ready → ∀ᵐ z ∂paired k u,(u,z)∈E) :
    ∀ᵐ p ∂coupled k w,(w,p)∈timeCarrier k E := by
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
  let T (i : ℚ) (ω : Ω) := (i : ℝ).toNNReal
  have hs (i : ℚ) : IsStoppingTime (drivingFiltration P hX) fun ω => (T i ω : WithTop ℝ≥0) :=
    isStoppingTime_const _ _
  choose K hKm R hR using fun i => restart_identified_with_history hk hw hC hX (T i) (hs i)
  have hGraph := ae_restart_carrier R hE hfull
  have hA (ω : Ω) : Q ω = (canonPair w (ω.1.down,ω.2)).1 := by
    unfold Q canonPair stageOfC stageN
    congr 1
  have hGen := ae_stageOfC_gen hk hw hC
  have hGood := ae_good_stageOfC hk hC
  have hlift : ∀ᵐ ω ∂P,(w,(Q ω,h ω))∈timeCarrier k E := by
    filter_upwards [ae_all_iff.2 hR,hGraph,hGen,hGood,hC.1.2.2.2.2] with ω hRω hGω hg hgood hp
    refine ⟨hg,?_⟩
    intro j
    intro t ht0 htζ
    change 0<T j ω at ht0
    change (T j ω:ℝ≥0∞)<_ at htζ
    change _ ∧ (rewordC (Q ω) w (T j ω),(futureCode (Q ω) (T j ω),activeCode k (Q ω) (h ω) (T j ω)))∈E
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

/-- On the Borel carrier the lifted future and the active field obey the test at every rational time. -/
theorem timeCarrier_at {k : ℝ} {w : Word} {a : Stage} {h : HField}
    {E : Set (Word × (Curve × HField))} (hp : (w,(a,h))∈timeCarrier k E) {j : ℚ} {t : ℝ≥0} (hj : (j:ℝ).toNNReal=t)
    (ht0 : 0 < t) (htL : (t:ℝ≥0∞) < a.life) :
    (a.reword w t,(a.liftedFuture t,a.active k h t))∈E := by
  obtain ⟨ha,hTest⟩ := hp
  have hg := generated_of_mem ha
  have hT := hTest j
  rw [hj] at hT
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

/-- **Almost surely the field has the boundary heights of the word at all rational times.** -/
theorem ae_reads {k : ℝ} {w : Word} (hk : 0<k) (hw : w.ordered) :
    ∀ᵐ p ∂coupled k w,∀ (j : ℚ) (t : ℝ≥0),(j:ℝ).toNNReal=t → 0<t → (t:ℝ≥0∞)<p.1.life →
      Reads k (p.1.reword w t) (p.1.active k p.2 t) := by
  obtain ⟨S,⟨hS,-,hfull⟩,hR⟩ := exists_read_carrier hk
  filter_upwards [ae_timeCarrier hk hw hS hfull] with p hp j t hj h0 hl
  exact hR _ (timeCarrier_at hp hj h0 hl)

end IGBlueprint.Lib.N62_8Fin
