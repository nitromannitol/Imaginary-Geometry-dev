import IGBlueprint.Lib.N62_8FinRdTime
import IGBlueprint.Lib.N42_1FinTest
import IGBlueprint.Lib.N4_6Kernel

/-!
# Node 65.1: the sample test at own tests

`testCarrier k T E`: at the time of every test `T i` which is reached before the end, the remaining word, the lifted future and the active
field lie in `E`. The tests may read a log. The proof is the one of `N62_8Fin.timeCarrier`, with the stopping times of `N42_1Fin.isStoppingTime_test`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N65_1Fin

open IGBlueprint IGBlueprint.Lib.N62_4 InteractingSLE InteractingSLE.LocalExt
open IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N4_6ReceivingLaw
open IGBlueprint.Lib.N4_6RestartGen IGBlueprint.Lib.N4_6RestartActual
open IGBlueprint.Lib.N4_6HistoryRead IGBlueprint.Lib.N4_6Active
open IGBlueprint.Lib.N4_6LandingStop IGBlueprint.Lib.N4_6Gen IGBlueprint.Lib.N2_3KK
open Sec2.Assembly Exist.Param12
open IGBlueprint.Lib.N4_6BoundaryFamily IGBlueprint.Lib.N4_6Receiving
open InteractingSLE.Exist.Staged IGBlueprint.Lib.N15_1M
open IGBlueprint.Lib.N42_1Fin (OwnT minT isStoppingTime_test)
open N42_1WordReads

variable {ι : Type}

/-- The jointly Borel sample test at the tests `T i`, which read the log. -/
def testCarrier (k : ℝ) (T : ι → WordLog → Stage → ℝ≥0∞) (E : Set (Word × (Curve × HField))) :
    Set ((Word × WordLog) × (Stage × HField)) :=
  {p | p.2.1 ∈ Gen ∧ ∀ i,
    let t := (T i p.1.2 p.2.1).toNNReal
    0 < t → T i p.1.2 p.2.1 < p.2.1.life → futureStage p.2.1 t ∈ Gen ∧
      (rewordC p.2.1 p.1.1 t, (futureCode p.2.1 t, activeCode k p.2.1 p.2.2 t)) ∈ E}

theorem measurableSet_testCarrier [Countable ι] (k : ℝ) {T : ι → WordLog → Stage → ℝ≥0∞} (hT : ∀ i, Measurable (Function.uncurry (T i)))
    {E : Set (Word × (Curve × HField))} (hE : MeasurableSet E) : MeasurableSet (testCarrier k T E) := by
  let P := (Word × WordLog) × (Stage × HField)
  have h (j : ι) : MeasurableSet {p : P |
    let t := (T j p.1.2 p.2.1).toNNReal
    0 < t → T j p.1.2 p.2.1 < p.2.1.life → futureStage p.2.1 t ∈ Gen ∧
      (rewordC p.2.1 p.1.1 t, (futureCode p.2.1 t, activeCode k p.2.1 p.2.2 t)) ∈ E} := by
    let S (p : P) : ℝ≥0∞ := T j p.1.2 p.2.1
    have hS : Measurable S := (hT j).comp (measurable_fst.snd.prodMk measurable_snd.fst)
    let t (p : P) : ℝ≥0 := (S p).toNNReal
    have ht : Measurable t := ENNReal.measurable_toNNReal.comp hS
    let A (p : P) := (p.2.1, t p)
    have hA : Measurable A := measurable_snd.fst.prodMk ht
    have hgen := measurable_futureStage.comp hA measurableSet_gen
    have htest := ((measurable_rewordC.comp (hA.prodMk measurable_fst.fst)).prodMk
      ((measurable_futureCode.comp hA).prodMk ((measurable_activeCode k).comp (hA.prodMk measurable_snd.snd)))) hE
    have hm := (measurableSet_lt (measurable_const (a := (0:ℝ≥0))) ht).compl.union
      ((measurableSet_lt hS (PathMeasurable.measurable_life.comp measurable_snd.fst)).compl.union (hgen.inter htest))
    convert hm using 1
    ext p
    simp [S, t, A, imp_iff_not_or]
  have he : testCarrier k T E = {p : P | p.2.1 ∈ Gen} ∩ ⋂ j, {p : P |
    let t := (T j p.1.2 p.2.1).toNNReal
    0 < t → T j p.1.2 p.2.1 < p.2.1.life → futureStage p.2.1 t ∈ Gen ∧
      (rewordC p.2.1 p.1.1 t, (futureCode p.2.1 t, activeCode k p.2.1 p.2.2 t)) ∈ E} := by
    ext p
    simp only [mem_inter_iff, mem_iInter]
    rfl
  rw [he]
  exact (measurable_snd.fst measurableSet_gen).inter (MeasurableSet.iInter h)

/-- A coupling, with its frozen stage, is a signed coupling of the frozen stage; before the end the processes are the given ones. -/
theorem frozen_coupling {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [hP : IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ}
    {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {h : Ω → HField}
    (hC : IsOptionalHullCoupling k w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ h) :
    ∃ F : Filtration ℝ≥0 mΩ, SignedCoupling k w P F (stageOfC w W VL VR ζ) B h ∧ Measurable (stageOfC w W VL VR ζ) ∧
      (∀ᵐ ω ∂P, (stageOfC w W VL VR ζ ω).toDrive.frozen w ∧ (stageOfC w W VL VR ζ ω).generated) ∧
      Nonempty (RecordedDrive w (stageOfC w W VL VR ζ)) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → (stageOfC w W VL VR ζ ω).W t = W t ω ∧
        (∀ i, (stageOfC w W VL VR ζ ω).toDrive.left w i t = VL i t ω) ∧ ∀ i, (stageOfC w W VL VR ζ ω).toDrive.right w i t = VR i t ω := by
  have hE := hC.1
  set D : Ω → Drive := StageLaw.driveOf w W VL VR ζ with hD
  have hDm : Measurable D := StageLaw.measurable_driveOf hE.2.1 hE.2.2.1 hE.2.2.2.1
  obtain ⟨hEv, hfrz⟩ := StageLaw.evolves_driveOf hk hE
  have hgood : ∀ᵐ ω ∂P, StageLaw.Good k w (fun t => B t ω) (ζ ω) (fun t => W t ω)
      (fun i t => VL i t ω) (fun j t => VR j t ω) := by
    filter_upwards [hE.2.2.2.2, InteractingSLE.IsIntegratedSLEEvolution.ae_tendsto_threshold hE hk]
      with ω hp hl
    exact StageLaw.mkDrive_good hp fun x hx hT => by
      obtain ⟨a, b, c, hh, -⟩ := hl x hx hT
      exact ⟨a, b, c, hh⟩
  have hηm : Measurable fun ω => (stageOfC w W VL VR ζ ω).η :=
    N2_3.measurable_ctrace_comp (measurable_pi_iff.2 fun t => (N2_3.measurable_drive_W_at t).comp hDm)
      (N2_3.measurable_drive_life.comp hDm)
  have hXm : Measurable (stageOfC w W VL VR ζ) := by
    refine StageLaw.measurable_of_comap ?_
    simp only [Function.comp_def]
    refine hDm.prodMk (hηm.prodMk ?_)
    convert measurable_const (a := true) using 1
    funext ω
    exact decide_eq_true (StageLaw.continuous_creg _)
  have hE' : IsIntegratedSLEEvolution k w.xL w.xR w.ρL w.ρR P (usualAugmentation 𝓕 P)
      (fun t ω => (stageOfC w W VL VR ζ ω).W t) (fun i t ω => (stageOfC w W VL VR ζ ω).toDrive.left w i t)
      (fun j t ω => (stageOfC w W VL VR ζ ω).toDrive.right w j t) B (fun ω => (stageOfC w W VL VR ζ ω).life) := hEv.2
  have hX' := N2_3.isMeasurableKilledDriving_of (w := w) hDm
  have hC' : IsOptionalHullCoupling k w.xL w.xR w.ρL w.ρR P (usualAugmentation 𝓕 P)
      (fun t ω => (stageOfC w W VL VR ζ ω).W t) (fun i t ω => (stageOfC w W VL VR ζ ω).toDrive.left w i t)
      (fun j t ω => (stageOfC w W VL VR ζ ω).toDrive.right w j t) B (fun ω => (stageOfC w W VL VR ζ ω).life) h := by
    refine N2_3.isOptionalHullCoupling_congr hC hE' hX' ?_
    filter_upwards [hgood] with ω hω
    exact ⟨rfl, fun t ht => hω.2.2 t ht⟩
  have hgen : ∀ᵐ ω ∂P, (stageOfC w W VL VR ζ ω).generated := by
    have h13 := InteractingSLE.IsIntegratedSLEEvolution.ae_exists_isGeneratingTrace
      (hE := hE') hk hw
    filter_upwards [h13, hfrz, hE'.2.2.2.2] with ω h1 h2 h3
    obtain ⟨-, η₀, hη, hinf⟩ := h1
    exact StageLaw.generated_ctrace hη h2.1 h3.1 hinf
  refine ⟨_, ⟨hP, hC', hgen.mono fun ω hω => hω.1⟩, hXm, ?_, ⟨hX'⟩, ?_⟩
  · filter_upwards [hfrz, hgen] with ω h1 h2 using ⟨h1, h2⟩
  · filter_upwards [hgood] with ω hω t ht
    exact hω.2.2 t ht

/-- **The restarted samples at own tests** lie in every Borel set which is full for all ready words. -/
theorem ae_testCarrier [Countable ι] {k : ℝ} {w : Word} (hk : flowing k) (hw : w.ready) {T : WordLog → ι → Stage → ℝ≥0∞} (l : WordLog)
    (hT : ∀ i, OwnT (T l i)) {E : Set (Word × (Curve × HField))} (hE : MeasurableSet E)
    (hfull : ∀ u, u.ready → ∀ᵐ z ∂paired k u, (u,z) ∈ E) :
    ∀ᵐ p ∂coupled k w, ((w,l),p) ∈ testCarrier k (fun i l => T l i) E := by
  obtain ⟨ν,hπ⟩ := exists_canonCond (ρL := w.ρL) (ρR := w.ρR) hk.1 hw.1
  let π : Measure (XCode w.left.length w.right.length × LQGMetric.DistOn upperHalfPlaneOpens) := ν
  have : IsProbabilityMeasure π := by unfold π; infer_instance
  let P := liftμ.{0} π
  let Ω := ULift.{0} (XCode w.left.length w.right.length) × LQGMetric.DistOn upperHalfPlaneOpens
  have : StandardBorelSpace Ω := standardBorel_lift _ _
  have : IsProbabilityMeasure P := by unfold P liftμ; infer_instance
  let W₀ (t : ℝ≥0) (p : Ω) := Wl t p.1
  let VL₀ (i : Fin w.left.length) (t : ℝ≥0) (p : Ω) := cvL p.1.down i t
  let VR₀ (j : Fin w.right.length) (t : ℝ≥0) (p : Ω) := cvR p.1.down j t
  let B (t : ℝ≥0) (p : Ω) := cb p.1.down t
  let ζ₀ (p : Ω) := cζ p.1.down
  let X : Ω → Stage := stageOfC w W₀ VL₀ VR₀ ζ₀
  let h : Ω → HField := fun p => p.2
  have hC₀ := isOptionalHullCoupling_canon hk.1 hπ
  obtain ⟨F, hS, hXm, hfg, ⟨hX⟩, hsame⟩ := frozen_coupling hk.1 hw.1 hC₀
  have hC := hS.2.1
  let W (t : ℝ≥0) (ω : Ω) := (X ω).W t
  let VL (i : Fin w.left.length) (t : ℝ≥0) (ω : Ω) := (X ω).toDrive.left w i t
  let VR (i : Fin w.right.length) (t : ℝ≥0) (ω : Ω) := (X ω).toDrive.right w i t
  let ζ (ω : Ω) := (X ω).life
  let Q := stageOfC w W VL VR ζ
  have hQX : ∀ᵐ ω ∂P, Q ω = X ω := by
    filter_upwards [hsame] with ω hω
    exact stageOfC_congr w rfl (fun t ht => (hω t ht).1) (fun i t ht => (hω t ht).2.1 i) fun j t ht => (hω t ht).2.2 j
  let S (i : ι × ℕ) (ω : Ω) : ℝ≥0 := (min (min (T l i.1 (X ω)) (X ω).life) (i.2 : ℝ≥0)).toNNReal
  have hs (i : ι × ℕ) : IsStoppingTime (drivingFiltration P hX) fun ω => (S i ω : WithTop ℝ≥0) := by
    have h1 := (isStoppingTime_test hS hk.1 hw hXm hfg hX (hT i.1)).min_const (i.2 : ℝ≥0)
    have e : (fun ω => (S i ω : WithTop ℝ≥0)) = fun ω => min (minT (fun ω => T l i.1 (X ω)) (fun ω => (X ω).life) ω) ((i.2 : ℝ≥0) : ℝ≥0∞) :=
      funext fun ω => ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))
    show IsStoppingTime (driveInfo P w X hX) _
    rw [e]
    exact h1
  choose K hKm R hR using fun i => restart_identified_with_history hk.1 hw.1 hC hX (S i) (hs i)
  have hGraph := ae_restart_carrier R hE hfull
  have hA (ω : Ω) : X ω = (canonPair w (ω.1.down,ω.2)).1 := by
    unfold X canonPair stageOfC stageN
    congr 1
  have hGen := ae_stageOfC_gen hk.1 hw.1 hC
  have hGood := ae_good_stageOfC hk.1 hC
  have hlift : ∀ᵐ ω ∂P, ((w,l),(X ω,h ω)) ∈ testCarrier k (fun i l => T l i) E := by
    filter_upwards [ae_all_iff.2 hR,hGraph,hGen,hGood,hC.1.2.2.2.2,hQX] with ω hRω hGω hg hgood hp hQ
    rw [← hQ]
    refine ⟨hg,?_⟩
    intro j t ht0 htT
    change T l j (Q ω) < _ at htT
    change _ ∧ (rewordC (Q ω) w t,(futureCode (Q ω) t,activeCode k (Q ω) (h ω) t))∈E
    have htt : t = (T l j (X ω)).toNNReal := by rw [← hQ]
    have hne : T l j (X ω) ≠ ⊤ := by rw [← hQ]; exact ne_top_of_lt htT
    obtain ⟨n, hn⟩ : ∃ n : ℕ, t ≤ n := exists_nat_ge t
    have hSt : S (j,n) ω = t := by
      show (min (min (T l j (X ω)) (X ω).life) (n : ℝ≥0)).toNNReal = t
      have h1 : T l j (X ω) ≤ (X ω).life := by have := htT.le; rwa [hQ] at this
      rw [min_eq_left h1, min_eq_left, htt]
      rw [← ENNReal.coe_toNNReal hne, ← htt]; exact_mod_cast hn
    have htζ : (t : ℝ≥0∞) < ζ ω := by
      rw [htt, ENNReal.coe_toNNReal hne, ← hQ]
      have := htT; rw [hQ] at this ⊢; exact this
    obtain ⟨hK,hb,hbW,hb0,hbl,hshift,hRF,hRu,hRY⟩ := hRω (j,n) (hSt.symm ▸ ht0) (hSt.symm ▸ htζ)
    let b := pvStage w W VL VR ζ (S (j,n)) ω
    have hp' : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR (fun t=>W t ω)
      (fun i t=>VL i t ω) (fun j t=>VR j t ω) (fun t=>B t ω) (ζ ω) := hp
    have hWb : b.W=fun u=>(Q ω).W (S (j,n) ω+u)-(Q ω).W (S (j,n) ω) := pvStage_driver_eq hp' hgood (hSt.symm ▸ htζ)
    have hηb : b.η=StageLaw.ctrace b.toDrive := rfl
    rw [hSt] at hWb hbl hshift hRu hRY
    have hfgen := futureStage_gen hgood.1.1 hb hWb hbl hηb
    have hpath := (N4_6Lifted.liftedFuture_eq (generated_of_mem hg) hb hg.1.1.1 hbW hg.1.2.1 hb0 ht0 htζ hbl hshift).symm
    have hfut := (futureCode_eq hgood.1.1 hb hWb hbl hηb).trans hpath
    have hactive := activeCode_eq (k:=k) (h:=h ω) (t:=t) hg.1.1.1 hg.1.2.1
    have hready := ready_reword_of_path hgood.2.1 (show (t : ℝ≥0∞) < (Q ω).life from htζ)
    have h := hGω (j,n) hRF (hRu.symm ▸ hready)
    refine ⟨hfgen,?_⟩
    rw [rewordC_eq hgood.1,hfut,hactive]
    rwa [hRu,hRY] at h
  refine ae_coupled_of_canon hk.1 hw.1 hπ ?_
  have hLift := hlift
  simp only [hA] at hLift
  unfold P at hLift
  rw [Exist.Param12.liftμ,Exist.Param12.measurableEmbedding_liftUp.ae_map_iff] at hLift
  exact hLift

/-- On the Borel carrier the lifted future and the active field obey the test at the time of every own test. -/
theorem testCarrier_at {k : ℝ} {w : Word} {l : WordLog} {a : Stage} {h : HField} {T : ι → WordLog → Stage → ℝ≥0∞}
    {E : Set (Word × (Curve × HField))} (hp : ((w,l),(a,h)) ∈ testCarrier k T E) {j : ι} {t : ℝ≥0} (hj : T j l a = t)
    (ht0 : 0 < t) (htL : (t:ℝ≥0∞) < a.life) :
    (a.reword w t,(a.liftedFuture t,a.active k h t)) ∈ E := by
  obtain ⟨ha,hTest⟩ := hp
  have hg := generated_of_mem ha
  have hT := hTest j
  simp only [hj, ENNReal.toNNReal_coe] at hT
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

end IGBlueprint.Lib.N65_1Fin
