import IGBlueprint.Lib.N62_4RestartTest
import IGBlueprint.Lib.N42_1FinTest
import IGBlueprint.Lib.N59_1FinTrkTst

/-!
# Node 72.8, `HitStep`: the restart of a strand at the time of a test

`capT`: the time of a test, not later than the end of the strand and the time `N`; it is a stopping time (`stop_capT`). `stopCarrier`: the Borel set of samples which restart at these
times as samples of `E`. `ae_stopCarrier`: almost every sample is in this set.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint InteractingSLE InteractingSLE.LocalExt
open IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N4_6ReceivingLaw
open IGBlueprint.Lib.N4_6RestartGen IGBlueprint.Lib.N4_6RestartActual
open IGBlueprint.Lib.N4_6HistoryRead IGBlueprint.Lib.N4_6Active
open IGBlueprint.Lib.N4_6LandingStop IGBlueprint.Lib.N4_6Gen IGBlueprint.Lib.N2_3KK IGBlueprint.Lib.N2_3
open Sec2.Assembly Exist.Param12 Sec7
open IGBlueprint.Lib.N4_6BoundaryFamily IGBlueprint.Lib.N4_6Receiving
open InteractingSLE.Exist.Staged IGBlueprint.Lib.N15_1M
open IGBlueprint.Lib.N62_4 IGBlueprint.Lib.N42_1Fin
open N42_1WordReads

/-- The time of the test `T`, not later than the end of the strand and the time `N`. -/
def capT (T : Stage → ℝ≥0∞) (N : ℝ≥0) (a : Stage) : ℝ≥0 := (min (min (T a) a.life) N).toNNReal

theorem coe_capT (T : Stage → ℝ≥0∞) (N : ℝ≥0) (a : Stage) : (capT T N a : ℝ≥0∞) = min (min (T a) a.life) N :=
  ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))

/-- The samples which restart at the time of a test of `i` as samples of `E`. -/
def stopCarrier (k : ℝ) (E : Set (Word × (Curve × HField))) (i : BoundaryTurn) : Set (WordLog × (Word × (Stage × HField))) :=
  {p | p.2.2.1 ∈ Gen ∧ ∀ N : ℕ,
    let t := capT (i.test p.1) N p.2.2.1
    0 < t → (t : ℝ≥0∞) < p.2.2.1.life → futureStage p.2.2.1 t ∈ Gen ∧
      (rewordC p.2.2.1 p.2.1 t, (futureCode p.2.2.1 t, activeCode k p.2.2.1 p.2.2.2 t)) ∈ E}

theorem measurableSet_stopCarrier (k : ℝ) {E : Set (Word × (Curve × HField))} (hE : MeasurableSet E) {i : BoundaryTurn} (hi : i.valid) :
    MeasurableSet (stopCarrier k E i) := by
  let P := WordLog × (Word × (Stage × HField))
  have hX : Measurable fun p : P => p.2.2.1 := measurable_snd.snd.fst
  have hl : Measurable fun p : P => p.2.2.1.life := PathMeasurable.measurable_life.comp hX
  have h (N : ℕ) : MeasurableSet {p : P |
    let t := capT (i.test p.1) N p.2.2.1
    0 < t → (t : ℝ≥0∞) < p.2.2.1.life → futureStage p.2.2.1 t ∈ Gen ∧
      (rewordC p.2.2.1 p.2.1 t, (futureCode p.2.2.1 t, activeCode k p.2.2.1 p.2.2.2 t)) ∈ E} := by
    let T (p : P) := capT (i.test p.1) N p.2.2.1
    have hT : Measurable T := (((hi.1.comp (measurable_fst.prodMk hX)).min hl).min measurable_const).ennreal_toNNReal
    let A (p : P) := (p.2.2.1, T p)
    have hA : Measurable A := hX.prodMk hT
    have hgen := measurable_futureStage.comp hA measurableSet_gen
    have htest := ((measurable_rewordC.comp (hA.prodMk measurable_snd.fst)).prodMk
      ((measurable_futureCode.comp hA).prodMk ((measurable_activeCode k).comp (hA.prodMk measurable_snd.snd.snd)))) hE
    have hm := (measurableSet_lt (measurable_const (a := (0:ℝ≥0))) hT).compl.union
      ((measurableSet_lt (measurable_coe_nnreal_ennreal.comp hT) hl).compl.union (hgen.inter htest))
    convert hm using 1
    ext p
    simp [T, A, imp_iff_not_or]
  have he : stopCarrier k E i = {p : P | p.2.2.1 ∈ Gen} ∩ ⋂ N : ℕ, {p : P |
    let t := capT (i.test p.1) N p.2.2.1
    0 < t → (t : ℝ≥0∞) < p.2.2.1.life → futureStage p.2.2.1 t ∈ Gen ∧
      (rewordC p.2.2.1 p.2.1 t, (futureCode p.2.2.1 t, activeCode k p.2.2.1 p.2.2.2 t)) ∈ E} := by
    ext p
    simp only [mem_inter_iff, mem_iInter]
    rfl
  rw [he]
  exact (hX measurableSet_gen).inter (MeasurableSet.iInter h)

variable {k : ℝ} {w : Word} {Ω : Type} [mΩ : MeasurableSpace Ω] [hΩ : StandardBorelSpace Ω] {P : Measure Ω} [hP : IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ} {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ}
    {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {h : Ω → HField}

/-- The stage of a coupling is a coupling in its own coordinates. -/
theorem signed_of (hk : 0 < k) (hw : w.ordered) (hC : IsOptionalHullCoupling k w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ h) :
    ∃ F, SignedCoupling k w P F (stageOfC w W VL VR ζ) B h := by
  have hE := hC.1
  obtain ⟨hEv, hfrz⟩ := StageLaw.evolves_driveOf hk hE
  have hgood := ae_good_stageOfC hk hC
  have hgen := ae_stageOfC_gen hk hw hC
  have hE' : IsIntegratedSLEEvolution k w.xL w.xR w.ρL w.ρR P (usualAugmentation 𝓕 P)
      (fun t ω => (stageOfC w W VL VR ζ ω).W t) (fun i t ω => (stageOfC w W VL VR ζ ω).toDrive.left w i t)
      (fun j t ω => (stageOfC w W VL VR ζ ω).toDrive.right w j t) B (fun ω => (stageOfC w W VL VR ζ ω).life) := hEv.2
  have hX' := isMeasurableKilledDriving_of (w := w) (N2_3.measurable_toDrive.comp (measurable_stageOfC hC))
  refine ⟨_, hP, isOptionalHullCoupling_congr hC hE' hX' ?_, ?_⟩
  · filter_upwards [hgood] with ω hω
    exact ⟨rfl, fun t ht => hω.2.2 t ht⟩
  · filter_upwards [hgen] with ω hω
    exact (generated_of_mem hω).1

/-- **The time of a test is a stopping time.** -/
theorem stop_capT (hk : 0 < k) (hw : w.ready) (hC : IsOptionalHullCoupling k w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ h)
    (hX : IsMeasurableKilledDriving W VL VR ζ) {T : Stage → ℝ≥0∞} (hT : OwnT T) (N : ℝ≥0) :
    IsStoppingTime (drivingFiltration P hX) fun ω => (capT T N (stageOfC w W VL VR ζ ω) : WithTop ℝ≥0) := by
  obtain ⟨F, hS⟩ := signed_of hk hw.1 hC
  have hAm : Measurable (stageOfC w W VL VR ζ) := measurable_stageOfC hC
  have hGood := ae_good_stageOfC hk hC
  have hGen := ae_stageOfC_gen hk hw.1 hC
  have hX' : RecordedDrive w (stageOfC w W VL VR ζ) := isMeasurableKilledDriving_of (w := w) (N2_3.measurable_toDrive.comp hAm)
  have hf : drivingFiltration P hX = driveInfo P w (stageOfC w W VL VR ζ) hX' := by
    refine Exist.drivingFiltration_congr_ae hX hX' ?_
    filter_upwards [hGood] with ω hω
    exact ⟨rfl, fun t ht => hω.2.2 t ht⟩
  have h1 := isStoppingTime_test hS hk hw hAm (by
    filter_upwards [hGood, hGen] with ω h3 h4
    exact ⟨h3.1, generated_of_mem h4⟩) hX' hT
  have h2 := stop_min h1 (stop_const _ N)
  rw [hf]
  have e : (fun ω => (capT T N (stageOfC w W VL VR ζ ω) : WithTop ℝ≥0)) =
      minT (minT (fun ω => T (stageOfC w W VL VR ζ ω)) fun ω => (stageOfC w W VL VR ζ ω).life) fun _ => (N : ℝ≥0∞) :=
    funext fun ω => coe_capT T N _
  rw [e]; exact h2

omit mΩ hΩ hP in
/-- **Almost every sample restarts at the time of the test.** -/
theorem ae_stopCarrier (hk : 0 < k) (hw : w.ready) {E : Set (Word × (Curve × HField))} (hE : MeasurableSet E)
    (hfull : ∀ u, u.ready → ∀ᵐ z ∂paired k u, (u, z) ∈ E) {i : BoundaryTurn} (hi : i.valid) (l : WordLog) :
    ∀ᵐ p ∂coupled k w, (l, (w, p)) ∈ stopCarrier k E i := by
  obtain ⟨ν, hπ⟩ := exists_canonCond (ρL := w.ρL) (ρR := w.ρR) hk hw.1
  let π : Measure (XCode w.left.length w.right.length × LQGMetric.DistOn upperHalfPlaneOpens) := ν
  have : IsProbabilityMeasure π := by unfold π; infer_instance
  let P := liftμ.{0} π
  let Ω := ULift.{0} (XCode w.left.length w.right.length) × LQGMetric.DistOn upperHalfPlaneOpens
  have : StandardBorelSpace Ω := standardBorel_lift _ _
  have : IsProbabilityMeasure P := by unfold P liftμ; infer_instance
  let W (t : ℝ≥0) (p : Ω) := Wl t p.1
  let VL (i : Fin w.left.length) (t : ℝ≥0) (p : Ω) := cvL p.1.down i t
  let VR (j : Fin w.right.length) (t : ℝ≥0) (p : Ω) := cvR p.1.down j t
  let B (t : ℝ≥0) (p : Ω) := cb p.1.down t
  let ζ (p : Ω) := cζ p.1.down
  let Q := stageOfC w W VL VR ζ
  let h : Ω → HField := fun p => p.2
  have hC := isOptionalHullCoupling_canon hk hπ
  have hX : IsMeasurableKilledDriving W VL VR ζ := InteractingSLE.Coupling.IsIntegratedSLEEvolution.isMeasurableKilledDriving hC.1
  have hT : OwnT (i.test l) := ⟨hi.1.comp (measurable_const.prodMk measurable_id), fun a b t => hi.2.2 l a b t⟩
  let T (N : ℕ) (ω : Ω) := capT (i.test l) N (Q ω)
  have hs (N : ℕ) : IsStoppingTime (drivingFiltration P hX) fun ω => (T N ω : WithTop ℝ≥0) := stop_capT hk hw hC hX hT N
  choose K hKm R hR using fun N => restart_identified_with_history hk hw.1 hC hX (T N) (hs N)
  have hGraph := ae_restart_carrier R hE hfull
  have hA (ω : Ω) : Q ω = (canonPair w (ω.1.down, ω.2)).1 := by
    unfold Q canonPair stageOfC stageN
    congr 1
  have hGen := ae_stageOfC_gen hk hw.1 hC
  have hGood := ae_good_stageOfC hk hC
  have hlift : ∀ᵐ ω ∂P, (l, (w, (Q ω, h ω))) ∈ stopCarrier k E i := by
    filter_upwards [ae_all_iff.2 hR, hGraph, hGen, hGood, hC.1.2.2.2.2] with ω hRω hGω hg hgood hp
    refine ⟨hg, ?_⟩
    intro N
    dsimp only
    intro ht0 htζ
    obtain ⟨hK, hb, hbW, hb0, hbl, hshift, hRF, hRu, hRY⟩ := hRω N ht0 htζ
    let b := pvStage w W VL VR ζ (T N) ω
    have hp' : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR (fun t => W t ω)
      (fun i t => VL i t ω) (fun j t => VR j t ω) (fun t => B t ω) (ζ ω) := hp
    have hWb : b.W = fun u => (Q ω).W (T N ω + u) - (Q ω).W (T N ω) := pvStage_driver_eq hp' hgood htζ
    have hηb : b.η = StageLaw.ctrace b.toDrive := rfl
    have hfgen := futureStage_gen hgood.1.1 hb hWb hbl hηb
    have hpath := (N4_6Lifted.liftedFuture_eq (generated_of_mem hg) hb hg.1.1.1 hbW hg.1.2.1 hb0 ht0 htζ hbl hshift).symm
    have hfut := (futureCode_eq hgood.1.1 hb hWb hbl hηb).trans hpath
    have hactive := activeCode_eq (k := k) (h := h ω) (t := T N ω) hg.1.1.1 hg.1.2.1
    have hready := ready_reword_of_path hgood.2.1 htζ
    have h := hGω N hRF (hRu.symm ▸ hready)
    refine ⟨hfgen, ?_⟩
    change (rewordC (Q ω) w (T N ω), (futureCode (Q ω) (T N ω), activeCode k (Q ω) _ (T N ω))) ∈ E
    rw [rewordC_eq hgood.1, hfut, hactive]
    rwa [hRu, hRY] at h
  refine ae_coupled_of_canon hk hw.1 hπ ?_
  have hLift := hlift
  simp only [hA] at hLift
  unfold P at hLift
  rw [Exist.Param12.liftμ, Exist.Param12.measurableEmbedding_liftUp.ae_map_iff] at hLift
  exact hLift

end IGBlueprint.Lib.N72_8Fin
