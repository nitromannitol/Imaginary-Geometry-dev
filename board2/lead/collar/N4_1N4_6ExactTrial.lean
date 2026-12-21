import IGBlueprint.Lib.N4_6Complete
import IGBlueprint.Lib.N4_1LaunchExperimentPair
import IGBlueprint.Lib.N4_1AmbientReferenceRecordStopRead
import IGBlueprint.Lib.N4_1ConditionalObservation
import IGBlueprint.Lib.N4_1ProtectedRecord
import IGBlueprint.Lib.N4_1RecordForceGeometry
import IGBlueprint.Lib.N4_1ClosedStageForce
import IGBlueprint.Lib.N4_1OriginalStageRecord
import IGBlueprint.Lib.N4_1ClosedForcePath
import IGBlueprint.Lib.N21_1PairCodeIntegrals
import IGBlueprint.Lib.N4_5O
import IGBlueprint.Lib.N4_1Transfer
import IGBlueprint.Lib.RationalBallCover
import IGBlueprint.Lib.N4_1ConditionalTerminalGreen
import IGBlueprint.Lib.N4_1PhysicalRecordTrace
import IGBlueprint.Lib.N4_1GeneratedRecordProtection
import IGBlueprint.Lib.N4_1LaunchRecordRead
import IGBlueprint.Lib.N4_1Stage
import IGBlueprint.Lib.N4_1CanonicalPairProfile
import IGBlueprint.Lib.N4_1AmbientRecordPointTarget
import IGBlueprint.Lib.N4_1ActualPairBoundary
import IGBlueprint.Lib.N4_1CanonicalPairField
import IGBlueprint.Lib.N4_1AmbientCompletedLaunchRecordMean
import IGBlueprint.Lib.N4_1AmbientPhysicalTestMean
import IGBlueprint.Lib.N4_1AmbientPairTestMean
import IGBlueprint.Lib.N4_1AmbientMeanLocalIntegrability
import IGBlueprint.Lib.N6_1Side
import IGBlueprint.Lib.N14_1Cum
import IGBlueprint.Lib.N4_1AmbientReferenceSumRead
import IGBlueprint.Lib.N4_1AmbientReferenceActiveRead
import IGBlueprint.Lib.N4_1MeanExpansion
import IGBlueprint.Lib.N4_1AmbientInitialMeanDilation
import IGBlueprint.Lib.N4_1AmbientReferenceLawExists
import IGBlueprint.Lib.N4_1AmbientLaunchGlobalMean
import IGBlueprint.Lib.N4_1RecordImageReads
import IGBlueprint.Lib.N4_1AmbientCompletedLaunchMean
import IGBlueprint.Lib.N4_1ProtectedCenteredMean
import IGBlueprint.Lib.N4_1TerminalRemoteForce
import IGBlueprint.Lib.N4_1AmbientRecordForceBounds
import IGBlueprint.Lib.N4_1PrefixWordPath
import IGBlueprint.Geometry
import Mathlib.Topology.MetricSpace.Thickening
import IGBlueprint.Lib.N4_1AmbientFlowMeasurable
import IGBlueprint.Lib.N4_1PassiveAnchorRead
import IGBlueprint.Lib.N61_1S
import IGBlueprint.Lib.N4_1AmbientReferenceActiveDilation
import IGBlueprint.Lib.N4_1ActiveStageMean
import IGBlueprint.Lib.N4_1AmbientNormalizedActive
import IGBlueprint.Lib.N4_1CanonicalForceBounds
import IGBlueprint.Lib.N4_1AmbientReferenceDilationRecord
import IGBlueprint.Lib.N4_1AmbientInitialLift
import IGBlueprint.Lib.N4_1AmbientTestPush
import IGBlueprint.Lib.N4_1ProtectedChartInitial
import IGBlueprint.Lib.N4_1RecordControlVector
import IGBlueprint.Lib.N4_1PhysicalReferenceRead
import IGBlueprint.Lib.N4_1CommonReferenceLift
import IGBlueprint.Lib.N61_1B
import IGBlueprint.Lib.N4_1CommonReferenceLaw
import IGBlueprint.Lib.N4_1OuterScaleRead


set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex QuantumZipper InteractingSLE IGBlueprint Classical
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N4_1Cut

/-- Restore the force coordinates of the generated record from the
actual recorded driver and the original force labels. -/
def recordForceStage (w : Word) (a : Stage) : Stage :=
  ⟨⟨a.W,fun side i =>
    match side with
    | .left => if h : i<w.left.length then recordLeft (w.xL ⟨i,h⟩) a.W else fun _=>0
    | .right => if h : i<w.right.length then recordRight (w.xR ⟨i,h⟩) a.W else fun _=>0,
    a.life⟩,a.η⟩

@[simp] theorem recordForceStage_W (w : Word) (a : Stage) : (recordForceStage w a).W=a.W := rfl
@[simp] theorem recordForceStage_life (w : Word) (a : Stage) : (recordForceStage w a).life=a.life := rfl
@[simp] theorem recordForceStage_eta (w : Word) (a : Stage) : (recordForceStage w a).η=a.η := rfl

theorem recordForceStage_left (w : Word) (a : Stage) (i : Fin w.left.length) :
    (recordForceStage w a).toDrive.left w i=recordLeft (w.xL i) a.W := by
  unfold recordForceStage Drive.left
  simp only [Stage.toDrive]
  rw [dif_pos i.isLt]

theorem recordForceStage_right (w : Word) (a : Stage) (i : Fin w.right.length) :
    (recordForceStage w a).toDrive.right w i=recordRight (w.xR i) a.W := by
  unfold recordForceStage Drive.right
  simp only [Stage.toDrive]
  rw [dif_pos i.isLt]

theorem recordForceStage_generated {w : Word} {a : Stage} (ha : a.generated) :
    (recordForceStage w a).generated := ha

theorem recordForceStage_path (w : Word) (a : Stage) :
    (recordForceStage w a).path=a.path := path_congr rfl rfl

/-- The full original driver determines the force data at the
closed observation, including both endpoints and every merged mark. -/
theorem recordForceStage_actual_prefix {q : ℝ} {w : Word} {a b : Stage} {β : ℝ≥0 → ℝ}
    (hf : a.toDrive.frozen w)
    (hp : IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR a.W
      (fun i => a.toDrive.left w i) (fun i => a.toDrive.right w i) β a.life)
    {T : ℝ≥0} (hT : 0<T) (hTl : (T:ℝ≥0∞)≤a.life)
    (hWb : Continuous b.W) (he : EqOn b.W a.W (Icc 0 T)) :
    (∀ i, EqOn ((recordForceStage w b).toDrive.left w i) (a.toDrive.left w i) (Icc 0 T)) ∧
      (∀ i, EqOn ((recordForceStage w b).toDrive.right w i) (a.toDrive.right w i) (Icc 0 T)) := by
  obtain ⟨hL,hR⟩ := stopped_force_read hp hf.1 (fun i => hf.2.1 _ _) (fun i => hf.2.1 _ _) hT hTl hWb he
  exact ⟨fun i t ht => by rw [recordForceStage_left]; exact (hL i ht).symm,
    fun i t ht => by rw [recordForceStage_right]; exact (hR i ht).symm⟩
end IGBlueprint.Lib.N4_1
end

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex QuantumZipper InteractingSLE IGBlueprint
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N4_1Cut N2_2Integrand N21_1Pair

/-- The closed primitive, collision and continuity data of a force
coordinate can be checked by countably many evaluations. -/
theorem closedForce_iff_countable {W V : ℝ → ℝ} {T : ℝ≥0} (hV : Continuous V) :
    ClosedForce W V T ↔
      IntervalIntegrable (fun u => 2/(V u-W u)) volume 0 T ∧
      (∀ r : ℚ, V (min (T:ℝ) (max 0 (r:ℝ))) =
        V 0+∫ u in (0:ℝ)..min (T:ℝ) (max 0 (r:ℝ)),2/(V u-W u)) ∧
      volume {t : ℝ | t∈Ioo 0 (T:ℝ) ∧ W t=V t}=0 := by
  let C := fun r : ℝ => min (T:ℝ) (max 0 r)
  have hC : Continuous C := continuous_const.min (continuous_const.max continuous_id)
  have hCI : MapsTo C univ (Icc 0 (T:ℝ)) :=
    fun r _ => ⟨le_min T.coe_nonneg (le_max_left _ _),min_le_left _ _⟩
  constructor
  · intro h
    refine ⟨h.integral,fun r => h.eq _ (hCI (mem_univ (r:ℝ))),?_⟩
    have h' : ∀ᵐ t : ℝ, ¬(t∈Ioo 0 (T:ℝ) ∧ W t=V t) := by
      filter_upwards [h.ode] with t ht
      rintro ⟨hti,he⟩
      exact (ht hti).1 he
    simpa only [not_not] using (ae_iff.1 h')
  · rintro ⟨hi,heq,hn⟩
    have hp := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
    rw [uIcc_of_le T.coe_nonneg] at hp
    have hpc : Continuous (fun t => V 0+∫ u in (0:ℝ)..C t,2/(V u-W u)) :=
      continuous_const.add (hp.comp_continuous hC (fun r => hCI (mem_univ r)))
    have hc := (hV.comp hC)
    have hEq : ∀ t∈Icc 0 (T:ℝ), V t=V 0+∫ u in (0:ℝ)..t,2/(V u-W u) := by
      intro t ht
      have h := Rat.denseRange_cast.induction_on (p:=fun r : ℝ =>
        V (C r)=V 0+∫ u in (0:ℝ)..C r,2/(V u-W u)) t (isClosed_eq hc hpc) heq
      simpa only [C,max_eq_right ht.1,min_eq_right ht.2] using h
    have hc₀ : AbsolutelyContinuousOnInterval (fun _ : ℝ => V 0) 0 T :=
      (show ContDiffOn ℝ 1 (fun _ : ℝ => V 0) (uIcc 0 (T:ℝ)) from contDiffOn_const).absolutelyContinuousOnInterval
    have hac : AbsolutelyContinuousOnInterval V 0 T := by
      apply (hc₀.add (hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)).congr
      rw [uIcc_of_le T.coe_nonneg]
      exact fun t ht => (hEq t ht).symm
    have hn' : ∀ᵐ t : ℝ, t∈Ioo 0 (T:ℝ) → W t≠V t := by
      have h : ∀ᵐ t : ℝ, ¬(t∈Ioo 0 (T:ℝ) ∧ W t=V t) := ae_iff.2 (by simpa only [not_not] using hn)
      filter_upwards [h] with t ht hti he
      exact ht ⟨hti,he⟩
    refine ⟨hi,hEq,hac,?_⟩
    filter_upwards [hi.ae_hasDerivAt_integral,hn'] with t ht hnt hti
    have hmem : t∈uIcc (0:ℝ) T := by rw [uIcc_of_le T.coe_nonneg]; exact Ioo_subset_Icc_self hti
    have hh := (ht hmem 0 left_mem_uIcc).const_add (V 0)
    refine ⟨hnt hti,hh.congr_of_eventuallyEq ?_⟩
    filter_upwards [Ioo_mem_nhds hti.1 hti.2] with u hu
    exact hEq u (Ioo_subset_Icc_self hu)

/-- Measurability of the full closed-force certificate for a family
with continuous force paths and jointly Borel driver and force reads. -/
theorem measurableSet_closedForce {Y : Type} [MeasurableSpace Y] {W V : Y → ℝ → ℝ}
    {T : Y → ℝ≥0} (hT : Measurable T)
    (hW : Measurable (fun p : Y × ℝ => W p.1 p.2))
    (hV : Measurable (fun p : Y × ℝ => V p.1 p.2)) (hVc : ∀ d, Continuous (V d)) :
    MeasurableSet {d | ClosedForce (W d) (V d) (T d)} := by
  let f := fun d u => 2/(V d u-W d u)
  have hf : Measurable (fun p : Y × ℝ => f p.1 p.2) := measurable_const.div (hV.sub hW)
  have he (r : ℚ) : MeasurableSet {d | V d (min (T d:ℝ) (max 0 (r:ℝ)))=
      V d 0+∫ u in (0:ℝ)..min (T d:ℝ) (max 0 (r:ℝ)),f d u} := by
    let s := fun d => min (T d) (Real.toNNReal (max 0 (r:ℝ)))
    have hs : Measurable s := hT.min measurable_const
    have hse (d : Y) : (s d:ℝ)=min (T d:ℝ) (max 0 (r:ℝ)) := by
      rw [NNReal.coe_min,Real.coe_toNNReal _ (le_max_left _ _)]
    have hsm : Measurable (fun d => (s d:ℝ)) := NNReal.continuous_coe.measurable.comp hs
    have h := measurableSet_eq_fun (hV.comp (measurable_id.prodMk hsm))
      ((hV.comp (measurable_id.prodMk (measurable_const (a:=(0:ℝ))))).add (measurable_intervalIntegral_at hf hs))
    convert h using 1
    ext d
    simp only [mem_setOf_eq,Function.comp_apply,Pi.add_apply,id_eq,hse]
  let C : Set (Y × ℝ) := {p | p.2∈Ioo 0 (T p.1:ℝ) ∧ W p.1 p.2=V p.1 p.2}
  have hC : MeasurableSet C :=
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (NNReal.continuous_coe.measurable.comp (hT.comp measurable_fst)))).inter
      (measurableSet_eq_fun hW hV)
  have hn : MeasurableSet {d | volume {t : ℝ | t∈Ioo 0 (T d:ℝ) ∧ W d t=V d t}=0} :=
    measurableSet_eq_fun (measurable_measure_prodMk_left (ν:=volume) hC) measurable_const
  have hI := measurableSet_setOfPred.2 (measurable_intervalIntegrable_at hf hT)
  have hAll : MeasurableSet {d | ∀ r : ℚ, V d (min (T d:ℝ) (max 0 (r:ℝ)))=
      V d 0+∫ u in (0:ℝ)..min (T d:ℝ) (max 0 (r:ℝ)),f d u} := by
    rw [setOf_forall]
    exact MeasurableSet.iInter he
  convert hI.inter (hAll.inter hn) using 1
  ext d
  exact closedForce_iff_countable (hVc d)



/-- A jointly continuous family of paths on the nonnegative axis has a
Borel closed-force certificate after extension by zero time. -/
theorem record_closed_measurable_aux {Y : Type} [MeasurableSpace Y]
    {W V : Y → ℝ≥0 → ℝ} {T : Y → ℝ≥0} (hT : Measurable T)
    (hW : ∀ t,Measurable (fun d => W d t)) (hWc : ∀ d,Continuous (W d))
    (hV : ∀ t,Measurable (fun d => V d t)) (hVc : ∀ d,Continuous (V d)) :
    MeasurableSet {d | ClosedForce (fun u : ℝ => W d u.toNNReal)
      (fun u => V d u.toNNReal) (T d)} := by
  have hjW : Measurable (fun p : Y × ℝ => W p.1 p.2.toNNReal) :=
    (measurable_uncurry_of_continuous_of_measurable hWc hW).comp
      ((continuous_real_toNNReal.measurable.comp measurable_snd).prodMk measurable_fst)
  have hjV : Measurable (fun p : Y × ℝ => V p.1 p.2.toNNReal) :=
    (measurable_uncurry_of_continuous_of_measurable hVc hV).comp
      ((continuous_real_toNNReal.measurable.comp measurable_snd).prodMk measurable_fst)
  exact measurableSet_closedForce (W:=fun d u=>W d u.toNNReal) (V:=fun d u=>V d u.toNNReal)
    hT hjW hjV (fun d => (hVc d).comp continuous_real_toNNReal)

set_option maxHeartbeats 2500000 in
/-- The closed force conditions of a canonical record stage are
Borel and depend only on the continuous driver and finite capacity. -/
theorem record_force_closed_measurable {Y : Type} [MeasurableSpace Y] (w : Word)
    {W : Y → ℝ≥0 → ℝ} {T : Y → ℝ≥0}
    (hT : Measurable T) (hW : ∀ t,Measurable (fun d => W d t)) (hWc : ∀ d,Continuous (W d)) :
    MeasurableSet {d | (∀ i, ClosedForce (fun u : ℝ => W d u.toNNReal)
      (fun u => recordLeft (w.xL i) (W d) u.toNNReal) (T d)) ∧
      (∀ i, ClosedForce (fun u : ℝ => W d u.toNNReal)
      (fun u => recordRight (w.xR i) (W d) u.toNNReal) (T d))} := by
  have hWa : Adapted (⊤ : Filtration ℝ≥0 ‹MeasurableSpace Y›) (fun t d => W d t) := hW
  have hl (i : Fin w.left.length) :
      MeasurableSet {d | ClosedForce (fun u : ℝ => W d u.toNNReal)
        (fun u => recordLeft (w.xL i) (W d) u.toNNReal) (T d)} :=
    record_closed_measurable_aux (W:=W) (V:=fun d => recordLeft (w.xL i) (W d)) hT hW hWc
      (adapted_recordLeft hWa hWc (w.xL i)) (fun d => recordLeft_continuous (hWc d) _)
  have hr (i : Fin w.right.length) :
      MeasurableSet {d | ClosedForce (fun u : ℝ => W d u.toNNReal)
        (fun u => recordRight (w.xR i) (W d) u.toNNReal) (T d)} :=
    record_closed_measurable_aux (W:=W) (V:=fun d => recordRight (w.xR i) (W d)) hT hW hWc
      (adapted_recordRight hWa hWc (w.xR i)) (fun d => recordRight_continuous (hWc d) _)
  have h := (MeasurableSet.iInter hl).inter (MeasurableSet.iInter hr)
  simpa only [← Set.ofPred_forall, ← Set.ofPred_and] using h

end IGBlueprint.Lib.N4_1
end

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex QuantumZipper InteractingSLE IGBlueprint
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N4_1Cut N2_2Integrand N21_1Pair

/-- The actual original signed path gives the closed force
certificates of its canonical stopped driver. -/
theorem record_force_closed_of_actual {q : ℝ} {w : Word} {a : Stage} {β : ℝ≥0 → ℝ}
    (hf : a.toDrive.frozen w)
    (hp : IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR a.W
      (fun i => a.toDrive.left w i) (fun i => a.toDrive.right w i) β a.life)
    {T : ℝ≥0} (hT : 0<T) (hTl : (T:ℝ≥0∞)≤a.life) {W : ℝ≥0 → ℝ}
    (hW : Continuous W) (he : EqOn W a.W (Icc 0 T)) :
    (∀ i, ClosedForce (fun u : ℝ => W u.toNNReal) (fun u => recordLeft (w.xL i) W u.toNNReal) T) ∧
    (∀ i, ClosedForce (fun u : ℝ => W u.toNNReal) (fun u => recordRight (w.xR i) W u.toNNReal) T) :=
  record_closed_forces hp hf.1 (fun i => hf.2.1 _ _) (fun i => hf.2.1 _ _) hT hTl hW he


set_option maxHeartbeats 1200000 in
/-- The full-measure geometric and force certificates transfer to the
physical marginal by their measurable record descriptions. -/
theorem launch_record_stage_ae {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N) {q : ℝ}
    {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {σ : Ω → ℝ≥0∞} {Z : Ω → Curve}
    (hZ : Measurable Z) {G : Set Curve} {R : Curve → Stage}
    (hG : MeasurableSet G) (hRm : Measurable R)
    (hRc : ∀ d, Continuous (R d).W ∧ Continuous (R d).η)
    (hRg : ∀ d∈G, (R d).generated ∧ (R d).W 0=0 ∧ 0<(R d).life ∧ (R d).life≠⊤ ∧
      (R d).path=launchRecordMap N A d ∧ ∀ t : ℝ≥0, (R d).η t∈launchClosedCap N A)
    (hRead : ∀ (a : Stage) (d : Curve), a.generated → Continuous a.W → a.W 0=0 →
      0<a.life → a.life≠⊤ → (∀ t : ℝ≥0, a.life≤t → a.W t=a.W a.life.toNNReal) →
      a.path=launchRecordMap N A d → a.path.trace⊆pt '' launchClosedCap N A →
      d∈G ∧ (R d).life=a.life ∧ (R d).W=a.W ∧ (R d).η=a.η)
    (hgeom : ∀ᵐ ω ∂P, (X ω).generated ∧ (X ω).toDrive.frozen A.word ∧
      0<σ ω ∧ σ ω≠⊤ ∧ σ ω≤(X ω).life ∧ Z ω=A.segment N (X ω).path ∧
      (∀ t<(σ ω).toNNReal,pt ((X ω).η t)∉A.embed '' N.inner.edge.trace) ∧
      (σ ω=(X ω).life ∨ pt ((X ω).η (σ ω).toNNReal)∈A.embed '' N.inner.edge.trace))
    (hpath : ∀ᵐ ω ∂P, IsIntegratedSLEPath q A.word.xL A.word.xR A.word.ρL A.word.ρR (X ω).W
      (fun i => (X ω).toDrive.left A.word i) (fun i => (X ω).toDrive.right A.word i) (B · ω) (X ω).life) :
    (∀ᵐ d ∂P.map Z, let a := recordForceStage A.word (R d); let T := a.life.toNNReal
        a.generated ∧ a.W 0=0 ∧ 0<T ∧ a.life=(T:ℝ≥0∞) ∧
        a.path=launchRecordMap N A d ∧ (∀ u,a.η u∈launchClosedCap N A) ∧
        (∀ i, ClosedForce (fun u : ℝ => a.W u.toNNReal) (fun u => a.toDrive.left A.word i u.toNNReal) T) ∧
        (∀ i, ClosedForce (fun u : ℝ => a.W u.toNNReal) (fun u => a.toDrive.right A.word i u.toNNReal) T)) ∧
      (∀ᵐ ω ∂P, let a := R (Z ω); let b := actualStoppedStage (X ω) (σ ω).toNNReal
        a.W=b.W ∧ a.life=b.life ∧ a.η=b.η) := by
  let W : Curve → ℝ≥0 → ℝ := fun d => (R d).W
  let T : Curve → ℝ≥0 := fun d => (R d).life.toNNReal
  let Gf := {d | (∀ i, ClosedForce (fun u : ℝ => W d u.toNNReal)
      (fun u => recordLeft (A.word.xL i) (W d) u.toNNReal) (T d)) ∧
    (∀ i, ClosedForce (fun u : ℝ => W d u.toNNReal)
      (fun u => recordRight (A.word.xR i) (W d) u.toNNReal) (T d))}
  have hTm : Measurable T := ENNReal.measurable_toNNReal.comp (PathMeasurable.measurable_life.comp hRm)
  have hWm (t : ℝ≥0) : Measurable (fun d => W d t) := (N4_1Stage.measurable_W_at t).comp hRm
  have hWc (d : Curve) : Continuous (W d) := (hRc d).1
  have hGf : MeasurableSet Gf := record_force_closed_measurable A.word hTm hWm hWc
  have hAll : ∀ᵐ ω ∂P, let a := R (Z ω); let b := actualStoppedStage (X ω) (σ ω).toNNReal
      Z ω∈G∩Gf ∧ a.W=b.W ∧ a.life=b.life ∧ a.η=b.η := by
    filter_upwards [hgeom,hpath] with ω h hp
    obtain ⟨hg,hf,hpos,hfin,hle,hZ',hbefore,hterm⟩ := h
    let t := (σ ω).toNNReal
    have ht : 0<t := ENNReal.toNNReal_pos hpos.ne' hfin
    have he : (t:ℝ≥0∞)=σ ω := ENNReal.coe_toNNReal hfin
    have hTl : (t:ℝ≥0∞)≤(X ω).life := he.symm ▸ hle
    have hterminal : (t:ℝ≥0∞)=(X ω).life ∨ pt ((X ω).η t)∈A.embed '' N.inner.edge.trace := he.symm ▸ hterm
    let b := actualStoppedStage (X ω) t
    obtain ⟨hbg,hbp,hbt,_⟩ := actual_launch_record_stage hN hA hg hf.1 ht hTl hbefore hterminal
    have hbc : Continuous b.W := hf.1.comp (continuous_const.min continuous_id)
    have hb0 : b.W 0=0 := by simpa [b] using hp.1
    have hbfr (u : ℝ≥0) (hu : b.life≤u) : b.W u=b.W b.life.toNNReal := by
      have hu' : t≤u := ENNReal.coe_le_coe.1 hu
      simp [b,min_eq_left hu']
    have hbp' : b.path=launchRecordMap N A (Z ω) := hZ'.symm ▸ hbp
    obtain ⟨hd,hbl,hbw,hbη⟩ := hRead b (Z ω) hbg hbc hb0 (ENNReal.coe_pos.2 ht)
      ENNReal.coe_ne_top hbfr hbp' hbt
    have hbl' : (R (Z ω)).life=t := hbl
    have hprefix : EqOn (W (Z ω)) (X ω).W (Icc 0 t) := by
      intro u hu
      change (R (Z ω)).W u=(X ω).W u
      rw [hbw]
      exact congrArg (X ω).W (min_eq_right hu.2)
    have hforce := record_force_closed_of_actual hf hp ht hTl (hWc (Z ω)) hprefix
    have hdf : Z ω∈Gf := by
      have heT : T (Z ω)=t := by unfold T; rw [hbl',ENNReal.toNNReal_coe]
      change (∀ i, ClosedForce (fun u : ℝ => W (Z ω) u.toNNReal)
        (fun u => recordLeft (A.word.xL i) (W (Z ω)) u.toNNReal) (T (Z ω))) ∧ _
      rw [heT]
      exact hforce
    exact ⟨⟨hd,hdf⟩,hbw,hbl,hbη⟩
  have hGood : ∀ᵐ d ∂P.map Z,d∈G∩Gf :=
    (ae_map_iff hZ.aemeasurable (hG.inter hGf)).2 (hAll.mono fun _ h => h.1)
  refine ⟨?_,hAll.mono fun _ h=>h.2⟩
  filter_upwards [hGood] with d hd
  obtain ⟨hg,hW0,hpos,hfin,hp,hη⟩ := hRg d hd.1
  have ht : 0<(R d).life.toNNReal := ENNReal.toNNReal_pos hpos.ne' hfin
  have he : (R d).life=(((R d).life.toNNReal:ℝ≥0):ℝ≥0∞) := (ENNReal.coe_toNNReal hfin).symm
  refine ⟨recordForceStage_generated hg,hW0,ht,he,?_,hη,?_,?_⟩
  · rw [recordForceStage_path]; exact hp
  · intro i
    rw [recordForceStage_left]
    exact hd.2.1 i
  · intro i
    rw [recordForceStage_right]
    exact hd.2.2 i

end IGBlueprint.Lib.N4_1
end


set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex Metric LQGMetric QuantumZipper IGBlueprint Classical
open scoped ENNReal NNReal
namespace IGBlueprint.Lib.N4_1
open N14_1 N4_5O QuantumZipper.K3 InteractingSLE.LocalSets

private theorem compact_ballsU (S : Finset (ℚ × ℚ × ℚ)) : IsCompact (closure (ballsU S)) := by
  let K := ⋃ b ∈ S, closedBall (ctr b) (b.2.2:ℝ)
  have hK : IsCompact K := S.isCompact_biUnion (fun b _ => isCompact_closedBall _ _)
  have hsub : ballsU S⊆K := fun z hz => by
    obtain ⟨b,hb,hz⟩ := mem_iUnion₂.1 hz
    exact mem_iUnion₂.2 ⟨b,hb,ball_subset_closedBall hz⟩
  exact hK.of_isClosed_subset isClosed_closure (closure_minimal hsub hK.isClosed)

private theorem compact_ball_cover {C D : Set ℂ} (hC : IsCompact C) (hD : IsOpen D) (hCD : C⊆D) :
    ∃ S : Finset (ℚ × ℚ × ℚ),C⊆ballsU S ∧ closure (ballsU S)⊆D := by
  let ι := {b : ℚ × ℚ × ℚ // closedBall (ctr b) (b.2.2:ℝ)⊆D}
  have hcov : C⊆⋃ i : ι,ball (ctr i.1) (i.1.2.2:ℝ) := by
    intro z hz
    obtain ⟨b,_,hb,hzb⟩ := exists_rat_ball hD (hCD hz)
    exact mem_iUnion.2 ⟨⟨b,hb⟩,hzb⟩
  obtain ⟨T,hT⟩ := hC.elim_finite_subcover (fun i : ι => ball (ctr i.1) (i.1.2.2:ℝ)) (fun _=>isOpen_ball) hcov
  let S := T.map (Function.Embedding.subtype _)
  have hC' : C⊆ballsU S := by
    intro z hz
    obtain ⟨i,hi,hzi⟩ := mem_iUnion₂.1 (hT hz)
    exact mem_iUnion₂.2 ⟨i.1,Finset.mem_map_of_mem _ hi,hzi⟩
  let K := ⋃ b∈S,closedBall (ctr b) (b.2.2:ℝ)
  have hK : IsCompact K := S.isCompact_biUnion (fun b _ => isCompact_closedBall _ _)
  have hsub : ballsU S⊆K := fun z hz => by
    obtain ⟨b,hb,hzb⟩ := mem_iUnion₂.1 hz
    exact mem_iUnion₂.2 ⟨b,hb,ball_subset_closedBall hzb⟩
  have hKD : K⊆D := fun z hz => by
    obtain ⟨b,hb,hzb⟩ := mem_iUnion₂.1 hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.1 hb
    exact i.2 hzb
  exact ⟨S,hC',(closure_minimal hsub hK.isClosed).trans hKD⟩

/-- The countable rational-domain variances recover the covariance
on the entire random open complement of a finite trace. -/
def recordSelfCov (φ : HTest) (d : Curve) : ℝ :=
  (⨆ S : Finset (ℚ × ℚ × ℚ), if closure (ballsU S)⊆H ∧
    Disjoint d.trace (pt '' closure (ballsU S)) then ENNReal.ofReal (greenCov (ballsU S) φ φ) else 0).toReal

theorem measurable_recordSelfCov (φ : HTest) : Measurable (recordSelfCov φ) := by
  unfold recordSelfCov
  apply ENNReal.measurable_toReal.comp
  apply Measurable.iSup
  intro S
  by_cases hS : closure (ballsU S)⊆H
  · have hm := measurableSet_disjoint_trace ((compact_ballsU S).image continuous_pt)
    exact Measurable.ite (by simpa only [hS,true_and] using hm) measurable_const measurable_const
  · simp only [hS,false_and,if_false,measurable_const]

theorem recordSelfCov_read (φ : HTest) {d : Curve} {Γ : Set ℂ}
    (hΓ : IsCompact Γ) (he : d.trace=pt '' Γ) :
    recordSelfCov φ d=greenCov (H\Γ) φ φ := by
  let D := H\Γ
  have hDo : IsOpen D := QuantumZipper.isOpen_H.sdiff hΓ.isClosed
  have hDH : D⊆H := inter_subset_left
  let f (S : Finset (ℚ × ℚ × ℚ)) := if closure (ballsU S)⊆H ∧
      Disjoint d.trace (pt '' closure (ballsU S)) then ENNReal.ofReal (greenCov (ballsU S) φ φ) else 0
  let V := ⨆ S,f S
  have hcond (S : Finset (ℚ × ℚ × ℚ)) :
      (closure (ballsU S)⊆H ∧ Disjoint d.trace (pt '' closure (ballsU S))) ↔
      closure (ballsU S)⊆D := by
    rw [he]
    change (closure (ballsU S)⊆H ∧ Disjoint (OnePoint.some '' Γ) (OnePoint.some '' closure (ballsU S))) ↔ _
    rw [Set.disjoint_image_iff OnePoint.coe_injective]
    constructor
    · rintro ⟨hH,hdis⟩ z hz
      exact ⟨hH hz,fun hg => Set.disjoint_left.1 hdis hg hz⟩
    · intro h
      exact ⟨h.trans hDH,Set.disjoint_left.2 (fun z hz hz' => (h hz').2 hz)⟩
  have hUo (S : Finset (ℚ × ℚ × ℚ)) : IsOpen (ballsU S) := isOpen_biUnion fun _ _=>isOpen_ball
  have hvar : 0≤greenCov D φ φ := InteractingSLE.LocalSets.zeroGFFTestCov_self_nonneg hDo hDH φ
  have hle : V≤ENNReal.ofReal (greenCov D φ φ) := by
    apply iSup_le
    intro S
    by_cases hS : closure (ballsU S)⊆D
    · have hsub := subset_closure.trans hS
      have h : greenCov (ballsU S) φ φ≤greenCov D φ φ :=
        cov_le_of (hUo S) (hsub.trans hDH) φ hvar
          (fun u hu hE => sup_le_cov hDo hDH φ ⟨hu.1,hu.2.1,hu.2.2.trans hsub⟩ hE)
      simpa only [f,if_pos ((hcond S).2 hS)] using ENNReal.ofReal_le_ofReal h
    · simp only [f,if_neg (fun h => hS ((hcond S).1 h)),zero_le]
  have hfin : V≠⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hge : greenCov D φ φ≤V.toReal := by
    apply cov_le_of hDo hDH φ ENNReal.toReal_nonneg
    intro u hu hE
    obtain ⟨S,hsub,hS⟩ := compact_ball_cover hu.2.1 hDo hu.2.2
    have hu' : u∈zeroSpace (ballsU S) := ⟨hu.1,hu.2.1,hsub⟩
    have hU := sup_le_cov (hUo S) (subset_closure.trans (hS.trans hDH)) φ hu' hE
    have hF : ENNReal.ofReal (greenCov (ballsU S) φ φ)≤V := by
      rw [←show f S= _ from if_pos ((hcond S).2 hS)]
      exact le_iSup f S
    have hnonneg : 0≤greenCov (ballsU S) φ φ :=
      InteractingSLE.LocalSets.zeroGFFTestCov_self_nonneg (hUo S) (subset_closure.trans (hS.trans hDH)) φ
    exact hU.trans (by simpa only [ENNReal.toReal_ofReal hnonneg] using ENNReal.toReal_mono hfin hF)
  have hle' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal hvar] at hle'
  exact le_antisymm hle' hge


/-- The Borel covariance read for any two original half-plane tests,
obtained by polarization of the countable self-variance reads. -/
def recordCov (φ ψ : HTest) (d : Curve) : ℝ :=
  (recordSelfCov (φ+ψ) d-recordSelfCov φ d-recordSelfCov ψ d)/2

theorem measurable_recordCov (φ ψ : HTest) : Measurable (recordCov φ ψ) := by
  exact (((measurable_recordSelfCov (φ+ψ)).sub (measurable_recordSelfCov φ)).sub
    (measurable_recordSelfCov ψ)).div_const 2

theorem recordCov_read (φ ψ : HTest) {d : Curve} {Γ : Set ℂ}
    (hΓ : IsCompact Γ) (he : d.trace=pt '' Γ) :
    recordCov φ ψ d=greenCov (H\Γ) φ ψ := by
  let D := H\Γ
  have hDo : IsOpen D := QuantumZipper.isOpen_H.sdiff hΓ.isClosed
  have hDH : D⊆H := inter_subset_left
  unfold recordCov
  rw [recordSelfCov_read _ hΓ he,recordSelfCov_read _ hΓ he,recordSelfCov_read _ hΓ he]
  change (QuantumZipper.zeroGFFTestCov D (⇑(φ+ψ : HTest)) (⇑(φ+ψ : HTest))-
    QuantumZipper.zeroGFFTestCov D φ φ-QuantumZipper.zeroGFFTestCov D ψ ψ)/2=QuantumZipper.zeroGFFTestCov D φ ψ
  rw [InteractingSLE.LocalExt.zeroGFFTestCov_add_left hDo hDH (φ+ψ) φ ψ,
    InteractingSLE.LocalExt.zeroGFFTestCov_add_right hDo hDH φ φ ψ,
    InteractingSLE.LocalExt.zeroGFFTestCov_add_right hDo hDH ψ φ ψ,
    InteractingSLE.LocalExt.zeroGFFTestCov_comm hDo hDH ψ φ]
  ring

theorem record_stage_cov_read {a : Stage} (hg : a.generated) {T : ℝ≥0} (hT : 0<T) (hl : a.life=T)
    (φ ψ : HTest) :
    recordCov φ ψ a.path=greenCov (H\(a.η '' Icc 0 T)) φ ψ := by
  have hc : IsCompact (a.η '' Icc 0 T) :=
    isCompact_Icc.image_of_continuousOn (hg.1.2.1.mono (fun _ ht => hl.symm ▸ ENNReal.coe_le_coe.2 ht.2))
  exact recordCov_read φ ψ hc (finite_stage_trace hg hT hl)

/-- Transfer the actual conditional covariance identity to a Borel
physical-record equality, without any assumption on the underlying
sample space beyond measurability of the record. -/
theorem launch_record_covariance_ae {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {X : Ω → Stage} {σ : Ω → ℝ≥0∞} {Z : Ω → Curve}
    (hZ : Measurable Z)
    (hgeom : ∀ᵐ ω ∂P, (X ω).generated ∧ Continuous (X ω).W ∧
      0<σ ω ∧ σ ω≠⊤ ∧ σ ω≤(X ω).life ∧ Z ω=A.segment N (X ω).path ∧
      (∀ t<(σ ω).toNNReal,pt ((X ω).η t)∉A.embed '' N.inner.edge.trace) ∧
      (σ ω=(X ω).life ∨ pt ((X ω).η (σ ω).toNNReal)∈A.embed '' N.inner.edge.trace))
    (φ ψ : HTest) {C : Curve → ℝ} (hC : Measurable C)
    (hcov : ∀ᵐ ω ∂P, C (Z ω)=greenCov (H\(H∩(X ω).track (σ ω).toNNReal)) φ ψ) :
    ∀ᵐ d ∂P.map Z, C d=recordCov φ ψ (launchRecordMap N A d) := by
  apply (ae_map_iff hZ.aemeasurable (measurableSet_eq_fun hC
    ((measurable_recordCov φ ψ).comp (measurable_launchRecordMap hA)))).2
  filter_upwards [hgeom,hcov] with ω h hcov
  obtain ⟨hg,hW,hpos,hfin,hle,hZ',hbefore,hterm⟩ := h
  let T := (σ ω).toNNReal
  have ht : 0<T := ENNReal.toNNReal_pos hpos.ne' hfin
  have he : (T:ℝ≥0∞)=σ ω := ENNReal.coe_toNNReal hfin
  have hTl : (T:ℝ≥0∞)≤(X ω).life := he.symm ▸ hle
  have hterminal : (T:ℝ≥0∞)=(X ω).life ∨ pt ((X ω).η T)∈A.embed '' N.inner.edge.trace := he.symm ▸ hterm
  let a := actualStoppedStage (X ω) T
  obtain ⟨ha,hap,_,_⟩ := actual_launch_record_stage hN hA hg hW ht hTl hbefore hterminal
  have hCov := record_stage_cov_read ha ht (show a.life=T from rfl) φ ψ
  rw [hap,←hZ'] at hCov
  have htrack : a.η '' Icc 0 T=(X ω).track T := by
    unfold Stage.track
    refine image_congr ?_
    intro t ht
    change (X ω).η (min T t)=(X ω).η t
    rw [min_eq_right ht.2]
  rw [htrack] at hCov
  change C (Z ω)=recordCov φ ψ (launchRecordMap N A (Z ω))
  rw [hcov, hCov,show H\(H∩(X ω).track T)=H\(X ω).track T by ext z; simp]

end IGBlueprint.Lib.N4_1
end


set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex QuantumZipper InteractingSLE IGBlueprint ConformalImage
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1

/-- The physical record's measurable generated stage reader also
supplies its exact normalized capacity and whole stopped driver. -/
theorem protected_record_driver_read {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {R : Curve → Stage}
    (hRead : ∀ (a : Stage) (d : Curve), a.generated → Continuous a.W → a.W 0=0 →
      0<a.life → a.life≠⊤ → (∀ t : ℝ≥0, a.life≤t → a.W t=a.W a.life.toNNReal) →
      a.path=launchRecordMap N A d → a.path.trace⊆pt '' launchClosedCap N A →
      (R d).life=a.life ∧ (R d).W=a.W ∧ (R d).η=a.η) :
    ∀ (a : Stage) (s : ℝ≥0), a.generated → Continuous a.W → a.W 0=0 → 0<s →
      (s:ℝ≥0∞)≤a.life → (∀ t<s,pt (a.η t)∉A.embed '' N.inner.edge.trace) →
      ((s:ℝ≥0∞)=a.life ∨ pt (a.η s)∈A.embed '' N.inner.edge.trace) →
      (let d := A.segment N a.path; ((R d).life,(R d).W))=((s:ℝ≥0∞),fun t=>a.W (min s t)) := by
  intro a s hg hW h0 hs hsl hb he
  let b := actualStoppedStage a s
  let d := A.segment N a.path
  obtain ⟨hbg,hbp,hbt,_⟩ := actual_launch_record_stage hN hA hg hW hs hsl hb he
  have hbc : Continuous b.W := hW.comp (continuous_const.min continuous_id)
  have hb0 : b.W 0=0 := by simpa [b] using h0
  have hbfr (t : ℝ≥0) (ht : b.life≤t) : b.W t=b.W b.life.toNNReal := by
    have ht' : s≤t := ENNReal.coe_le_coe.1 ht
    simp [b,min_eq_left ht']
  obtain ⟨hl,hw,_⟩ := hRead b d hbg hbc hb0 (ENNReal.coe_pos.2 hs)
    ENNReal.coe_ne_top hbfr hbp hbt
  exact Prod.ext hl hw

end IGBlueprint.Lib.N4_1
end


set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex QuantumZipper InteractingSLE IGBlueprint Classical
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N4_1Cut

/-- The canonical force read has ordered coordinates, including
coincident marks, for every finite time of any continuous driver. -/
theorem recordForceStage_ordered {w : Word} {a : Stage} (hw : w.ordered)
    (hW : Continuous a.W) (T : ℝ≥0) :
    let b := recordForceStage w a
    (b.reword w T).ordered ∧
      (∀ i,b.toDrive.left w i T≤b.W T) ∧
      (∀ i,b.W T≤b.toDrive.right w i T) := by
  intro b
  let W := Ito.rpath a.W
  have hWc : Continuous W := hW.comp continuous_real_toNNReal
  have hLa : Antitone (fun i => b.toDrive.left w i T) := by
    intro i j hij
    change (recordForceStage w a).toDrive.left w j T≤(recordForceStage w a).toDrive.left w i T
    rw [recordForceStage_left,recordForceStage_left]
    unfold recordLeft
    exact neg_le_neg (MartChar.RealFlow.rightImg_mono_index hWc.neg T.coe_nonneg
      (neg_le_neg (hw.1 hij)))
  have hRa : Monotone (fun i => b.toDrive.right w i T) := by
    intro i j hij
    change (recordForceStage w a).toDrive.right w i T≤(recordForceStage w a).toDrive.right w j T
    rw [recordForceStage_right,recordForceStage_right]
    unfold recordRight
    exact MartChar.RealFlow.rightImg_mono_index hWc T.coe_nonneg (hw.2.2.1 hij)
  have hL (i : Fin w.left.length) : b.toDrive.left w i T≤b.W T := by
    rw [recordForceStage_left,recordForceStage_W]
    unfold recordLeft
    have h := MartChar.RealFlow.le_rightImg hWc.neg (-w.xL i) T.coe_nonneg
    change -W T≤_ at h
    have ht : W T=a.W T := by simp [W,Ito.rpath]
    rw [ht] at h
    exact neg_le.mp h
  have hR (i : Fin w.right.length) : b.W T≤b.toDrive.right w i T := by
    rw [recordForceStage_right,recordForceStage_W]
    unfold recordRight
    simpa only [W,Ito.rpath,Real.toNNReal_coe] using (MartChar.RealFlow.le_rightImg hWc (w.xR i) T.coe_nonneg)
  refine ⟨⟨?_,?_,?_,?_⟩,hL,hR⟩
  · intro i j hij
    simp_rw [N15_1M.xL_rw]
    exact sub_le_sub_right (hLa (show Fin.cast N15_1M.length_left_rw i≤Fin.cast N15_1M.length_left_rw j from hij)) _
  · intro i
    rw [N15_1M.xL_rw]
    exact sub_nonpos.2 (hL _)
  · intro i j hij
    simp_rw [N15_1M.xR_rw]
    exact sub_le_sub_right (hRa (show Fin.cast N15_1M.length_right_rw i≤Fin.cast N15_1M.length_right_rw j from hij)) _
  · intro i
    rw [N15_1M.xR_rw]
    exact sub_nonneg.2 (hR _)

/-- On the active physical set the original Borel mean read is
exactly the canonical original record's restarted harmonic mean. -/
theorem record_stage_active_mean {Y : Type} [MeasurableSpace Y] (q : ℝ) {w : Word} (hw : w.ordered)
    {a : Stage} (haw : Continuous a.W) {R : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)} (d : Y)
    (hread : R d=(a.life,a.W)) {z : ℂ}
    (hz : z∈H\fwdHull (fun r : ℝ => a.W r.toNNReal) a.life.toNNReal) :
    ambientReferenceActiveMean q w R d z=
      ((recordForceStage w a).reword w a.life.toNNReal).mean q (fwdMap (fun r : ℝ => a.W r.toNNReal) a.life.toNNReal z)-
      chi q*(logDerivFwd (fun r : ℝ => a.W r.toNNReal) a.life.toNNReal z).im := by
  obtain ⟨hord,hL,hR⟩ := recordForceStage_ordered hw haw a.life.toNNReal
  let b := recordForceStage w a
  have h := active_stage_mean_read (q:=q) (w:=w)
    (W:=fun t (_ : Unit)=>a.W t) (VL:=fun i t (_ : Unit)=>recordLeft (w.xL i) a.W t)
    (VR:=fun i t (_ : Unit)=>recordRight (w.xR i) a.W t) (σ:=fun _=>a.life.toNNReal)
    () b haw rfl (fun i => congrFun (recordForceStage_left w a i).symm _) 
    (fun i => congrFun (recordForceStage_right w a i).symm _) hord hL hR hz
  unfold ambientReferenceActiveMean
  rw [hread]
  exact h

/-- A negative canonical Borel point correction is the actual
reconstructed-record discrepancy on the full physical outer cap. -/
theorem canonical_record_discrepancy_direct {Y : Type} [MeasurableSpace Y] {q : ℝ} {N : Nest} {A : Launch}
    (ha : A.valid N) {a : Stage} (haw : Continuous a.W) {v : Word}
    {R₁ R₂ : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)} (d : Y) (hread : R₁ d=(a.life,a.W))
    {J : Set ℂ} {ψ : ℂ → ℂ} {α : ℂ → ℝ} (hJ : MapsTo (localCoord A.embed) (points N.outer.inside) J) :
    let b := recordForceStage A.word a
    let R := ambientReferenceActiveMean q v R₂ d
    ∀ z∈points N.outer.inside,
      canonicalLaunchDiscrepancy q A b a.life.toNNReal R ψ α z =
      -ambientRecordPointTarget q A.word v R₁ R₂ J ψ α (d,localCoord A.embed z) := by
  intro b R z hz
  let f := localCoord A.embed
  let W := fun r : ℝ => a.W r.toNNReal
  let T := a.life.toNNReal
  have hzH : f z∈H := (embed_pt ha hz).2
  have hWc : Continuous (R₁ d).2 := by rw [hread]; exact haw
  have h := ambient_point_target_read (q:=q) (w:=A.word) (v:=v) (W:=fun t d => (R₁ d).2 t)
    (V:=fun t d => (R₂ d).2 t) (WL:=fun i t d => recordLeft (A.word.xL i) (R₁ d).2 t)
    (WR:=fun i t d => recordRight (A.word.xR i) (R₁ d).2 t)
    (VL:=fun i t d => recordLeft (v.xL i) (R₂ d).2 t)
    (VR:=fun i t d => recordRight (v.xR i) (R₂ d).2 t)
    (σ:=fun d => (R₁ d).1.toNNReal) (η:=fun d => (R₂ d).1.toNNReal)
    (ψ:=ψ) (a₀:=α) d hWc (hJ hz) hzH
  unfold ambientRecordPointTarget
  rw [h]
  by_cases hk : f z∈fwdHull W T
  · have hn : d∉{d' | f z∉fwdHull (Ito.rpath (fun t => (R₁ d').2 t)) (R₁ d').1.toNNReal} := by
      intro hx
      change f z∉fwdHull (Ito.rpath (fun t => (R₁ d).2 t)) (R₁ d).1.toNNReal at hx
      rw [hread] at hx
      exact hx hk
    rw [indicator_of_notMem hn,neg_zero]
    unfold canonicalLaunchDiscrepancy
    change (if f z∈fwdHull W T then 0 else _)=0
    rw [if_pos hk]
  · have hn : d∈{d' | f z∉fwdHull (Ito.rpath (fun t => (R₁ d').2 t)) (R₁ d').1.toNNReal} := by
      change f z∉fwdHull (Ito.rpath (fun t => (R₁ d).2 t)) (R₁ d).1.toNNReal
      rw [hread]
      exact hk
    rw [indicator_of_mem hn]
    change _=-(R (ψ (f z))-ambientReferenceActiveMean q A.word R₁ d (f z)-chi q*α (f z))
    rw [record_stage_active_mean q ha.1.1 haw d hread ⟨hzH,hk⟩]
    unfold canonicalLaunchDiscrepancy
    change (if f z∈fwdHull W T then 0 else _)=_
    rw [if_neg hk]
    unfold closedLaunchMean
    simp only [b, f, recordForceStage_W]
    ring
end IGBlueprint.Lib.N4_1
end


set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal ENNReal
open IGBlueprint InteractingSLE QuantumZipper SupercriticalConformalCovariance Zhan.Retarget ConformalImage
namespace IGBlueprint.Lib.N4_1
set_option maxHeartbeats 1500000 in
theorem paired_bank_zero_of_inner {N : Nest} {A B : Launch} (hn : N.valid) (ha : A.valid N) (hb : B.valid N)
    {L R x₀ : ℝ} (hx : x₀∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l≤L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x₀)
    (hlA : A.wall L<0) (hrA : 0<A.wall R) (hlB : B.wall L<0) (hrB : 0<B.wall R)
    {W₁ W₂ : ℝ → ℝ} (hW₁ : Continuous W₁) (hW₂ : Continuous W₂) (hW₁0 : W₁ 0=0) (hW₂0 : W₂ 0=0)
    {s t : ℝ≥0}
    (hK₁ : fwdHull W₁ s⊆launchClosedCap N A) (hK₂ : fwdHull W₂ t⊆launchClosedCap N B)
    (hfill : ∀ z∈closure (points N.outer.inside),
      localCoord A.embed z∈fwdHull W₁ s ↔ localCoord B.embed z∈fwdHull W₂ t)
    {F₁ F₂ J : ℂ → ℂ} (hFe₁ : EqOn F₁ (fwdMapInv W₁ s) H) (hFe₂ : EqOn F₂ (fwdMapInv W₂ t) H)
    (hFc₁ : ContinuousOn F₁ Hbar) (hFc₂ : ContinuousOn F₂ Hbar)
    (hFlost : ∀ x : ℝ, F₁ x∉H\fwdHull W₁ s)
    {O S : Window}
    (hO : points O=H∩F₁ ⁻¹' (localCoord A.embed '' points N.outer.inside))
    (hS : points S=H∩F₁ ⁻¹' (localCoord A.embed '' points N.middle.inside))
    (hJH : MapsTo J (points O) H) (hflat : FlatAt O S J)
    (hJ : ∀ z∈points N.outer.inside, localCoord A.embed z∈H\fwdHull W₁ s →
      J (fwdMap W₁ s (localCoord A.embed z))=fwdMap W₂ t (localCoord B.embed z))
    {m : ℂ → ℝ} (hMh : InnerProductSpace.HarmonicOnNhd m (points O))
    (hInner : ∀ y y' : ℝ,
      y+W₁ s∈Icc (gmap W₁ s (A.wall L)).re (gmap W₁ s (A.wall R)).re →
      y'+W₂ t∈Icc (gmap W₂ t (B.wall L)).re (gmap W₂ t (B.wall R)).re →
      Tendsto J (𝓝[H] (y:ℂ)) (𝓝[H] (y':ℂ)) →
      (∀ᶠ z in 𝓝[H] (y:ℂ), z∈points O) →
      Tendsto m (𝓝[H] (y:ℂ)) (𝓝 0)) :
    let f := localCoord A.embed
    let g := localCoord B.embed
    let i := Function.invFunOn f (closure (points N.outer.inside))
    let v := i ∘ F₁
    (∀ y x : ℝ, x∈Ioo N.outer.l N.outer.r → x≠0 →
      A.wall x≠0 → B.wall x≠0 →
      (A.wall x:ℂ)∉closure (fwdHull W₁ s) → (B.wall x:ℂ)∉closure (fwdHull W₂ t) →
      Tendsto v (𝓝[H] (y:ℂ)) (𝓝[points N.outer.inside] (x:ℂ)) →
      Tendsto (f ∘ v) (𝓝[H] (y:ℂ)) (𝓝[H] (A.wall x:ℂ)) →
      Tendsto (g ∘ v) (𝓝[H] (y:ℂ)) (𝓝[H] (B.wall x:ℂ)) →
      (∃ C : ℝ, ∀ᶠ z in 𝓝[H] (y:ℂ), |m z|≤C) ∧
      (A.wall x∉A.word.marks → Tendsto m (𝓝[H] (y:ℂ)) (𝓝 0))) →
    ∀ x : ℝ, (x:ℂ)∈closure (points S) → ∃ ε>0, ∀ y∈Ioo (x-ε) (x+ε),
      Tendsto m (𝓝[H] (y:ℂ)) (𝓝 0) := by
  intro f g i v hExt x hxS
  have hF₁₀ := isConformalBijection_fwdMapInv hW₁ hW₁0 s.coe_nonneg
  have hF₁ : IsConformalBijection F₁ H (H\fwdHull W₁ s) :=
    ⟨hF₁₀.1.congr hFe₁,hF₁₀.2.congr hFe₁.symm⟩
  have hG₁ := Aux10.isConformalBijection_fwdMap hW₁ hW₁0 s.coe_nonneg
  have hG₂ := Aux10.isConformalBijection_fwdMap hW₂ hW₂0 t.coe_nonneg
  have hFG₁ (z : ℂ) (hz : z∈H\fwdHull W₁ s) : F₁ (fwdMap W₁ s z)=z := by
    rw [hFe₁ (hG₁.2.mapsTo hz)]
    exact RS.fwdMapInv_fwdMap hW₁ hW₁0 s.coe_nonneg hz
  have hFG₂ (z : ℂ) (hz : z∈H\fwdHull W₂ t) : F₂ (fwdMap W₂ t z)=z := by
    rw [hFe₂ (hG₂.2.mapsTo hz)]
    exact RS.fwdMapInv_fwdMap hW₂ hW₂0 t.coe_nonneg hz
  obtain ⟨ε,hε,hread⟩ := paired_bank_physical_read hn ha hb hF₁ hFc₁ hFc₂ hG₁ hFG₁ hFG₂ hfill hO hS hJH hflat hJ x hxS
  obtain ⟨r,hr,hball,-⟩ := hflat x hxS
  let ρ := min ε r
  have hρ : 0<ρ := lt_min hε hr
  have hsub : ball (x:ℂ) ρ∩H⊆points O := fun z hz => hball ⟨ball_subset_ball (min_le_right _ _) hz.1,hz.2⟩
  let E := {z : ℝ | z∈N.outer.flat ∧ A.wall z∈A.word.marks}
  have hEf : E.Finite := by
    refine Set.Finite.of_finite_image (f:=A.wall) ((marks_finite A.word).subset ?_) ?_
    · rintro _ ⟨z,hz,rfl⟩; exact hz.2
    · intro y hy z hz he
      exact ha.2.2.2.2.2.2.2.2.1.injOn hy.1 hz.1 he
  let E' := (fun z : ℝ => (fwdMap W₁ s (A.wall z)).re) '' E
  have hE'f : E'.Finite := hEf.image _
  have hball' (y : ℝ) (hy : y∈Ioo (x-ρ) (x+ρ)) : (y:ℂ)∈ball (x:ℂ) ρ := by
    rw [mem_ball,dist_eq_norm,←ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_lt]
    exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hcase (y : ℝ) (hy : y∈Ioo (x-ρ) (x+ρ)) :
      (∃ C : ℝ, ∀ᶠ z in 𝓝[H] (y:ℂ), |m z|≤C) ∧
      (y∉E' → Tendsto m (𝓝[H] (y:ℂ)) (𝓝 0)) := by
    obtain ⟨hvK,hvEdge,hfa,hJreal,hgb,hvlim,hflim,hglim,hJlim⟩ :=
      hread y (ball_subset_ball (min_le_left _ _) (hball' y hy))
    have hnear : ∀ᶠ z in 𝓝[H] (y:ℂ), z∈points O := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (hball' y hy)),self_mem_nhdsWithin] with z hz hH
      exact hsub ⟨hz,hH⟩
    by_cases hvC : v y∈closure (points N.inner.inside)
    · have hA := inner_physical_bank_interval hn ha hx hL hLi hRi hRx hlA hrA hW₁ hW₁0 hK₁ hFe₁ hFc₁ hvC hfa.symm
      let y' := (J y).re
      have hey : (y':ℂ)=J y := Complex.ext rfl (by simpa using hJreal.symm)
      have hB := inner_physical_bank_interval hn hb hx hL hLi hRi hRx hlB hrB hW₂ hW₂0 hK₂ hFe₂ hFc₂ hvC
        (by rw [hey]; exact hgb.symm)
      have hJlim' : Tendsto J (𝓝[H] (y:ℂ)) (𝓝[H] (y':ℂ)) := by rw [hey]; exact hJlim
      have hlim := hInner y y' ⟨hA.1.le,hA.2.le⟩ ⟨hB.1.le,hB.2.le⟩ hJlim' hnear
      refine ⟨⟨1,?_⟩,fun _ => hlim⟩
      have h := hlim.abs
      rw [abs_zero] at h
      exact (h.eventually (Iio_mem_nhds one_pos)).mono fun _ hz => hz.le
    · obtain ⟨u,hu,hU,hu0,hfa',hgb',hclearA,hclearB,hA0,hB0⟩ :=
        exterior_physical_bank_real hn ha hb hK₁ hK₂ hvK hvEdge (by rw [hfa]; exact hFlost y) hvC
      have hvlim' : Tendsto v (𝓝[H] (y:ℂ)) (𝓝[points N.outer.inside] (u:ℂ)) := by rw [←hu]; exact hvlim
      have hflim' : Tendsto (f ∘ v) (𝓝[H] (y:ℂ)) (𝓝[H] (A.wall u:ℂ)) := by rw [←hfa']; exact hflim
      have hglim' : Tendsto (g ∘ v) (𝓝[H] (y:ℂ)) (𝓝[H] (B.wall u:ℂ)) := by rw [←hgb']; exact hglim
      obtain ⟨hbd,hlim⟩ := hExt y u hU hu0 hA0 hB0 hclearA hclearB hvlim' hflim' hglim'
      refine ⟨hbd,fun hyE => hlim ?_⟩
      intro hmark
      obtain ⟨w,hw⟩ := Aux10.exists_isForwardSol_of_notMem_closure hW₁ hW₁0 s.coe_nonneg hA0 hclearA
      have hF : Tendsto F₁ (𝓝[H] (y:ℂ)) (𝓝[H] (A.wall u:ℂ)) := by
        refine hflim'.congr' ?_
        filter_upwards [hnear] with z hz
        have hFz : F₁ z∈f '' points N.outer.inside := (hO ▸ hz).2
        obtain ⟨p,hp,he⟩ := hFz
        have hleft := (launch_closed_outer_coordinate ha).2.leftInvOn_invFunOn (subset_closure hp)
        change f (i (F₁ z))=F₁ z
        rw [←he]
        change f (Function.invFunOn f (closure (points N.outer.inside)) (f p))=f p
        rw [hleft]
      have h1 := (tendsto_fwdMap_of_isForwardSol_real hW₁ hW₁0 s.coe_nonneg hw).comp hF
      have h2 : Tendsto (fwdMap W₁ s ∘ F₁) (𝓝[H] (y:ℂ)) (𝓝 (y:ℂ)) := by
        refine (tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        change z=fwdMap W₁ s (F₁ z)
        rw [hFe₁ hz,RS.fwdMap_fwdMapInv hW₁ hW₁0 s.coe_nonneg hz]
      have hycl : (y:ℂ)∈closure H := closure_H.symm ▸ mem_Hbar_of_im_eq_zero (ofReal_im y)
      haveI : NeBot (𝓝[H] (y:ℂ)) := mem_closure_iff_nhdsWithin_neBot.1 hycl
      have he := tendsto_nhds_unique h1 h2
      have hval : (fwdMap W₁ s (A.wall u)).re=y := by
        rw [fwdMap_eq_of_isForwardSol hW₁ hw ⟨s.coe_nonneg,le_rfl⟩,he,ofReal_re]
      exact hyE ⟨u,⟨Ioo_subset_Icc_self hU,hmark⟩,hval⟩
  refine ⟨ρ,hρ,HarmRemovable.tendsto_zero_of_finite hE'f (hMh.mono hsub) ?_ ?_⟩
  · intro y hyE hy
    obtain ⟨C,hC⟩ := (hcase y hy).1
    obtain ⟨r,hr,hball⟩ := Metric.mem_nhdsWithin_iff.1 hC
    exact ⟨r,hr,C,hball⟩
  · intro y hy hye
    exact (hcase y hy).2 hye


theorem dense_physical_pair_bound {D : Set ℂ} (hD : IsOpen D)
    {p₁ p₂ : ℂ → ℂ} (hp₁ : ContinuousOn p₁ D) (hp₂ : ContinuousOn p₂ D)
    {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    {δ r₁ r₂ : ℂ → ℝ} (hδ : ContinuousOn δ D)
    (hcompare : ∀ z∈D,δ z=r₁ (p₁ z)-r₂ (p₂ z))
    {e : ℕ → ℂ} (he : DenseRange e) {ε : ℝ}
    (h₁ : ∀ k : ℕ,e k∈D → p₁ (e k)∈U → |r₁ (p₁ (e k))|≤ε)
    (h₂ : ∀ k : ℕ,e k∈D → p₂ (e k)∈V → |r₂ (p₂ (e k))|≤ε) :
    ∀ z∈D, p₁ z∈U → p₂ z∈V → |δ z|≤ε+ε := by
  let O := (D∩p₁ ⁻¹' U)∩(D∩p₂ ⁻¹' V)
  have hO : IsOpen O := (hp₁.isOpen_inter_preimage hD hU).inter (hp₂.isOpen_inter_preimage hD hV)
  have hOD : O⊆D := fun _ hz => hz.1.1
  have hcl : O⊆closure (O∩range e) := he.open_subset_closure_inter hO
  have hEq : EqOn (fun z => max (|δ z|-(ε+ε)) 0) (fun _ => (0:ℝ)) (O∩range e) := by
    rintro _ ⟨hz,⟨k,rfl⟩⟩
    have hbound : |δ (e k)|≤ε+ε := by
      rw [hcompare _ (hOD hz)]
      exact (abs_sub _ _).trans (add_le_add (h₁ k (hOD hz) hz.1.2) (h₂ k (hOD hz) hz.2.2))
    exact max_eq_right (sub_nonpos.2 hbound)
  have hc : ContinuousOn (fun z => max (|δ z|-(ε+ε)) 0) O :=
    continuous_max.comp_continuousOn (((hδ.mono hOD).abs.sub continuousOn_const).prodMk continuousOn_const)
  intro z hz hzu hzv
  have h := hEq.of_subset_closure hc continuousOn_const inter_subset_left hcl ⟨⟨hz,hzu⟩,hz,hzv⟩
  exact sub_nonpos.1 ((le_max_left _ _).trans_eq h)

/-- A centered harmonic difference has zero inner-bank limit if
the same dense physical tests certify small discrepancies in
shrinking strips of both actual charts. -/
theorem dense_physical_pair_limit {D : Set ℂ} (hD : IsOpen D)
    {p₁ p₂ v : ℂ → ℂ} (hp₁ : ContinuousOn p₁ D) (hp₂ : ContinuousOn p₂ D)
    {δ r₁ r₂ m : ℂ → ℝ} (hδ : ContinuousOn δ D)
    (hcompare : ∀ z∈D,δ z=r₁ (p₁ z)-r₂ (p₂ z))
    {e : ℕ → ℂ} (he : DenseRange e)
    {x : ℂ} {y y' : ℝ}
    (hv : ∀ᶠ z in 𝓝[H] x,v z∈D)
    (hm : m =ᶠ[𝓝[H] x] δ ∘ v)
    (hp₁lim : Tendsto (p₁ ∘ v) (𝓝[H] x) (𝓝[H] (y:ℂ)))
    (hp₂lim : Tendsto (p₂ ∘ v) (𝓝[H] x) (𝓝[H] (y':ℂ)))
    {a₁ b₁ a₂ b₂ : ℝ} (hy : y∈Icc a₁ b₁) (hy' : y'∈Icc a₂ b₂)
    (h₁ : ∀ ε>0, ∃ η>0, ∀ k : ℕ, e k∈D →
      p₁ (e k)∈{z | a₁-η<z.re ∧ z.re<b₁+η ∧ 0<z.im ∧ z.im<η} →
      |r₁ (p₁ (e k))|≤ε)
    (h₂ : ∀ ε>0, ∃ η>0, ∀ k : ℕ, e k∈D →
      p₂ (e k)∈{z | a₂-η<z.re ∧ z.re<b₂+η ∧ 0<z.im ∧ z.im<η} →
      |r₂ (p₂ (e k))|≤ε) :
    Tendsto m (𝓝[H] x) (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨η₁,hη₁,hb₁⟩ := h₁ (ε/3) (by positivity)
  obtain ⟨η₂,hη₂,hb₂⟩ := h₂ (ε/3) (by positivity)
  let U := {z : ℂ | a₁-η₁<z.re ∧ z.re<b₁+η₁ ∧ 0<z.im ∧ z.im<η₁}
  let V := {z : ℂ | a₂-η₂<z.re ∧ z.re<b₂+η₂ ∧ 0<z.im ∧ z.im<η₂}
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_re).inter
    ((isOpen_lt continuous_re continuous_const).inter
      ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)))
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_re).inter
    ((isOpen_lt continuous_re continuous_const).inter
      ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)))
  have hstrip {a b t η : ℝ} (ht : t∈Icc a b) (hη : 0<η) {g : ℂ → ℂ}
      (hg : Tendsto g (𝓝[H] x) (𝓝[H] (t:ℂ))) :
      ∀ᶠ z in 𝓝[H] x, g z∈{z | a-η<z.re ∧ z.re<b+η ∧ 0<z.im ∧ z.im<η} := by
    let O := {z : ℂ | a-η<z.re ∧ z.re<b+η ∧ z.im<η}
    have hO : IsOpen O := (isOpen_lt continuous_const continuous_re).inter
      ((isOpen_lt continuous_re continuous_const).inter (isOpen_lt continuous_im continuous_const))
    have htO : (t:ℂ)∈O := by
      change a-η<t ∧ t<b+η ∧ (0:ℝ)<η
      exact ⟨(sub_lt_self a hη).trans_le ht.1,ht.2.trans_lt (lt_add_of_pos_right _ hη),hη⟩
    filter_upwards [(tendsto_nhdsWithin_iff.1 hg).1.eventually (hO.mem_nhds htO),
      (tendsto_nhdsWithin_iff.1 hg).2] with z hz hzH
    exact ⟨hz.1,hz.2.1,hzH,hz.2.2⟩
  filter_upwards [hv,hm,hstrip hy hη₁ hp₁lim,hstrip hy' hη₂ hp₂lim] with z hz heq hzU hzV
  have hbound := dense_physical_pair_bound hD hp₁ hp₂ hU hV hδ hcompare he hb₁ hb₂ _ hz hzU hzV
  change m z=δ (v z) at heq
  rw [Real.dist_eq,sub_zero,heq]
  exact hbound.trans_lt (by linarith)


set_option maxHeartbeats 1800000 in
theorem actual_pair_mean_boundary_grid {N : Nest} {A B : Launch} (hn : N.valid)
    (ha : A.valid N) (hb : B.valid N) {q : ℝ} (hm : A.matchesOn N q B)
    {a b : Stage} (hag : a.generated) (hbg : b.generated)
    (haw : Continuous a.W) (hbw : Continuous b.W) (ha0 : a.W 0=0) (hb0 : b.W 0=0)
    {s t : ℝ≥0} (hs : 0<s) (ht : 0<t) (hal : a.life=s) (hbl : b.life=t)
    (haLc : ∀ i, Continuous (a.toDrive.left A.word i)) (haRc : ∀ i, Continuous (a.toDrive.right A.word i))
    (hbLc : ∀ i, Continuous (b.toDrive.left B.word i)) (hbRc : ∀ i, Continuous (b.toDrive.right B.word i))
    (haL : ∀ i, ClosedForce (fun r : ℝ => a.W r.toNNReal) (fun r => a.toDrive.left A.word i r.toNNReal) s)
    (haR : ∀ i, ClosedForce (fun r : ℝ => a.W r.toNNReal) (fun r => a.toDrive.right A.word i r.toNNReal) s)
    (hbL : ∀ i, ClosedForce (fun r : ℝ => b.W r.toNNReal) (fun r => b.toDrive.left B.word i r.toNNReal) t)
    (hbR : ∀ i, ClosedForce (fun r : ℝ => b.W r.toNNReal) (fun r => b.toDrive.right B.word i r.toNNReal) t)
    (haL0 : ∀ i,a.toDrive.left A.word i 0=A.word.xL i) (haR0 : ∀ i,a.toDrive.right A.word i 0=A.word.xR i)
    (hbL0 : ∀ i,b.toDrive.left B.word i 0=B.word.xL i) (hbR0 : ∀ i,b.toDrive.right B.word i 0=B.word.xR i)
    {L R x₀ : ℝ} (hx : x₀∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l≤L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x₀)
    (hlA : A.wall L<0) (hrA : 0<A.wall R) (hlB : B.wall L<0) (hrB : 0<B.wall R)
    {δ r₁ r₂ : ℂ → ℝ} {e : ℕ → ℂ} (he : DenseRange e) :
    let f := localCoord A.embed
    let g := localCoord B.embed
    let W₁ := fun r : ℝ => a.W r.toNNReal
    let W₂ := fun r : ℝ => b.W r.toNNReal
    let G₁ := fwdMap W₁ s
    let G₂ := fwdMap W₂ t
    let K₁ := fwdHull W₁ s
    let K₂ := fwdHull W₂ t
    let F := fwdMapInv W₁ s
    let i := Function.invFunOn f (closure (points N.outer.inside))
    let S₀ := H∩F ⁻¹' (f '' points N.middle.inside)
    (K₁⊆launchClosedCap N A) → (K₂⊆launchClosedCap N B) →
    (∀ z∈closure (points N.outer.inside),f z∈K₁ ↔ g z∈K₂) →
    (∀ z∈points N.outer.inside, f z∈H\K₁ →
      δ z=closedLaunchMean q A a s z-closedLaunchMean q B b t z) →
    (∀ z∈points N.outer.inside, f z∈H\K₁ →
      δ z=r₁ (G₁ (f z))-r₂ (G₂ (g z))) →
    (∀ ε>0, ∃ η>0, ∀ k : ℕ, e k∈points N.outer.inside → f (e k)∈H\K₁ →
      G₁ (f (e k))∈{z | (gmap W₁ s (A.wall L)).re-W₁ s-η<z.re ∧
        z.re<(gmap W₁ s (A.wall R)).re-W₁ s+η ∧ 0<z.im ∧ z.im<η} →
      |r₁ (G₁ (f (e k)))|≤ε) →
    (∀ ε>0, ∃ η>0, ∀ k : ℕ, e k∈points N.outer.inside → g (e k)∈H\K₂ →
      G₂ (g (e k))∈{z | (gmap W₂ t (B.wall L)).re-W₂ t-η<z.re ∧
        z.re<(gmap W₂ t (B.wall R)).re-W₂ t+η ∧ 0<z.im ∧ z.im<η} →
      |r₂ (G₂ (g (e k)))|≤ε) →
    ∀ x : ℝ, (x:ℂ)∈closure S₀ → ∃ ε>0, ∀ y∈Ioo (x-ε) (x+ε),
      Tendsto (δ ∘ i ∘ F) (𝓝[H] (y:ℂ)) (𝓝 0) := by
  intro f g W₁ W₂ G₁ G₂ K₁ K₂ F i S₀ hK₁ hK₂ hfill hδ hcompare hgridA hgridB
  have hW₁ : Continuous W₁ := haw.comp continuous_real_toNNReal
  have hW₂ : Continuous W₂ := hbw.comp continuous_real_toNNReal
  have hW₁0 : W₁ 0=0 := by simpa [W₁] using ha0
  have hW₂0 : W₂ 0=0 := by simpa [W₂] using hb0
  obtain ⟨F',hF',hFG,O,S,hO,hS,hOH,hSO,hSc,hclSO,hne,hidflat,J,hJd,hJi,hJm,hJflat,hJ⟩ :=
    actual_pair_windows hn ha hb hag haw hbw ha0 hb0 hs hal hK₁ hfill
  have hFe : EqOn F' F H := by
    intro y hy
    have hFy : F y∈H\K₁ := RS.fwdMapInv_mem_compl_fwdHull hW₁ hW₁0 s.coe_nonneg hy
    have he : G₁ (F y)=y := RS.fwdMap_fwdMapInv hW₁ hW₁0 s.coe_nonneg hy
    exact (congrArg F' he.symm).trans (hFG _ hFy)
  have hηa : IsGeneratingTrace a.W s a.η := hal ▸ hag.1
  have hηb : IsGeneratingTrace b.W t b.η := hbl ▸ hbg.1
  obtain ⟨F₁,hFe₁,hFc₁,hFB₁,hFl₁⟩ := closed_record_inverse_extension hs haw ha0 hηa
  obtain ⟨F₂,hFe₂,hFc₂,hFB₂,hFl₂⟩ := closed_record_inverse_extension ht hbw hb0 hηb
  have hFe₁' : EqOn F₁ F H := hFe₁
  have hO' : points O=H∩F₁ ⁻¹' (f '' points N.outer.inside) := by
    ext z
    rw [hO]
    refine ⟨fun hz => ⟨hz.1,?_⟩,fun hz => ⟨hz.1,?_⟩⟩
    · change F₁ z∈f '' points N.outer.inside; rw [hFe₁' hz.1,←hFe hz.1]; exact hz.2
    · change F' z∈f '' points N.outer.inside; rw [hFe hz.1,←hFe₁' hz.1]; exact hz.2
  have hS' : points S=H∩F₁ ⁻¹' (f '' points N.middle.inside) := by
    ext z
    rw [hS]
    refine ⟨fun hz => ⟨hz.1,?_⟩,fun hz => ⟨hz.1,?_⟩⟩
    · change F₁ z∈f '' points N.middle.inside; rw [hFe₁' hz.1,←hFe hz.1]; exact hz.2
    · change F' z∈f '' points N.middle.inside; rw [hFe hz.1,←hFe₁' hz.1]; exact hz.2
  have hP : points O=H∩F ⁻¹' (f '' points N.outer.inside) := by
    ext z
    rw [hO']
    exact ⟨fun hz => ⟨hz.1,by change F z∈f '' points N.outer.inside; rw [←hFe₁' hz.1]; exact hz.2⟩,
      fun hz => ⟨hz.1,by change F₁ z∈f '' points N.outer.inside; rw [hFe₁' hz.1]; exact hz.2⟩⟩
  have hS₀ : points S=S₀ := by
    ext z
    rw [hS']
    exact ⟨fun hz => ⟨hz.1,by change F z∈f '' points N.middle.inside; rw [←hFe₁' hz.1]; exact hz.2⟩,
      fun hz => ⟨hz.1,by change F₁ z∈f '' points N.middle.inside; rw [hFe₁' hz.1]; exact hz.2⟩⟩
  let m := δ ∘ i ∘ F
  let v := i ∘ F₁
  have hMh : InnerProductSpace.HarmonicOnNhd m (points O) := by
    rw [hP]
    exact paired_mean_profile_harmonic hn ha hb haw hbw ha0 hfill q hδ
  let D := points N.outer.inside∩f ⁻¹' (H\K₁)
  let p₁ := G₁ ∘ f
  let p₂ := G₂ ∘ g
  have hfd : DifferentiableOn ℂ f (points N.outer.inside) := ha.2.2.2.2.2.2.1
  have hgd : DifferentiableOn ℂ g (points N.outer.inside) := hb.2.2.2.2.2.2.1
  have hDo : IsOpen D := hfd.continuousOn.isOpen_inter_preimage N.outer.inside.isOpen
    (isHPHull_fwdHull hW₁ s.coe_nonneg).isOpen
  have hactB (z : ℂ) (hz : z∈D) : g z∈H\K₂ :=
    ⟨(embed_pt hb hz.1).2,fun h => hz.2.2 ((hfill z (subset_closure hz.1)).2 h)⟩
  have hp₁ : ContinuousOn p₁ D := (FwdHolo.differentiableOn_fwdMap hW₁ s.coe_nonneg).continuousOn.comp
    (hfd.continuousOn.mono inter_subset_left) (fun _ hz => hz.2)
  have hp₂ : ContinuousOn p₂ D := (FwdHolo.differentiableOn_fwdMap hW₂ t.coe_nonneg).continuousOn.comp
    (hgd.continuousOn.mono inter_subset_left) hactB
  have hδc : ContinuousOn δ D := by
    apply ((closed_launch_mean_harmonic ha q a s haw).continuousOn.sub
      ((closed_launch_mean_harmonic hb q b t hbw).continuousOn.mono
        (fun z hz => ⟨hz.1,hactB z hz⟩))).congr
    intro z hz
    exact hδ z hz.1 hz.2
  have hvread : ∀ y∈points O, v y∈D ∧ m y=δ (v y) ∧ p₁ (v y)=y ∧ p₂ (v y)=J y := by
    intro y hy
    have hyH := hOH hy
    obtain ⟨z,hz,hez⟩ := ((hP ▸ hy).2 : F y∈f '' points N.outer.inside)
    have hzi : i (F y)=z := by rw [←hez]; exact (launch_closed_outer_coordinate ha).2.leftInvOn_invFunOn (subset_closure hz)
    have hvz : v y=z := by change i (F₁ y)=z; rw [hFe₁' hyH,hzi]
    have hfz : f z∈H\K₁ := hez.symm ▸ RS.fwdMapInv_mem_compl_fwdHull hW₁ hW₁0 s.coe_nonneg hyH
    have hGy : G₁ (f z)=y := by rw [hez]; exact RS.fwdMap_fwdMapInv hW₁ hW₁0 s.coe_nonneg hyH
    have hJ' : J (G₁ (f z))=G₂ (g z) := (hJ z hz hfz).2
    rw [hvz]
    exact ⟨⟨hz,hfz⟩,by change δ (i (F y))=δ z; rw [hzi],hGy,by rw [hGy] at hJ'; exact hJ'.symm⟩
  have hInner (y y' : ℝ)
      (hy : y+W₁ s∈Icc (gmap W₁ s (A.wall L)).re (gmap W₁ s (A.wall R)).re)
      (hy' : y'+W₂ t∈Icc (gmap W₂ t (B.wall L)).re (gmap W₂ t (B.wall R)).re)
      (hJlim : Tendsto J (𝓝[H] (y:ℂ)) (𝓝[H] (y':ℂ)))
      (hnear : ∀ᶠ z in 𝓝[H] (y:ℂ),z∈points O) :
      Tendsto m (𝓝[H] (y:ℂ)) (𝓝 0) := by
    have hread := hnear.mono fun z hz => hvread z hz
    have hvD := hread.mono fun _ h => h.1
    have hmEq := hread.mono fun _ h => h.2.1
    have h₁lim : Tendsto (p₁ ∘ v) (𝓝[H] (y:ℂ)) (𝓝[H] (y:ℂ)) :=
      tendsto_id.congr' (hread.mono fun _ h => h.2.2.1.symm)
    have h₂lim : Tendsto (p₂ ∘ v) (𝓝[H] (y:ℂ)) (𝓝[H] (y':ℂ)) :=
      hJlim.congr' (hread.mono fun _ h => h.2.2.2.symm)
    exact dense_physical_pair_limit hDo hp₁ hp₂ hδc (fun z hz => hcompare z hz.1 hz.2) he hvD hmEq h₁lim h₂lim
      (a₁ := (gmap W₁ s (A.wall L)).re-W₁ s) (b₁ := (gmap W₁ s (A.wall R)).re-W₁ s)
      (a₂ := (gmap W₂ t (B.wall L)).re-W₂ t) (b₂ := (gmap W₂ t (B.wall R)).re-W₂ t)
      ⟨by have h := hy.1; linarith,by have h := hy.2; linarith⟩
      ⟨by have h := hy'.1; linarith,by have h := hy'.2; linarith⟩
      (fun ε hε => by obtain ⟨η,hη,h⟩ := hgridA ε hε; exact ⟨η,hη,fun k hk hstrip => h k hk.1 hk.2 hstrip⟩)
      (fun ε hε => by obtain ⟨η,hη,h⟩ := hgridB ε hε; exact ⟨η,hη,fun k hk hstrip => h k hk.1 (hactB _ hk) hstrip⟩)
  have hJ' : ∀ z∈points N.outer.inside, f z∈H\K₁ → J (G₁ (f z))=G₂ (g z) :=
    fun z hz hz' => (hJ z hz hz').2
  have hbound := paired_bank_zero_of_inner hn ha hb hx hL hLi hRi hRx hlA hrA hlB hrB hW₁ hW₂ hW₁0 hW₂0
    hK₁ hK₂ hfill hFe₁ hFe₂ hFc₁ hFc₂ (fun x => hFl₁ x (ofReal_im x))
    hO' hS' hJm hJflat hJ' hMh hInner
  rw [←hS₀]
  refine hbound ?_
  intro y x hx' hx0 hxA hxB hclearA hclearB hv hvA hvB
  obtain ⟨⟨C,hC⟩,hlim⟩ := exterior_pair_mean_comparison ha hb hm hs ht haw hbw ha0 hb0
    haLc haRc hbLc hbRc haL haR hbL hbR haL0 haR0 hbL0 hbR0 hx' hxA hxB hclearA hclearB hv hvA hvB
  have he : m =ᶠ[𝓝[H] (y:ℂ)] (fun z => closedLaunchMean q A a s (v z)-closedLaunchMean q B b t (v z)) := by
    filter_upwards [self_mem_nhdsWithin,(tendsto_nhdsWithin_iff.1 hv).2,
      (tendsto_nhdsWithin_iff.1 hvA).2,(tendsto_nhdsWithin_iff.1 hvA).1.eventually
        (isClosed_closure.isOpen_compl.mem_nhds hclearA)] with z hzH hzO hzA hzC
    change δ (i (F z))=_
    have hev : i (F z)=v z := by change i (F z)=i (F₁ z); rw [hFe₁' hzH]
    rw [hev]
    exact hδ _ hzO ⟨hzA,fun h => hzC (subset_closure h)⟩
  exact ⟨⟨C,by filter_upwards [hC,he] with z hz hz' ; rw [hz']; exact hz⟩,fun hx => (hlim hx).congr' he.symm⟩

open MeasureTheory ProbabilityTheory LQGMetric
open SupercriticalConformalCovariance.ZBConformal
set_option maxHeartbeats 1600000 in
theorem actual_pair_field_of_canonical_grid {N : Nest} {A B : Launch} (hn : N.valid)
    (ha : A.valid N) (hb : B.valid N) {q : ℝ} (hm : A.matchesOn N q B)
    {d : Curve} (hd : d.trace⊆closure (onSphere N.inner.inside))
    {a b : Stage} (hag : a.generated) (hbg : b.generated)
    (haw : Continuous a.W) (hbw : Continuous b.W)
    (ha0 : a.W 0=0) (hb0 : b.W 0=0)
    {s t : ℝ≥0} (hs : 0<s) (ht : 0<t) (hal : a.life=s) (hbl : b.life=t)
    (hap : a.path=launchRecordMap N A d) (hbp : b.path=launchRecordMap N B d)
    (haLc : ∀ i, Continuous (a.toDrive.left A.word i)) (haRc : ∀ i, Continuous (a.toDrive.right A.word i))
    (hbLc : ∀ i, Continuous (b.toDrive.left B.word i)) (hbRc : ∀ i, Continuous (b.toDrive.right B.word i))
    (haL : ∀ i, ClosedForce (fun r : ℝ => a.W r.toNNReal) (fun r => a.toDrive.left A.word i r.toNNReal) s)
    (haR : ∀ i, ClosedForce (fun r : ℝ => a.W r.toNNReal) (fun r => a.toDrive.right A.word i r.toNNReal) s)
    (hbL : ∀ i, ClosedForce (fun r : ℝ => b.W r.toNNReal) (fun r => b.toDrive.left B.word i r.toNNReal) t)
    (hbR : ∀ i, ClosedForce (fun r : ℝ => b.W r.toNNReal) (fun r => b.toDrive.right B.word i r.toNNReal) t)
    (haL0 : ∀ i,a.toDrive.left A.word i 0=A.word.xL i) (haR0 : ∀ i,a.toDrive.right A.word i 0=A.word.xR i)
    (hbL0 : ∀ i,b.toDrive.left B.word i 0=B.word.xL i) (hbR0 : ∀ i,b.toDrive.right B.word i 0=B.word.xR i)
    {L R x₀ : ℝ} (hx : x₀∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l≤L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x₀)
    (hlA : A.wall L<0) (hrA : 0<A.wall R) (hlB : B.wall L<0) (hrB : 0<B.wall R)
    {e : ℕ → ℂ} (he : DenseRange e)
    {mref : ℂ → ℝ} {ψ φ : ℂ → ℂ} {α β : ℂ → ℝ}
    (hchart : EqOn (ψ ∘ localCoord A.embed) (φ ∘ localCoord B.embed) (points N.outer.inside))
    (hlift : EqOn (fun z => α (localCoord A.embed z)+A.arg z)
      (fun z => β (localCoord B.embed z)+B.arg z) (points N.outer.inside))
    (p₁ p₂ : Test N.middle.inside →ₗ[ℝ] HTest)
    (hp₁ : ∀ u φ, against u (p₁ φ)=against (u ∘ localCoord A.embed) φ)
    (hp₂ : ∀ u φ, against u (p₂ φ)=against (u ∘ localCoord B.embed) φ)
    {μ ν : Measure (Fld N.middle.inside)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (M₁ M₂ : Fld N.middle.inside)
    (C₁ C₂ : CoordJ → CoordJ → ℝ)
    (hC₁ : ∀ i j, C₁ i j=greenCov (H\(a.η '' Icc 0 s))
      (p₁ (comb N.middle.inside i)) (p₁ (comb N.middle.inside j)))
    (hC₂ : ∀ i j, C₂ i j=greenCov (H\(b.η '' Icc 0 t))
      (p₂ (comb N.middle.inside i)) (p₂ (comb N.middle.inside j)))
    (hμ : ∀ (J : Finset CoordJ) (v : J → ℝ),
      (∫ T, cexp (I * ((∑ j : J, v j * T (comb N.middle.inside j) : ℝ) : ℂ)) ∂μ) =
        charGaussian (∑ j : J, v j * M₁ (comb N.middle.inside j)) (∑ i : J, ∑ j : J, v i * v j * C₁ i j))
    (hν : ∀ (J : Finset CoordJ) (v : J → ℝ),
      (∫ T, cexp (I * ((∑ j : J, v j * T (comb N.middle.inside j) : ℝ) : ℂ)) ∂ν) =
        charGaussian (∑ j : J, v j * M₂ (comb N.middle.inside j)) (∑ i : J, ∑ j : J, v i * v j * C₂ i j)) :
    let δ := fun z => canonicalLaunchDiscrepancy q A a s mref ψ α z-
      canonicalLaunchDiscrepancy q B b t mref φ β z
    let W₁ := fun r : ℝ => a.W r.toNNReal
    let W₂ := fun r : ℝ => b.W r.toNNReal
    (∀ ξ : Test N.middle.inside, Integrable (fun z => δ z*ξ z)) →
    (∀ ξ : Test N.middle.inside, M₁ ξ-M₂ ξ=∫ z, δ z*ξ z) →
    (∀ ε>0, ∃ η>0, ∀ k : ℕ, e k∈points N.outer.inside →
      localCoord A.embed (e k)∈H\fwdHull W₁ s →
      fwdMap W₁ s (localCoord A.embed (e k))∈{z | (gmap W₁ s (A.wall L)).re-W₁ s-η<z.re ∧
        z.re<(gmap W₁ s (A.wall R)).re-W₁ s+η ∧ 0<z.im ∧ z.im<η} →
      |canonicalCenteredDiscrepancy q A a s mref ψ α (fwdMap W₁ s (localCoord A.embed (e k)))|≤ε) →
    (∀ ε>0, ∃ η>0, ∀ k : ℕ, e k∈points N.outer.inside →
      localCoord B.embed (e k)∈H\fwdHull W₂ t →
      fwdMap W₂ t (localCoord B.embed (e k))∈{z | (gmap W₂ t (B.wall L)).re-W₂ t-η<z.re ∧
        z.re<(gmap W₂ t (B.wall R)).re-W₂ t+η ∧ 0<z.im ∧ z.im<η} →
      |canonicalCenteredDiscrepancy q B b t mref φ β (fwdMap W₂ t (localCoord B.embed (e k)))|≤ε) →
    Equivalent μ ν := by
  intro δ W₁ W₂ hInt hmean hgridA hgridB
  obtain ⟨hΓc,hΓ,htraceA,htraceB,hKA,hKB,hK₁,hK₂,hfill⟩ :=
    paired_record_hulls hn ha hb hm hd hag hbg haw hbw ha0 hb0 hs ht hal hbl hap hbp
  obtain ⟨hδ,hzero⟩ := canonical_pair_profile ha hb hchart hlift hfill
  have hcompare : ∀ z∈points N.outer.inside, localCoord A.embed z∈H\fwdHull W₁ s →
      δ z=canonicalCenteredDiscrepancy q A a s mref ψ α (fwdMap W₁ s (localCoord A.embed z))-
        canonicalCenteredDiscrepancy q B b t mref φ β (fwdMap W₂ t (localCoord B.embed z)) := by
    intro z hz hzA
    have hzB : localCoord B.embed z∈H\fwdHull W₂ t :=
      ⟨(embed_pt hb hz).2,fun h => hzA.2 ((hfill z (subset_closure hz)).2 h)⟩
    unfold δ
    rw [canonical_centered_read haw ha0 hzA,canonical_centered_read hbw hb0 hzB]
  refine actual_pair_field_equiv hn ha hb hm hd hag hbg haw hbw ha0 hb0 hs ht hal hbl hap hbp
    p₁ p₂ hp₁ hp₂ M₁ M₂ δ C₁ C₂ hC₁ hC₂ hμ hν hInt hmean
    (fun z hz h => hzero z (middle_subset_outer hn hz) h)
    (paired_mean_profile_harmonic hn ha hb haw hbw ha0 hfill q hδ) ?_
  exact actual_pair_mean_boundary_grid hn ha hb hm hag hbg haw hbw ha0 hb0 hs ht hal hbl haLc haRc hbLc hbRc
    haL haR hbL hbR haL0 haR0 hbL0 hbR0 hx hL hLi hRi hRx hlA hrA hlB hrB he hK₁ hK₂ hfill hδ hcompare hgridA hgridB

end IGBlueprint.Lib.N4_1
end


set_option autoImplicit false
noncomputable section
open Classical Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open IGBlueprint InteractingSLE QuantumZipper ConformalImage Zhan.Retarget InteractingSLE.ZhanGT4
namespace IGBlueprint.Lib.N4_1
open N61_1 Sec2 Sec2.Assembly2 InteractingSLE.Ito InteractingSLE.Ito.GenCont N2_2Ito N2_2Adapt N2_2Integrand N4_1Cut

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {β : ℝ≥0 → Ω → ℝ} {X : Ω → Stage}

set_option maxHeartbeats 2100000 in
theorem ambient_completed_physical_mean {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x L R : ℝ} (hx : x∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l≤L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x)
    (hl : A.wall L<0) (hr : 0<A.wall R)
    (hK : IsHPHull (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)))
    {q : ℝ} (hq : 0<q)
    {nL nR : ℕ} (eL : nL≤A.word.left.length) (eR : nR≤A.word.right.length)
    (hXL : ∀ i : Fin nL, A.word.xL (Fin.castLE eL i)∈Icc (A.wall L) 0)
    (hXR : ∀ i : Fin nR, A.word.xR (Fin.castLE eR i)∈Icc 0 (A.wall R))
    (hLo : ∀ i, i∉range (Fin.castLEEmb eL) → A.word.xL i≤A.wall L)
    (hRo : ∀ i, i∉range (Fin.castLEEmb eR) → A.wall R≤A.word.xR i)
    (hWord : (prefixWord A.word eL eR (initialRealChart (A.wall x)
      (mapOut (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside))))).ready)
    {h : Ω → HField} (hC : SignedCoupling q A.word P F X β h)
    (hXm : Measurable X) (r : RecordedDrive A.word X)
    {σ : Ω → ℝ≥0∞} (hσ : IsStoppingTime (driveInfo P A.word X r) σ)
    {Z : Ω → Curve}
    (hGood : ∀ᵐ ω ∂P, (X ω).generated ∧ (X ω).toDrive.frozen A.word ∧
      0<σ ω ∧ σ ω≠⊤ ∧ σ ω≤(X ω).life ∧ Z ω=A.segment N (X ω).path ∧
      (∀ t<(σ ω).toNNReal, pt ((X ω).η t)∉A.embed '' N.inner.edge.trace) ∧
      (σ ω=(X ω).life ∨ pt ((X ω).η (σ ω).toNNReal)∈A.embed '' N.inner.edge.trace))
    (φtest : Test N.middle.inside) (ξ ξ' ξ₀ : HTest)
    (hpair : ∀ u, against u ξ=against (u ∘ localCoord A.embed) φtest)
    {a₀ : ℂ → ℝ} {M₀ : Curve → Fld N.middle.inside} (hM₀ : Measurable M₀) (hZm : Measurable Z)
    (hFull : TendstoInMeasure P
      (predictableSum (fun ω t => against (chordPoisson (X ω).toDrive t) ξ) β σ) atTop
      (fun ω => against (A.word.mean q) ξ+against (fun z => -chi q*A.arg z) φtest-M₀ (Z ω) φtest))
    {F₀ : Sph → Sph} (hFc : ContinuousOn F₀ (closure (onSphere N.inner.inside)))
    (hFi : InjOn F₀ (closure (onSphere N.inner.inside)))
    {c : ℝ≥0} (hc : c≠0)
    {R₀ : Curve → ℝ≥0∞ × (ℝ≥0 → ℝ)} (hR : Measurable R₀) (hRc : ∀ d, Continuous (R₀ d).2)
    (hRread : ∀ (a : Stage) (s : ℝ≥0), a.generated → Continuous a.W → a.W 0=0 → 0<s →
        (s:ℝ≥0∞)≤a.life → (∀ t<s, pt (a.η t)∉F₀ '' N.inner.edge.trace) →
        ((s:ℝ≥0∞)=a.life ∨ pt (a.η s)∈F₀ '' N.inner.edge.trace) →
        (a.path.through (F₀ '' N.inner.edge.trace)).trace⊆F₀ '' closure (onSphere N.inner.inside) →
        R₀ (referenceRecord N F₀ a.path)=((s:ℝ≥0∞),fun t => a.W (min t s)))
    {Rold : Curve → ℝ≥0∞ × (ℝ≥0 → ℝ)} (hRoM : Measurable Rold)
    (hRoC : ∀ d, Continuous (Rold d).2)
    (hRoRead : ∀ (a : Stage) (s : ℝ≥0), a.generated → Continuous a.W → a.W 0=0 → 0<s →
      (s:ℝ≥0∞)≤a.life → (∀ t<s, pt (a.η t)∉A.embed '' N.inner.edge.trace) →
      ((s:ℝ≥0∞)=a.life ∨ pt (a.η s)∈A.embed '' N.inner.edge.trace) →
      Rold (A.segment N a.path)=((s:ℝ≥0∞),fun t => a.W (min s t)))
    {j : Curve → ℝ} (hj : Measurable j)
    (hpush₀ : ∀ f, against f ξ₀=against (fun z => f (z/(√(c:ℝ):ℂ))) ξ') :
    let K := H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)
    let φ := mapOut K
    let u := prefixWord A.word eL eR (initialRealChart (A.wall x) φ)
    let J := H∩(Sec7.targetChange (A.wall x)) ⁻¹' Kᶜ
    let d₀ := recordImageValue (A.wall x) K (fun _ => 0) 0
    let ψ := fun z => φ (Sec7.targetChange (A.wall x) z)-(d₀:ℂ)
    let G := targetPhysicalChart A x φ
    let v := wdil (√(c:ℝ))⁻¹ u
    let d := ambientRecordPointTarget q A.word v Rold R₀ J
      (J.piecewise (fun z => ψ z/(√(c:ℝ):ℂ)) (fun _ => 0))
      (J.piecewise a₀ (fun _ => 0))
    MeasurableSet J → ContinuousOn ψ J → MapsTo ψ J H → ContinuousOn a₀ J →
    (∀ z∈J, ArgOf (a₀ z) (deriv (φ ∘ Sec7.targetChange (A.wall x)) z)) →
    Tendsto a₀ (𝓝[H] (A.wall L:ℂ)) (𝓝 0) → tsupport ξ⊆J →
    (∀ f, against f ξ'=against (f ∘ ψ) ξ) →
    localCoord A.embed '' points N.middle.inside⊆J →
    EqOn F₀ (dilation (√(c:ℝ))⁻¹ ∘ G) (closure (onSphere N.inner.inside)) →
    TendstoInMeasure ((chordal q u).map (referenceRecord N G))
      (ambientReferenceSum q v R₀ ξ₀) atTop j →
    ∀ᵐ y ∂P.map Z,
      Integrable (fun z => d (y,localCoord A.embed z)*φtest z) ∧
      Integrable (fun z => chi q*(a₀ (localCoord A.embed z)+A.arg z)*φtest z) ∧
      M₀ y φtest=against (u.mean q) ξ'-j y-
        against (fun z => chi q*(a₀ (localCoord A.embed z)+A.arg z)) φtest-
        against (fun z => d (y,localCoord A.embed z)) φtest := by
  intro K φ u J d₀ ψ G v d hJm hψc hψH ha₀c ha₀ ha₀lim hξ hpush hJphys hFG hν
  let M (y : Curve) := M₀ y φtest-against (fun z => -chi q*A.arg z) φtest
  have hMm : Measurable M := ((N25_2.measurable_eval φtest).comp hM₀).sub_const _
  have hFull' : TendstoInMeasure P
      (predictableSum (fun ω t => against (chordPoisson (X ω).toDrive t) ξ) β σ) atTop
      (fun ω => against (A.word.mean q) ξ-M (Z ω)) := by
    apply hFull.congr_right
    exact ae_of_all _ fun ω => by unfold M; ring
  have hGlobal := ambient_completed_launch_record_mean hN hA hx hL hLi hRi hRx hl hr hK hq eL eR hXL hXR hLo hRo hWord
    hC hXm r hσ hGood ξ ξ' ξ₀ hMm hZm hFull' hFc hFi hc hR hRc hRread hRoM hRoC hRoRead hj hpush₀
    hJm hψc hψH ha₀c ha₀ ha₀lim hξ hpush hFG hν
  let U := points N.middle.inside
  have hU : U⊆points N.outer.inside := middle_subset_outer hN
  have hd : DifferentiableOn ℂ (localCoord A.embed) U := hA.2.2.2.2.2.2.1.mono hU
  have hi : InjOn (localCoord A.embed) U := by
    intro z hz w hw he
    apply OnePoint.coe_injective
    apply hA.2.2.2.1
    · exact subset_closure ⟨z,hU hz,rfl⟩
    · exact subset_closure ⟨w,hU hw,rfl⟩
    · change A.embed (pt z)=A.embed (pt w)
      rw [(embed_pt hA (hU hz)).1,(embed_pt hA (hU hw)).1,he]
  have hH : MapsTo (localCoord A.embed) U H := fun z hz => (embed_pt hA (hU hz)).2
  have hb : ContinuousOn A.arg U := hA.2.2.2.2.2.2.2.1.1.mono hU
  filter_upwards [hGlobal] with y hy
  exact ambient_physical_test_mean hd hi hH φtest ξ hpair hy.1 (ha₀c.mono hJphys) hb hy.2
    (by dsimp [M]; ring)

end IGBlueprint.Lib.N4_1
end


/-! The two physical marginals have the same reference scalar and initial
lift. Their tested residual difference is a simultaneous distribution
identity on the common record law. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory LQGMetric
namespace IGBlueprint.Lib.N4_1

theorem ambient_paired_physical_means {Y : Type} [MeasurableSpace Y]
    {μ ν : Measure Y} (hAC : μ≪ν) {U : Window}
    {M₁ M₂ : Y → Fld U} {a₁ a₂ : ℂ → ℝ} {d₁ d₂ : Y → ℂ → ℝ}
    (ha : EqOn a₁ a₂ (points U))
    (hmean : ∀ φ : Test U, ∃ (m : ℝ) (j : Y → ℝ),
      (∀ᵐ y ∂μ, Integrable (fun z => d₁ y z*φ z) ∧ Integrable (fun z => a₁ z*φ z) ∧
        M₁ y φ=m-j y-against a₁ φ-against (d₁ y) φ) ∧
      (∀ᵐ y ∂ν, Integrable (fun z => d₂ y z*φ z) ∧ Integrable (fun z => a₂ z*φ z) ∧
        M₂ y φ=m-j y-against a₂ φ-against (d₂ y) φ)) :
    let δ := fun y z => d₂ y z-d₁ y z
    ∀ᵐ y ∂μ, (∀ φ : Test U, Integrable (fun z => δ y z*φ z)) ∧
      (∀ φ : Test U, M₁ y φ-M₂ y φ=against (δ y) φ) := by
  intro δ
  have htest (φ : Test U) : ∀ᵐ y ∂μ, Integrable (fun z => δ y z*φ z) ∧
      M₁ y φ-M₂ y φ=against (δ y) φ := by
    obtain ⟨m,j,h₁,h₂⟩ := hmean φ
    filter_upwards [h₁,hAC.ae_le h₂] with y hy₁ hy₂
    exact ambient_pair_test_mean φ hy₁.2.1 hy₂.2.1 hy₁.1 hy₂.1 hy₁.2.2 hy₂.2.2 (fun z hz => by
      unfold δ
      rw [ha hz]
      ring)
  exact ambient_mean_simultaneous_of_test_integrable (fun φ => (htest φ).mono fun _ h => h.1)
    (fun i => (htest (comb U i)).mono fun _ h => h.2)

end IGBlueprint.Lib.N4_1
end


/-! Equal side cumulatives determine every weighted read of the
initial marks, even when coincident marks have different multiplicity. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory QuantumZipper InteractingSLE Complex
open scoped NNReal ENNReal Real
namespace IGBlueprint.Lib.N4_1
open N6_1 N14_1 N2_2Ito N15_1M InteractingSLE.Sec7.Lemma71B InteractingSLE.MartChar.RealFlow

theorem ambient_cumulative_weighted_sums {w v : Word} (hw : w.ordered) (hv : v.ordered)
    (h : ∀ s r, w.cum s r=v.cum s r) (f : ℝ → ℝ) :
    (∑ i,w.ρL i*f (w.xL i))=(∑ i,v.ρL i*f (v.xL i)) ∧
      (∑ i,w.ρR i*f (w.xR i))=(∑ i,v.ρR i*f (v.xR i)) := by
  have helper {l₁ l₂ : Marks} (h₁ : ∀ p∈l₁,0≤p.1) (h₂ : ∀ p∈l₂,0≤p.1)
      (he : ∀ r,ccum l₁ r=ccum l₂ r) (g : ℝ → ℝ) : msum l₁ g=msum l₂ g := by
    exact msum_eq_of_cum (S:=(∅ : Finset Unit)) (α:=fun _ => 0) (β:=fun _ => 0) h₁ h₂
      (by simp) (by simp) (he 0) (fun y _ _ => he y) (by simp)
  have hneg (u : Word) (hu : u.ordered) : ∀ p∈negM u.left,0≤p.1 := by
    intro p hp
    obtain ⟨m,hm,rfl⟩ := List.mem_map.1 hp
    exact neg_nonneg.2 (left_nonpos hu hm)
  have hL : msum (negM w.left) (fun z => f (-z))=msum (negM v.left) (fun z => f (-z)) :=
    helper (hneg w hw) (hneg v hv) (fun r => by
      rw [ccum_negM,ccum_negM]
      exact h .left r) _
  rw [msum_negM,msum_negM] at hL
  simp only [neg_neg] at hL
  exact ⟨hL,helper (l₁:=w.right) (l₂:=v.right) (fun p hp => right_nonneg hw hp)
    (fun p hp => right_nonneg hv hp) (fun r => h .right r) f⟩

theorem ambient_cumulative_record_innovation {w v : Word} (hw : w.ordered) (hv : v.ordered)
    (h : ∀ s r, w.cum s r=v.cum s r) (q : ℝ) (W : ℝ≥0 → ℝ) (t : ℝ≥0) :
    recordInnovation q w.xL w.ρL w.xR w.ρR W t=recordInnovation q v.xL v.ρL v.xR v.ρR W t := by
  have hL := (ambient_cumulative_weighted_sums hw hv h
    (fun x => (-1/2)*(-rightImg (fun s => -Ito.rpath W s) (-x) t-x))).1
  have hR := (ambient_cumulative_weighted_sums hw hv h
    (fun x => (-1/2)*(rightImg (Ito.rpath W) x t-x))).2
  unfold recordInnovation
  have hl : (∑ i,(-w.ρL i/2)*(-rightImg (fun s => -Ito.rpath W s) (-w.xL i) t-w.xL i))=
      ∑ i,(-v.ρL i/2)*(-rightImg (fun s => -Ito.rpath W s) (-v.xL i) t-v.xL i) := by
    convert hL using 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
  have hr : (∑ i,(-w.ρR i/2)*(rightImg (Ito.rpath W) (w.xR i) t-w.xR i))=
      ∑ i,(-v.ρR i/2)*(rightImg (Ito.rpath W) (v.xR i) t-v.xR i) := by
    convert hR using 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
  rw [hl,hr]

theorem ambient_cumulative_reference_sum {Y : Type} [MeasurableSpace Y] {w v : Word}
    (hw : w.ordered) (hv : v.ordered) (h : ∀ s r, w.cum s r=v.cum s r)
    (q : ℝ) (R : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)) (φ : HTest) (n : ℕ) :
    ambientReferenceSum q w R φ n=ambientReferenceSum q v R φ n := by
  have he : (fun t c => recordInnovation q w.xL w.ρL w.xR w.ρR (R c).2 (min t (R c).1.toNNReal))=
      (fun t c => recordInnovation q v.xL v.ρL v.xR v.ρR (R c).2 (min t (R c).1.toNNReal)) :=
    funext fun t => funext fun c => ambient_cumulative_record_innovation hw hv h q _ _
  unfold ambientReferenceSum
  rw [he]

theorem ambient_cumulative_reference_active_mean {Y : Type} {w v : Word}
    (hw : w.ordered) (hv : v.ordered) (h : ∀ s r, w.cum s r=v.cum s r)
    (q : ℝ) (R : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)) (d : Y) (z : ℂ) :
    ambientReferenceActiveMean q w R d z=ambientReferenceActiveMean q v R d z := by
  let t := (R d).1.toNNReal
  let W := (R d).2
  let F := ambientLiveForward (fun t (_ : Unit) => W t) () z t
  have hL := (ambient_cumulative_weighted_sums hw hv h
    (fun x => arg (F-(min 0 (recordLeft x W t-W t):ℝ))/π)).1
  have hR := (ambient_cumulative_weighted_sums hw hv h
    (fun x => 1-arg (F-(max 0 (recordRight x W t-W t):ℝ))/π)).2
  unfold ambientReferenceActiveMean ambientActiveMean
  change (if 0<F.im then lam q*(1-2*(arg F/π)-
      (∑ i,w.ρL i*(arg (F-(min 0 (recordLeft (w.xL i) W t-W t):ℝ))/π))+
      (∑ i,w.ρR i*(1-arg (F-(max 0 (recordRight (w.xR i) W t-W t):ℝ))/π)))-_ else 0)=_
  rw [hL,hR]

theorem ambient_cumulative_initial_mean {w v : Word} (hw : w.ordered) (hv : v.ordered)
    (h : ∀ s r, w.cum s r=v.cum s r) (q : ℝ) {z : ℂ} (hz : z∈H) :
    w.mean q z=v.mean q z := by
  rw [mean_expansion w q hw hz,mean_expansion v q hv hz]
  rw [(ambient_cumulative_weighted_sums hw hv h (fun x => arg (z-(x:ℂ))/π)).1,
    (ambient_cumulative_weighted_sums hw hv h (fun x => 1-arg (z-(x:ℂ))/π)).2]

end IGBlueprint.Lib.N4_1
end


/-! The exact physical test pushes agree in the common reference
normalization, by the actual positive chart scale. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory QuantumZipper InteractingSLE
namespace IGBlueprint.Lib.N4_1
open N61_1

theorem ambient_common_reference_test {U : Window} (φ : Test U)
    {f g ψ θ : ℂ → ℂ} (ξ η ξ' η' : HTest)
    (hξ : ∀ u, against u ξ=against (u ∘ f) φ)
    (hη : ∀ u, against u η=against (u ∘ g) φ)
    (hξ' : ∀ u, against u ξ'=against (u ∘ ψ) ξ)
    (hη' : ∀ u, against u η'=against (u ∘ θ) η)
    {c : ℝ} (hc : 0<c)
    (he : EqOn (fun z => θ (g z)/(c:ℂ)) (ψ ∘ f) (points U)) :
    ∀ u, against u ξ'=against (fun z => u (z/(c:ℂ))) η' := by
  intro u
  rw [hξ',hξ,hη',hη]
  unfold against
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z∈points U
  · change u (ψ (f z))*φ z=u (θ (g z)/(c:ℂ))*φ z
    have he' : θ (g z)/(c:ℂ)=ψ (f z) := he hz
    rw [he']
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (φ.tsupport_subset h)),mul_zero,mul_zero]

theorem ambient_common_reference_initial_mean {q : ℝ} {w v : Word} {c : ℝ} (hc : 0<c)
    (hw : wdil c⁻¹ v=w) (ξ η : HTest)
    (hpair : ∀ u, against u ξ=against (fun z => u (z/(c:ℂ))) η) :
    against (w.mean q) ξ=against (v.mean q) η := by
  rw [hpair]
  unfold against
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z∈H
  · rw [←hw,ambient_word_mean_dilation hc q v hz]
  · have hη : η z=0 := image_eq_zero_of_notMem_tsupport (fun h => hz (η.tsupport_subset h))
    rw [hη,mul_zero,mul_zero]

end IGBlueprint.Lib.N4_1
end


/-! The paired reference tested initial means agree after scaling and
aggregation of coincident marks. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory QuantumZipper InteractingSLE
namespace IGBlueprint.Lib.N4_1
open N61_1

theorem ambient_common_cumulative_initial_mean {q : ℝ} {w v : Word} {c : ℝ} (hc : 0<c)
    (hw : w.ordered) (hv : (wdil c⁻¹ v).ordered)
    (h : ∀ s r, w.cum s r=(wdil c⁻¹ v).cum s r) (ξ η : HTest)
    (hpair : ∀ u, against u ξ=against (fun z => u (z/(c:ℂ))) η) :
    against (w.mean q) ξ=against (v.mean q) η := by
  have he : against (w.mean q) ξ=against ((wdil c⁻¹ v).mean q) ξ := by
    unfold against
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z∈H
    · rw [ambient_cumulative_initial_mean hw hv h q hz]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (ξ.tsupport_subset h)),mul_zero,mul_zero]
  rw [he]
  exact ambient_common_reference_initial_mean hc rfl ξ η hpair

end IGBlueprint.Lib.N4_1
end


/-! For two matched reference normalizations the full-record scalar
limit is common to both actual stage laws, including distinct coincident
mark lists. -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory InteractingSLE QuantumZipper
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N61_1

theorem ambient_paired_reference_scalars {Y : Type} [MeasurableSpace Y] {μ ν : Measure Y}
    {q : ℝ} {u v : Word} {c : ℝ≥0} (hc : c≠0)
    (hu : u.ordered) (hv : (wdil (√(c:ℝ))⁻¹ v).ordered)
    (hC : ∀ s r,u.cum s r=(wdil (√(c:ℝ))⁻¹ v).cum s r)
    {R : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)} (ξ η : HTest)
    (hpair : ∀ f, against f ξ=against (fun z => f (z/(√(c:ℝ):ℂ))) η)
    (hμν : μ=ν) {j : Y → ℝ}
    (hlim : TendstoInMeasure μ (ambientReferenceSum q u R ξ) atTop j) :
    against (u.mean q) ξ=against (v.mean q) η ∧
      TendstoInMeasure ν (ambientReferenceSum q (wdil (√(c:ℝ))⁻¹ v) R ξ) atTop j := by
  have hc' : 0<√(c:ℝ) := Real.sqrt_pos.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc))
  refine ⟨ambient_common_cumulative_initial_mean hc' hu hv hC ξ η hpair,?_⟩
  have he : ambientReferenceSum q u R ξ=ambientReferenceSum q (wdil (√(c:ℝ))⁻¹ v) R ξ :=
    funext fun n => ambient_cumulative_reference_sum hu hv hC q R ξ n
  rwa [←hμν,←he]

end IGBlueprint.Lib.N4_1
end


set_option autoImplicit false
noncomputable section
open Classical Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open IGBlueprint InteractingSLE QuantumZipper ConformalImage Zhan.Retarget InteractingSLE.ZhanGT4
namespace IGBlueprint.Lib.N4_1
open N61_1 Sec2 Sec2.Assembly2 InteractingSLE.Ito InteractingSLE.Ito.GenCont N2_2Ito N2_2Adapt N2_2Integrand N4_1Cut

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {F : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] [F.IsRightContinuous]
    {β : ℝ≥0 → Ω → ℝ} {T τ : Ω → ℝ≥0} {X : Ω → Stage}

set_option maxHeartbeats 2500000 in
theorem ambient_launch_global_reference {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x L R : ℝ} (hx : x∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l≤L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x)
    (hl : A.wall L<0) (hr : 0<A.wall R)
    (hK : IsHPHull (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)))
    {q : ℝ} (hq : 0<q)
    {nL nR : ℕ} (eL : nL≤A.word.left.length) (eR : nR≤A.word.right.length)
    (hXL : ∀ i : Fin nL, A.word.xL (Fin.castLE eL i)∈Icc (A.wall L) 0)
    (hXR : ∀ i : Fin nR, A.word.xR (Fin.castLE eR i)∈Icc 0 (A.wall R))
    (hLo : ∀ i, i∉range (Fin.castLEEmb eL) → A.word.xL i≤A.wall L)
    (hRo : ∀ i, i∉range (Fin.castLEEmb eR) → A.wall R≤A.word.xR i)
    (hWord : (prefixWord A.word eL eR (initialRealChart (A.wall x)
      (mapOut (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside))))).ready)
    (hF : usualAugmentation F P=F) (hXm : Measurable X)
    (hX : ∀ ω, (X ω).generated ∧ (X ω).toDrive.frozen A.word ∧ (X ω).W 0=0 ∧ 0<(X ω).life)
    (hE : IsIntegratedSLEEvolution q A.word.xL A.word.xR A.word.ρL A.word.ρR P F
      (drvW X) (drvL A.word X) (drvR A.word X) β (drvζ X))
    (hpath : ∀ ω, IsIntegratedSLEPath q A.word.xL A.word.xR A.word.ρL A.word.ρR (X ω).W
      (fun i => (X ω).toDrive.left A.word i) (fun j => (X ω).toDrive.right A.word j) (β · ω) (X ω).life)
    (hT : ∀ ω, 0<T ω) (hTl : ∀ ω, (T ω:ℝ≥0∞)≤(X ω).life)
    (hbefore : ∀ ω t, t<T ω → pt ((X ω).η t)∉A.embed '' N.inner.edge.trace)
    (hterminal : ∀ ω, (T ω:ℝ≥0∞)=(X ω).life ∨ pt ((X ω).η (T ω))∈A.embed '' N.inner.edge.trace)
    (hβc : ∀ ω, Continuous (β · ω))
    (hTstop : IsStoppingTime F (stopE T))
    (p₀ : ∀ ω, ProtectedChartGeometry (fun t : ℝ => (X ω).W t.toNNReal) (T ω)
      (A.wall x) (A.wall L) (A.wall R)
      (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside))
      (mapOut (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside))))
    :
    let K := H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)
    let φ := mapOut K
    let u := prefixWord A.word eL eR (initialRealChart (A.wall x) φ)
    let d₀ := recordImageValue (A.wall x) K (fun _ => 0) 0
    let G := targetPhysicalChart A x φ
    let witness := fun (ω : Ω) (t : ℝ≥0) =>
      ∃ (p : ProtectedChartGeometry (fun r : ℝ => (X ω).W r.toNNReal) t
        (A.wall x) (A.wall L) (A.wall R) K φ) (b : Stage) (S : ℝ≥0) (B : ℝ≥0 → ℝ),
      b.generated ∧ b.toDrive.frozen u ∧ b.W 0=0 ∧ 0<S ∧ (S:ℝ≥0∞)≤b.life ∧
      IsIntegratedSLEPath q u.xL u.xR u.ρL u.ρR b.W
        (fun i => b.toDrive.left u i) (fun i => b.toDrive.right u i) B b.life ∧
      (S:ℝ)=p.s (p.C t) ∧
      (∀ s≤S, b.W s=p.U s-d₀ ∧
        (∀ i : Fin u.left.length, b.toDrive.left u i s=
          chartImageForces t (p.s ∘ p.C)
            (fun z => canonicalChart (A.wall x) K (X ω).W z.toNNReal)
            (fun z => retainedRecordForces A.word.xL A.word.xR (Fin.castLEEmb eL) (Fin.castLEEmb eR) (X ω).W z.toNNReal)
            s (.inl (Fin.cast (prefixWord_left_length (w:=A.word) (hL:=eL) (hR:=eR) (g:=initialRealChart (A.wall x) φ)) i))-d₀) ∧
        (∀ i : Fin u.right.length, b.toDrive.right u i s=
          chartImageForces t (p.s ∘ p.C)
            (fun z => canonicalChart (A.wall x) K (X ω).W z.toNNReal)
            (fun z => retainedRecordForces A.word.xL A.word.xR (Fin.castLEEmb eL) (Fin.castLEEmb eR) (X ω).W z.toNNReal)
            s (.inr (Fin.cast (prefixWord_right_length (w:=A.word) (hL:=eL) (hR:=eR) (g:=initialRealChart (A.wall x) φ)) i))-d₀)) ∧
      referenceRecord N G b.path=A.segment N (X ω).path ∧
      (∀ s<S, pt (b.η s)∉G '' N.inner.edge.trace) ∧
      ((S:ℝ≥0∞)=b.life ∨ pt (b.η S)∈G '' N.inner.edge.trace) ∧
      ((b.path.through (G '' N.inner.edge.trace)).trace⊆G '' closure (onSphere N.inner.inside))
    ∀ᵐ ω ∂P, witness ω (T ω) := by
  intro K φ u d₀ G witness
  let W := drvW X
  have hWc (ω : Ω) : Continuous (W · ω) := (hX ω).2.1.1
  have hW0 (ω : Ω) : W 0 ω=0 := (hX ω).2.2.1
  have hW : Adapted F W := ambient_frozen_adapted hF hE.2.1
    (fun t => (N4_1Stage.measurable_W_at t).comp hXm)
    (ae_of_all _ fun ω => ⟨(hX ω).2.2.2,hWc ω,fun t ht => ((hX ω).2.1.2.2.2 t ht).1⟩)
  have hφ : IsMapOut K φ := ConformalImage.isMapOut_mapOut hK
  obtain ⟨ha,_,hra,_,_,_,_,_,_⟩ := launch_initial_chart_data hN hA hx hL hLi hRi hRx
  let Y₀ := fun t ω => recordControlEnvelope q (A.wall x) K A.word.xL A.word.ρL A.word.xR A.word.ρR
    (Fin.castLEEmb eL) (Fin.castLEEmb eR) (W · ω) (T ω) t
  let B₀ := recordControlEnvelope q (A.wall x) K A.word.xL A.word.ρL A.word.xR A.word.ρR
    (Fin.castLEEmb eL) (Fin.castLEEmb eR) (fun _ => 0) 0 0
  have hTstop' : IsStoppingTime F (fun ω => (T ω:WithTop ℝ≥0)) := by
    intro t
    convert hTstop t using 1
    ext ω
    simp [stopE]
  have hY₀ : StoppedScalarRead F T Y₀ := (record_control_reads hW hWc hW0 hTstop' ha hl hr hra hK hφ p₀
    q A.word.xL A.word.ρL A.word.xR A.word.ρR (Fin.castLEEmb eL) (Fin.castLEEmb eR) hXL hXR hLo hRo).2
  have hBinit (ω : Ω) : Y₀ 0 ω≤B₀ := (recordControlEnvelope_zero (hW0 ω) q (A.wall x) K
    A.word.xL A.word.ρL A.word.xR A.word.ρR (Fin.castLEEmb eL) (Fin.castLEEmb eR) (T ω)).le
  have hBnon : 0≤B₀ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let τ := fun n : ℕ => fun ω : Ω => recordControlStop (T ω) ((n:ℝ≥0)+1) (B₀+(n:ℝ)+1) (Y₀ · ω)
  obtain ⟨hτst,_,hτle,hτpos,hτbound,hCover⟩ := exact_recordControlStops hTstop' hY₀.adapted.adapted
    hY₀.continuous hY₀.frozen hBinit
  have hAll (n : ℕ) : ∀ᵐ ω ∂P, τ n ω=T ω → witness ω (τ n ω) := by
    let Bn := B₀+(n:ℝ)+1
    have hNn : 1≤Bn := by dsimp [Bn]; linarith [Nat.cast_nonneg (α:=ℝ) n]
    have hτB (ω : Ω) : (τ n ω:ℝ)≤Bn := by
      have h := NNReal.coe_le_coe.2 (hτle n ω).2
      dsimp [Bn]
      push_cast at h
      linarith
    let p := fun ω => (p₀ ω).restrict (hτle n ω).1
    have hbound (ω : Ω) (t : ℝ≥0) (ht : t≤τ n ω) :
        recordControlEnvelope q (A.wall x) K A.word.xL A.word.ρL A.word.xR A.word.ρR
          (Fin.castLEEmb eL) (Fin.castLEEmb eR) (W · ω) (τ n ω) t≤Bn := by
      have hb := hτbound n ω t ht
      change Y₀ t ω≤Bn at hb
      have hmin : min t (T ω)=t := min_eq_left (ht.trans (hτle n ω).1)
      simp only [Y₀,recordControlEnvelope,hmin] at hb
      simpa only [recordControlEnvelope,min_eq_left ht] using hb
    obtain ⟨Q,hQ,M,hM,hMc,hMβ,hG,hG2,hcross,hsT,hsMon,B,hB,hBc,hBr,hSstop,hInv,Y,hYm,hYlaw,hYE,hYc,hYa,hYr⟩ :=
      launch_local_comparison_full_data (W:=W) hN hA hx hL hLi hRi hRx hl hr hK hq eL eR hXL hXR hLo hRo hWord.1
        (fun ω => ⟨(hX ω).1,(hX ω).2.1⟩) hpath hT hTl hbefore hterminal hW hWc (fun _ _ _ => rfl)
        hE.1 hβc (hτst n) (fun ω => hτpos n ω (hT ω)) (fun ω => (hτle n ω).1) p hNn hτB hbound
    haveI := hQ.isProb
    filter_upwards [hQ.ac'.ae_le hYa,hQ.ac'.ae_le hYr,hQ.ac'.ae_le hYE.2.2.2.2.2] with ω hy hRecord hyPath hω
    let s (t : ℝ≥0) := ((p ω).s ((p ω).C t)).toNNReal
    let S := (recordImageClock (A.wall x) K (W · ω) (min (τ n ω) (τ n ω))).toNNReal
    have hreads := (p ω).record_image_reads (hWc ω) (hW0 ω) hl hr hra hK hφ A.word.xL A.word.xR
      (Fin.castLEEmb eL) (Fin.castLEEmb eR)
    have hSread : (S:ℝ)=(p ω).s ((p ω).C (τ n ω)) := by
      have he := (hreads (τ n ω) le_rfl).1
      change (Real.toNNReal (recordImageClock (A.wall x) K (W · ω) (min (τ n ω) (τ n ω))):ℝ)=_
      rw [min_self,he]
      exact (p ω).image_clock.2.2.2 (τ n ω) ⟨bot_le,le_rfl⟩
    have hS : S=s (τ n ω) := NNReal.eq (hSread.trans ((p ω).image_clock.2.2.2 _ ⟨bot_le,le_rfl⟩).symm)
    have hc₀ : (p ω).U 0=d₀ := by
      have he := (hreads 0 bot_le).2.1
      simp only [Function.comp_apply,NNReal.coe_zero] at he
      have hC0 : (p ω).C 0=0 := clk_zero _
      have hU0 : (p ω).U ((p ω).s ((p ω).C 0))=(p ω).U 0 := by rw [hC0,(p ω).szero]
      have he' : recordImageValue (A.wall x) K (W · ω) 0=(p ω).U 0 := he.trans hU0
      change (canonicalChart (A.wall x) K (X ω).W 0 ((X ω).W 0:ℂ)).re=(p ω).U 0 at he'
      have hw0 : (X ω).W 0=0 := hW0 ω
      rw [hw0,canonicalChart_at_zero hw0] at he'
      exact he'.symm
    have hcap : (S:ℝ≥0∞)≤(Y ω).life := hy.2.2.2.2.1
    have htrace (t : ℝ≥0) (ht : t∈Icc 0 (T ω)) : (Y ω).η (s t)=targetInitialChart (A.wall x) φ ((X ω).η t) :=
      hy.2.2.2.2.2.2.1 t (by change t≤τ n ω; rw [hω]; exact ht.2)
    have hkill (he : (T ω:ℝ≥0∞)=(X ω).life) : (Y ω).life=s (T ω) := by
      rw [←hω,←hS]
      exact hy.2.2.2.2.2.2.2 hω he
    have hsc : ContinuousOn s (Icc 0 (T ω)) := by rw [←hω]; exact (p ω).image_clock.1
    have hsm : StrictMonoOn s (Icc 0 (T ω)) := by rw [←hω]; exact (p ω).image_clock.2.1
    have hscap : (s (T ω):ℝ≥0∞)≤(Y ω).life := by rw [←hω,←hS]; exact hcap
    obtain ⟨_,hbe,hterm,hsupp⟩ := ambient_reference_successful_cap hN hA hx hL hLi hRi hRx hK hφ
      (hX ω).1 (hWc ω) hy.1 (hYc ω).1 (hT ω) (hTl ω) (hbefore ω) (hterminal ω)
      hsc hsm (p ω).image_clock.2.2.1 hscap htrace hkill
    have heS : s (T ω)=S := by rw [←hω]; exact hS.symm
    obtain ⟨z,hzg,hzW,hz0,hzp,hzf,hzfr,hzpath,hztrace,hzlife,hzWcon,hzfull⟩ := hRecord
    refine ⟨p ω,Y ω,S,(B · ω),hy.1,hy.2.1,hy.2.2.1,hy.2.2.2.1,hcap,hyPath,hSread,?_,
      (hzfull hω).2,heS ▸ hbe,heS ▸ hterm,hsupp⟩
    intro t ht
    have h := hy.2.2.2.2.2.1 t ht
    simp only [hc₀] at h
    convert h using 1 <;> rfl
  filter_upwards [ae_all_iff.2 hAll] with ω hw
  obtain ⟨n,hn⟩ := (hCover ω).exists
  exact hn ▸ hw n hn

end IGBlueprint.Lib.N4_1
end


set_option autoImplicit false
noncomputable section
open Classical Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open IGBlueprint InteractingSLE QuantumZipper ConformalImage Zhan.Retarget InteractingSLE.ZhanGT4
namespace IGBlueprint.Lib.N4_1
open N61_1 Sec2 Sec2.Assembly2 InteractingSLE.Ito InteractingSLE.Ito.GenCont N2_2Ito N2_2Adapt N2_2Integrand N4_1Cut

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {β : ℝ≥0 → Ω → ℝ} {X : Ω → Stage}

/-! The actual full successful reference prefix, with its exact clock,
retained marks and physical stop. -/
def ambientLaunchReferenceWitness (N : Nest) (A : Launch) (q x L R : ℝ)
    {nL nR : ℕ} (eL : nL≤A.word.left.length) (eR : nR≤A.word.right.length)
    (a : Stage) (t : ℝ≥0) : Prop :=
  let K := H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)
  let φ := mapOut K
  let u := prefixWord A.word eL eR (initialRealChart (A.wall x) φ)
  let d₀ := recordImageValue (A.wall x) K (fun _ => 0) 0
  let G := targetPhysicalChart A x φ
  ∃ (p : ProtectedChartGeometry (fun r : ℝ => a.W r.toNNReal) t
    (A.wall x) (A.wall L) (A.wall R) K φ) (b : Stage) (S : ℝ≥0) (B : ℝ≥0 → ℝ),
  b.generated ∧ b.toDrive.frozen u ∧ b.W 0=0 ∧ 0<S ∧ (S:ℝ≥0∞)≤b.life ∧
  IsIntegratedSLEPath q u.xL u.xR u.ρL u.ρR b.W
    (fun i => b.toDrive.left u i) (fun i => b.toDrive.right u i) B b.life ∧
  (S:ℝ)=p.s (p.C t) ∧
  (∀ s≤S, b.W s=p.U s-d₀ ∧
    (∀ i : Fin u.left.length, b.toDrive.left u i s=
      chartImageForces t (p.s ∘ p.C)
        (fun z => canonicalChart (A.wall x) K a.W z.toNNReal)
        (fun z => retainedRecordForces A.word.xL A.word.xR (Fin.castLEEmb eL) (Fin.castLEEmb eR) a.W z.toNNReal)
        s (.inl (Fin.cast (prefixWord_left_length (w:=A.word) (hL:=eL) (hR:=eR) (g:=initialRealChart (A.wall x) φ)) i))-d₀) ∧
    (∀ i : Fin u.right.length, b.toDrive.right u i s=
      chartImageForces t (p.s ∘ p.C)
        (fun z => canonicalChart (A.wall x) K a.W z.toNNReal)
        (fun z => retainedRecordForces A.word.xL A.word.xR (Fin.castLEEmb eL) (Fin.castLEEmb eR) a.W z.toNNReal)
        s (.inr (Fin.cast (prefixWord_right_length (w:=A.word) (hL:=eL) (hR:=eR) (g:=initialRealChart (A.wall x) φ)) i))-d₀)) ∧
  referenceRecord N G b.path=A.segment N a.path ∧
  (∀ s<S, pt (b.η s)∉G '' N.inner.edge.trace) ∧
  ((S:ℝ≥0∞)=b.life ∨ pt (b.η S)∈G '' N.inner.edge.trace) ∧
  ((b.path.through (G '' N.inner.edge.trace)).trace⊆G '' closure (onSphere N.inner.inside))

set_option maxHeartbeats 2100000 in
theorem ambient_completed_launch_reference {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x L R : ℝ} (hx : x∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l≤L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x)
    (hl : A.wall L<0) (hr : 0<A.wall R)
    (hK : IsHPHull (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)))
    {q : ℝ} (hq : 0<q)
    {nL nR : ℕ} (eL : nL≤A.word.left.length) (eR : nR≤A.word.right.length)
    (hXL : ∀ i : Fin nL, A.word.xL (Fin.castLE eL i)∈Icc (A.wall L) 0)
    (hXR : ∀ i : Fin nR, A.word.xR (Fin.castLE eR i)∈Icc 0 (A.wall R))
    (hLo : ∀ i, i∉range (Fin.castLEEmb eL) → A.word.xL i≤A.wall L)
    (hRo : ∀ i, i∉range (Fin.castLEEmb eR) → A.wall R≤A.word.xR i)
    (hWord : (prefixWord A.word eL eR (initialRealChart (A.wall x)
      (mapOut (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside))))).ready)
    {h : Ω → HField} (hC : SignedCoupling q A.word P F X β h)
    (hXm : Measurable X) (r : RecordedDrive A.word X)
    {σ : Ω → ℝ≥0∞} (hσ : IsStoppingTime (driveInfo P A.word X r) σ)
    {Z : Ω → Curve}
    (hGood : ∀ᵐ ω ∂P, (X ω).generated ∧ (X ω).toDrive.frozen A.word ∧
      0<σ ω ∧ σ ω≠⊤ ∧ σ ω≤(X ω).life ∧ Z ω=A.segment N (X ω).path ∧
      (∀ t<(σ ω).toNNReal, pt ((X ω).η t)∉A.embed '' N.inner.edge.trace) ∧
      (σ ω=(X ω).life ∨ pt ((X ω).η (σ ω).toNNReal)∈A.embed '' N.inner.edge.trace))
    :
    ∀ᵐ ω ∂P, ambientLaunchReferenceWitness N A q x L R eL eR (X ω) (σ ω).toNNReal := by
  let K := H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)
  let φ := mapOut K
  have hE := hC.2.1.1
  obtain ⟨D,hD,hDa,hDgood⟩ := OnGood.exists_good
    (hGood.and (hE.2.2.2.2.and hE.1.1.cont))
  let P' := OnGood.onG P D
  haveI := OnGood.isProbabilityMeasure_onG hD hDa
  let F' := usualAugmentation (OnGood.filt (usualAugmentation F P) D) P'
  let X' (ω : D) := X ω.1
  let β' (t : ℝ≥0) (ω : D) := β t ω.1
  let T (ω : D) := (σ ω.1).toNNReal
  have hE' := Ito.isIntegratedSLEEvolution_usualAugmentation (OnGood.evolution_onG hD hDa
    (Ito.isIntegratedSLEEvolution_usualAugmentation hE))
  have hX' (ω : D) : (X' ω).generated ∧ (X' ω).toDrive.frozen A.word ∧ (X' ω).W 0=0 ∧ 0<(X' ω).life := by
    have h := hDgood ω.1 ω.2
    exact ⟨h.1.1,h.1.2.1,h.2.1.1,h.1.2.2.1.trans_le h.1.2.2.2.2.1⟩
  have hfin (ω : D) : σ ω.1≠⊤ := (hDgood ω.1 ω.2).1.2.2.2.1
  have hle (ω : D) : σ ω.1≤(X' ω).life := (hDgood ω.1 ω.2).1.2.2.2.2.1
  have hT (ω : D) : 0<T ω := ENNReal.toNNReal_pos (ne_of_gt (hDgood ω.1 ω.2).1.2.2.1) (hfin ω)
  have hTl (ω : D) : (T ω:ℝ≥0∞)≤(X' ω).life := by
    change ((σ ω.1).toNNReal:ℝ≥0∞)≤(X' ω).life
    rw [ENNReal.coe_toNNReal (hfin ω)]
    exact hle ω
  have hbefore (ω : D) : ∀ t<T ω, pt ((X' ω).η t)∉A.embed '' N.inner.edge.trace :=
    (hDgood ω.1 ω.2).1.2.2.2.2.2.2.1
  have hterminal (ω : D) : (T ω:ℝ≥0∞)=(X' ω).life ∨ pt ((X' ω).η (T ω))∈A.embed '' N.inner.edge.trace := by
    change ((σ ω.1).toNNReal:ℝ≥0∞)=(X' ω).life ∨ _
    rw [ENNReal.coe_toNNReal (hfin ω)]
    exact (hDgood ω.1 ω.2).1.2.2.2.2.2.2.2
  have hX'm : Measurable X' := hXm.comp measurable_subtype_coe
  have hFu : usualAugmentation F' P'=F' := ZhanGT4.A1Ref.usualAugmentation_idem _ _
  have hW := ambient_frozen_adapted hFu hE'.2.1
    (fun t => (N4_1Stage.measurable_W_at t).comp hX'm)
    (ae_of_all _ fun ω => ⟨(hX' ω).2.2.2,(hX' ω).2.1.1,fun t ht => ((hX' ω).2.1.2.2.2 t ht).1⟩)
  have hβc (ω : D) : Continuous (β' · ω) := (hDgood ω.1 ω.2).2.2
  have hT₀ := OnGood.isStoppingTime_filt (G:=D) (isStoppingTime_filt hC r hσ)
  have hTstop : IsStoppingTime F' (stopE T) := by
    have he : stopE T=fun ω : D => σ ω.1 := funext fun ω => ENNReal.coe_toNNReal (hfin ω)
    rw [he]
    exact fun t => Ito.le_usualAugmentation _ P' t _ (hT₀ t)
  have hφ : IsMapOut K φ := ConformalImage.isMapOut_mapOut hK
  have hp₀ (ω : D) : Nonempty (ProtectedChartGeometry (fun t : ℝ => (X' ω).W t.toNNReal) (T ω)
      (A.wall x) (A.wall L) (A.wall R) K φ) := by
    obtain ⟨_,_,_,hcap⟩ := actual_launch_record_stage hN hA (hX' ω).1 (hX' ω).2.1.1
      (hT ω) (hTl ω) (hbefore ω) (hterminal ω)
    exact generated_record_protection hN hA hx hL hLi hRi hRx (hX' ω).1 (hX' ω).2.1.1
      (hX' ω).2.2.1 (hT ω) (hTl ω) hcap hφ
  have hGlobal := ambient_launch_global_reference hN hA hx hL hLi hRi hRx hl hr hK hq eL eR hXL hXR hLo hRo hWord
    hFu hX'm hX' hE' (fun ω => (hDgood ω.1 ω.2).2.1) hT hTl hbefore hterminal hβc hTstop
    (fun ω => Classical.choice (hp₀ ω))
  apply (OnGood.ae_onG_iff hD hDa).1
  exact hGlobal

end IGBlueprint.Lib.N4_1
end


set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex QuantumZipper InteractingSLE ConformalImage Zhan.Retarget
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1

set_option maxHeartbeats 1000000 in
theorem ambient_prefix_stage_bank {T : ℝ≥0} {a l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}
    {q : ℝ} (A B : Stage) (w : Word) {nL nR : ℕ}
    (eL : nL≤w.left.length) (eR : nR≤w.right.length) (g : ℝ → ℝ)
    {β B₀ : ℝ≥0 → ℝ}
    (hA : IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR A.W (fun i => A.toDrive.left w i)
      (fun j => A.toDrive.right w j) β A.life)
    (hW : Continuous A.W) (hW0 : A.W 0=0)
    (p : ProtectedChartGeometry (Ito.rpath A.W) T a l r K φ)
    (hT : 0<T) (hl : l<0) (hr : 0<r) (hra : r<a) (hK : IsHPHull K) (hφ : IsMapOut K φ)
    (hXL : ∀ i : Fin nL, w.xL (Fin.castLE eL i)∈Icc l 0)
    (hXR : ∀ i : Fin nR, w.xR (Fin.castLE eR i)∈Icc 0 r)
    (hLo : ∀ i,i∉range (Fin.castLEEmb eL) → w.xL i<l)
    (hRo : ∀ i,i∉range (Fin.castLEEmb eR) → r<w.xR i)
    (hLc : ∀ i, Continuous (A.toDrive.left w i))
    (hRc : ∀ i, Continuous (A.toDrive.right w i))
    (d : ℝ) {a₀ : ℂ → ℝ}
    (ha₀c : ContinuousOn a₀ (H∩(Sec7.targetChange a) ⁻¹' Kᶜ))
    (ha₀ : ∀ z∈H∩(Sec7.targetChange a) ⁻¹' Kᶜ, ArgOf (a₀ z) (deriv (φ ∘ Sec7.targetChange a) z))
    (ha₀lim : Tendsto a₀ (𝓝[H] (l:ℂ)) (𝓝 0))
    {S : ℝ≥0} (hS : 0<S) (hclock : (S:ℝ)=p.s (p.C T))
    (hTl : (T:ℝ≥0∞)≤A.life) (hSl : (S:ℝ≥0∞)≤B.life)
    (hBW : ∀ u ≤ S, B.W u=p.U u-d)
    (hfA : A.toDrive.frozen w) :
    let v := prefixWord w eL eR g
    let Lcast := Fin.cast (prefixWord_left_length (w:=w) (hL:=eL) (hR:=eR) (g:=g))
    let Rcast := Fin.cast (prefixWord_right_length (w:=w) (hL:=eL) (hR:=eR) (g:=g))
    let X := fun t : ℝ => retainedRecordForces w.xL w.xR (Fin.castLEEmb eL) (Fin.castLEEmb eR) A.W t.toNNReal
    IsIntegratedSLEPath q v.xL v.xR v.ρL v.ρR B.W (fun i => B.toDrive.left v i)
      (fun j => B.toDrive.right v j) B₀ B.life →
    B.toDrive.frozen v →
    (∀ i u, u ≤ S → B.toDrive.left v i u=chartImageForces T (p.s ∘ p.C)
      (fun t => canonicalChart a K A.W t.toNNReal) X u (.inl (Lcast i))-d) →
    (∀ i u, u ≤ S → B.toDrive.right v i u=chartImageForces T (p.s ∘ p.C)
      (fun t => canonicalChart a K A.W t.toNNReal) X u (.inr (Rcast i))-d) →
    ∀ y : ℝ, y+A.W T∈Icc (gmap (Ito.rpath A.W) T l).re (gmap (Ito.rpath A.W) T r).re →
      Tendsto (centeredMeanDiscrepancy q A B w v T S (fun z => φ (Sec7.targetChange a z)-(d:ℂ)) a₀)
        (𝓝[H] (y:ℂ)) (𝓝 0) := by
  intro v Lcast Rcast X hB hfB hVL hVR
  let lEmb : Fin v.left.length ↪ Fin w.left.length :=
    Fin.castLEEmb ((prefixWord_left_length (w:=w) (hL:=eL) (hR:=eR) (g:=g)).symm ▸ eL)
  let rEmb : Fin v.right.length ↪ Fin w.right.length :=
    Fin.castLEEmb ((prefixWord_right_length (w:=w) (hL:=eL) (hR:=eR) (g:=g)).symm ▸ eR)
  have hle (i : Fin v.left.length) : lEmb i=Fin.castLE eL (Lcast i) := Fin.ext rfl
  have hre (i : Fin v.right.length) : rEmb i=Fin.castLE eR (Rcast i) := Fin.ext rfl
  have hlrange : range lEmb=range (Fin.castLEEmb eL) := by
    ext i
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨Lcast j,(hle j).symm⟩
    · rintro ⟨j,rfl⟩
      let k : Fin v.left.length := Fin.cast (prefixWord_left_length (w:=w) (hL:=eL) (hR:=eR) (g:=g)).symm j
      exact ⟨k,Fin.ext rfl⟩
  have hrrange : range rEmb=range (Fin.castLEEmb eR) := by
    ext i
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨Rcast j,(hre j).symm⟩
    · rintro ⟨j,rfl⟩
      let k : Fin v.right.length := Fin.cast (prefixWord_right_length (w:=w) (hL:=eL) (hR:=eR) (g:=g)).symm j
      exact ⟨k,Fin.ext rfl⟩
  obtain ⟨_,_,hρL,hρR⟩ := prefixWord_coordinates (w:=w) eL eR g
  have hweightL (i : Fin v.left.length) : v.ρL i=w.ρL (lEmb i) := by rw [hρL,hle]
  have hweightR (i : Fin v.right.length) : v.ρR i=w.ρR (rEmb i) := by rw [hρR,hre]
  obtain ⟨hLe,hRe⟩ := stopped_force_read hA hW hLc hRc hT hTl hW (fun _ _ => rfl)
  obtain ⟨hretL,hretR,δ,hδ,hgapL,hgapR⟩ := ambient_record_force_bounds A w v hW hW0 p hl hr lEmb rEmb
    (fun i => by rw [hle]; exact hXL (Lcast i)) (fun i => by rw [hre]; exact hXR (Rcast i))
    (fun i hi => (hLo i (hlrange ▸ hi)).le) (fun i hi => (hRo i (hrrange ▸ hi)).le)
    (fun i t ht => hLe i ⟨bot_le,ht⟩) (fun i t ht => hRe i ⟨bot_le,ht⟩)
  have hXl (i : Fin v.left.length) (t : ℝ) (ht : t∈Icc 0 (T:ℝ)) :
      X t (.inl (Lcast i))=A.toDrive.left w (lEmb i) t.toNNReal := by
    rw [hLe (lEmb i) ⟨bot_le,Real.toNNReal_le_iff_le_coe.2 ht.2⟩,hle]
    rfl
  have hXr (i : Fin v.right.length) (t : ℝ) (ht : t∈Icc 0 (T:ℝ)) :
      X t (.inr (Rcast i))=A.toDrive.right w (rEmb i) t.toNNReal := by
    rw [hRe (rEmb i) ⟨bot_le,Real.toNNReal_le_iff_le_coe.2 ht.2⟩,hre]
    rfl
  have hWc := hW.comp continuous_real_toNNReal
  have hWz : Ito.rpath A.W 0=0 := by simpa [Ito.rpath] using hW0
  have hTI : (T:ℝ)∈Icc 0 (T:ℝ) := ⟨T.coe_nonneg,le_rfl⟩
  have hreads := p.record_image_reads hW hW0 hl hr hra hK hφ w.xL w.xR (Fin.castLEEmb eL) (Fin.castLEEmb eR) T le_rfl
  have hBS : B.W S=(canonicalChart a K A.W T (A.W T:ℂ)).re-d := by
    have he := hreads.2.1
    change recordImageValue a K A.W T=p.U (p.s (p.C T)) at he
    rw [←hclock] at he
    rw [hBW S le_rfl,←he] <;> rfl
  have hBL (i : Fin v.left.length) :
      canonicalChart a K A.W T (A.toDrive.left w (lEmb i) T:ℂ)=
        ((B.toDrive.left v i S+d:ℝ):ℂ) := by
    have he := hreads.2.2 (.inl (Lcast i))
    change recordImageMark a K w.xL w.xR (Fin.castLEEmb eL) (Fin.castLEEmb eR) A.W T (.inl (Lcast i)) =
      chartImageForces T (p.s ∘ p.C) (fun t => canonicalChart a K A.W t.toNNReal) X (p.s (p.C T)) (.inl (Lcast i)) at he
    rw [←hclock] at he
    have ht := hVL i S le_rfl
    rw [←he] at ht
    have hXeq := hXl i T hTI
    unfold X at hXeq
    rw [Real.toNNReal_coe] at hXeq
    unfold recordImageMark at ht
    rw [hXeq] at ht
    have hreal := (p.contact hWc hWz hl hr hra hK hφ ((hLc (lEmb i)).comp continuous_real_toNNReal) (hretL i)).2.2.1 T hTI
    apply Complex.ext
    · simp only [ofReal_re]
      linarith
    · simpa only [Ito.rpath,Function.comp_apply,Real.toNNReal_coe,ofReal_im] using hreal
  have hBR (i : Fin v.right.length) :
      canonicalChart a K A.W T (A.toDrive.right w (rEmb i) T:ℂ)=
        ((B.toDrive.right v i S+d:ℝ):ℂ) := by
    have he := hreads.2.2 (.inr (Rcast i))
    change recordImageMark a K w.xL w.xR (Fin.castLEEmb eL) (Fin.castLEEmb eR) A.W T (.inr (Rcast i)) =
      chartImageForces T (p.s ∘ p.C) (fun t => canonicalChart a K A.W t.toNNReal) X (p.s (p.C T)) (.inr (Rcast i)) at he
    rw [←hclock] at he
    have ht := hVR i S le_rfl
    rw [←he] at ht
    have hXeq := hXr i T hTI
    unfold X at hXeq
    rw [Real.toNNReal_coe] at hXeq
    unfold recordImageMark at ht
    rw [hXeq] at ht
    have hreal := (p.contact hWc hWz hl hr hra hK hφ ((hRc (rEmb i)).comp continuous_real_toNNReal) (hretR i)).2.2.1 T hTI
    apply Complex.ext
    · simp only [ofReal_re]
      linarith
    · simpa only [Ito.rpath,Function.comp_apply,Real.toNNReal_coe,ofReal_im] using hreal
  obtain ⟨hremoteL,hremoteR⟩ := terminal_remote_force_bounds hfA hA hT hTl hl hr p.leftFlow p.rightFlow
  obtain ⟨hoA,_,_⟩ := terminal_force_order hfA hA hT hTl
  obtain ⟨hoB,_,_⟩ := terminal_force_order hfB hB hS hSl
  exact p.centered_terminal_mean_limit hW hW0 hT hl hr hra hK hφ ha₀c ha₀ ha₀lim q w v lEmb rEmb
    hweightL hweightR hclock d hBW hBS hBL hBR
    (fun i => by
      change A.toDrive.left w (lEmb i) T∈Icc (gmap (Ito.rpath A.W) T l).re (gmap (Ito.rpath A.W) T r).re
      simpa only [Real.toNNReal_coe] using hretL i T hTI)
    (fun i => by
      change A.toDrive.right w (rEmb i) T∈Icc (gmap (Ito.rpath A.W) T l).re (gmap (Ito.rpath A.W) T r).re
      simpa only [Real.toNNReal_coe] using hretR i T hTI)
    (fun i hi => hremoteL i (hLo i (hlrange ▸ hi))) (fun i hi => hremoteR i (hRo i (hrrange ▸ hi))) hoA hoB

end IGBlueprint.Lib.N4_1
end


/-! A countable measurable certificate records uniform smallness of the
active mean profile near a compact interval of surviving real boundary. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric Complex
namespace IGBlueprint.Lib.N4_1

def ambientBankStrip (a b ε : ℝ) : Set ℂ :=
  {z | a-ε<z.re ∧ z.re<b+ε ∧ 0<z.im ∧ z.im<ε}

def ambientBankCertificate (D : ℕ → ℂ) (a b : ℝ) (f : ℂ → ℝ) : Prop :=
  ∀ n : ℕ, ∃ m : ℕ, ∀ k : ℕ,
    D k∈ambientBankStrip a b (1/((m:ℝ)+1)) → |f (D k)|≤1/((n:ℝ)+1)

theorem ambient_bank_certificate_measurable_at_probes {Y : Type} [MeasurableSpace Y] {a b : Y → ℝ}
    (ha : Measurable a) (hb : Measurable b) {f : Y × ℂ → ℝ} (D : ℕ → ℂ)
    (hf : ∀ k, Measurable (fun y => f (y,D k))) :
    MeasurableSet {y | ambientBankCertificate D (a y) (b y) (fun z => f (y,z))} := by
  have hm (m k : ℕ) : MeasurableSet {y | D k∈ambientBankStrip (a y) (b y) (1/((m:ℝ)+1))} := by
    unfold ambientBankStrip
    exact (measurableSet_lt (ha.sub_const _) measurable_const).inter
      ((measurableSet_lt measurable_const (hb.add_const _)).inter
        ((measurableSet_lt (measurable_const (a:=(0:ℝ))) (measurable_const (a:=(D k).im))).inter
          (measurableSet_lt (measurable_const (a:=(D k).im)) measurable_const)))
  have hc (n m k : ℕ) : MeasurableSet {y | D k∈ambientBankStrip (a y) (b y) (1/((m:ℝ)+1)) →
      |f (y,D k)|≤1/((n:ℝ)+1)} := by
    have hbound : MeasurableSet {y | |f (y,D k)|≤1/((n:ℝ)+1)} :=
      measurableSet_le ((continuous_abs.measurable.comp (hf k))) measurable_const
    have he : {y | D k∈ambientBankStrip (a y) (b y) (1/((m:ℝ)+1)) →
        |f (y,D k)|≤1/((n:ℝ)+1)} =
        {y | D k∈ambientBankStrip (a y) (b y) (1/((m:ℝ)+1))}ᶜ ∪
          {y | |f (y,D k)|≤1/((n:ℝ)+1)} := by
      ext y
      simp only [mem_setOf_eq,mem_union,mem_compl_iff]
      tauto
    rw [he]
    exact (hm m k).compl.union hbound
  have he : {y | ambientBankCertificate D (a y) (b y) (fun z => f (y,z))}=
    ⋂ n : ℕ, ⋃ m : ℕ, ⋂ k : ℕ, {y | D k∈ambientBankStrip (a y) (b y) (1/((m:ℝ)+1)) →
      |f (y,D k)|≤1/((n:ℝ)+1)} := by
    ext y
    simp [ambientBankCertificate]
  rw [he]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => MeasurableSet.iInter (hc n m)

theorem ambient_bank_certificate_measurable {Y : Type} [MeasurableSpace Y] {a b : Y → ℝ}
    (ha : Measurable a) (hb : Measurable b) {f : Y × ℂ → ℝ} (hf : Measurable f) (D : ℕ → ℂ) :
    MeasurableSet {y | ambientBankCertificate D (a y) (b y) (fun z => f (y,z))} :=
  ambient_bank_certificate_measurable_at_probes ha hb D (fun _ => hf.comp (measurable_id.prodMk measurable_const))

theorem ambient_bank_uniform_bound_of_limits {a b : ℝ} (hab : a≤b) {f : ℂ → ℝ}
    (hlim : ∀ x∈Icc a b, Tendsto f (𝓝[H] (x:ℂ)) (𝓝 0)) :
    ∀ n : ℕ, ∃ m : ℕ, ∀ z∈ambientBankStrip a b (1/((m:ℝ)+1)), |f z|≤1/((n:ℝ)+1) := by
  intro n
  let ε := 1/((n:ℝ)+1)
  have hε : 0<ε := by positivity
  let K : Set ℂ := Complex.ofReal '' Icc a b
  let O := ⋃ (x : ℝ) (_ : x∈Icc a b) (r : ℝ) (_ : ∀ z∈ball (x:ℂ) r∩H, |f z|≤ε), ball (x:ℂ) r
  have hKO : K⊆O := by
    rintro _ ⟨x,hx,rfl⟩
    have hh : {z | |f z|≤ε}∈𝓝[H] (x:ℂ) := by
      have h := (hlim x hx).eventually (Icc_mem_nhds (neg_lt_zero.2 hε) hε)
      exact h.mono fun z hz => abs_le.2 hz
    obtain ⟨r,hr,hsub⟩ := Metric.mem_nhdsWithin_iff.1 hh
    exact mem_iUnion.2 ⟨x,mem_iUnion.2 ⟨hx,mem_iUnion.2 ⟨r,mem_iUnion.2 ⟨hsub,mem_ball_self hr⟩⟩⟩⟩
  have hO : IsOpen O := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball
  obtain ⟨δ,hδ,hδsub⟩ := ((isCompact_Icc : IsCompact (Icc a b)).image Complex.continuous_ofReal).exists_thickening_subset_open hO hKO
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt (show 0<δ/2 from half_pos hδ)
  refine ⟨m,fun z hk => ?_⟩
  let x := max a (min z.re b)
  have hx : x∈Icc a b := ⟨le_max_left _ _,max_le hab (min_le_right _ _)⟩
  have hzx : |z.re-x|<1/((m:ℝ)+1) := by
    unfold x
    rcases le_total z.re a with h|h
    · rw [min_eq_left (h.trans hab),max_eq_left h,abs_of_nonpos (sub_nonpos.2 h)]
      have h := hk.1
      change a-1/((m:ℝ)+1)<z.re at h
      linarith
    · rcases le_total z.re b with h'|h'
      · rw [min_eq_left h',max_eq_right h,sub_self,abs_zero]
        positivity
      · rw [min_eq_right h',max_eq_right hab,abs_of_nonneg (sub_nonneg.2 h')]
        have h := hk.2.1
        change z.re<b+1/((m:ℝ)+1) at h
        linarith
  have him : |z.im|<1/((m:ℝ)+1) := by
    rw [abs_of_pos (show 0<z.im from hk.2.2.1)]
    exact hk.2.2.2
  have hdist : dist z (x:ℂ)<δ := by
    rw [dist_eq_norm]
    have he := Complex.norm_le_abs_re_add_abs_im (z-(x:ℂ))
    simp only [sub_re,ofReal_re,sub_im,ofReal_im,sub_zero] at he
    linarith
  have hzO := hδsub (Metric.mem_thickening_iff.2 ⟨(x:ℂ),⟨x,hx,rfl⟩,hdist⟩)
  obtain ⟨x',hx',r,hr,hmem⟩ := by
    simpa only [O,mem_iUnion] using hzO
  exact hr z ⟨hmem,hk.2.2.1⟩

theorem ambient_bank_certificate_of_limits (D : ℕ → ℂ) {a b : ℝ} (hab : a≤b) {f : ℂ → ℝ}
    (hlim : ∀ x∈Icc a b, Tendsto f (𝓝[H] (x:ℂ)) (𝓝 0)) : ambientBankCertificate D a b f := by
  intro n
  obtain ⟨m,hm⟩ := ambient_bank_uniform_bound_of_limits hab hlim n
  exact ⟨m,fun k => hm (D k)⟩

theorem ambient_bank_limits_of_certificate {D : ℕ → ℂ} (hD : DenseRange D)
    {a b : ℝ} {f : ℂ → ℝ} (hcert : ambientBankCertificate D a b f)
    {x : ℝ} (hx : x∈Icc a b) {U : Set ℂ} (hU : IsOpen U) (hxU : (x:ℂ)∈U)
    (hcont : ContinuousOn f (U∩H)) :
    Tendsto f (𝓝[H] (x:ℂ)) (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨m,hm⟩ := hcert n
  let S := ambientBankStrip a b (1/((m:ℝ)+1))
  have hS : IsOpen S := (isOpen_lt continuous_const continuous_re).inter
    ((isOpen_lt continuous_re continuous_const).inter ((isOpen_lt continuous_const continuous_im).inter
      (isOpen_lt continuous_im continuous_const)))
  have hSH : S⊆H := fun z hz => hz.2.2.1
  have hS' : S∩U⊆closure ((S∩U)∩range D) := hD.open_subset_closure_inter (hS.inter hU)
  have hbound : ∀ z∈S∩U, |f z|≤1/((n:ℝ)+1) := by
    have hSub : S∩U⊆U∩H := fun z hz => ⟨hz.2,hSH hz.1⟩
    intro z hz
    have hh : EqOn (fun z => max (|f z|-1/((n:ℝ)+1)) 0) (fun _ => (0:ℝ)) ((S∩U)∩range D) := by
      rintro _ ⟨hz,⟨k,rfl⟩⟩
      exact max_eq_right (sub_nonpos.2 (hm k hz.1))
    have hc : ContinuousOn (fun z => max (|f z|-1/((n:ℝ)+1)) 0) (S∩U) :=
      continuous_max.comp_continuousOn (((hcont.mono hSub).abs.sub continuousOn_const).prodMk continuousOn_const)
    have hread := hh.of_subset_closure hc continuousOn_const inter_subset_left hS' hz
    exact sub_nonpos.1 (le_max_left _ _ |>.trans_eq hread)
  have hxstrip : {z : ℂ | a-1/((m:ℝ)+1)<z.re ∧ z.re<b+1/((m:ℝ)+1) ∧ z.im<1/((m:ℝ)+1)} ∈ 𝓝 (x:ℂ) := by
    apply ((isOpen_lt continuous_const continuous_re).inter
      ((isOpen_lt continuous_re continuous_const).inter (isOpen_lt continuous_im continuous_const))).mem_nhds
    have hpos : 0<(1:ℝ)/((m:ℝ)+1) := by positivity
    change a-1/((m:ℝ)+1)<(x:ℂ).re ∧ (x:ℂ).re<b+1/((m:ℝ)+1) ∧ (x:ℂ).im<1/((m:ℝ)+1)
    exact ⟨by simpa only [ofReal_re] using (sub_lt_self _ hpos).trans_le hx.1,
      by simpa only [ofReal_re] using hx.2.trans_lt (lt_add_of_pos_right _ hpos),by simpa only [ofReal_im] using hpos⟩
  have hxU' : U∈𝓝[H] (x:ℂ) := nhdsWithin_le_nhds (hU.mem_nhds hxU)
  filter_upwards [nhdsWithin_le_nhds hxstrip,self_mem_nhdsWithin,hxU'] with z hz hzH hzU
  have hzS : z∈S := ⟨hz.1,hz.2.1,hzH,hz.2.2⟩
  rw [Real.dist_eq,sub_zero]
  exact (hbound z ⟨hzS,hzU⟩).trans_lt hn

end IGBlueprint.Lib.N4_1
end


/-! Bank probes can be chosen at fixed physical points. The paired
harmonic profile is continuous on the common active domain, so the
two countable probe bounds extend to the full open intersection. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex
namespace IGBlueprint.Lib.N4_1

def ambientPhysicalBankGrid (D : ℕ → ℂ) (J : Set ℂ) (a b : ℝ)
    (G : ℂ → ℂ) (f : ℂ → ℝ) : Prop :=
  ∀ n : ℕ, ∃ m : ℕ, ∀ k : ℕ, D k∈J →
    G (D k)∈ambientBankStrip a b (1/((m:ℝ)+1)) → |f (D k)|≤1/((n:ℝ)+1)

theorem ambient_physical_bank_grid_measurable {Y : Type} [MeasurableSpace Y]
    (D : ℕ → ℂ) (J : Set ℂ) {a b : Y → ℝ} (ha : Measurable a) (hb : Measurable b)
    {G : Y → ℂ → ℂ} {f : Y → ℂ → ℝ}
    (hG : ∀ k, Measurable (fun y => G y (D k))) (hf : ∀ k, Measurable (fun y => f y (D k))) :
    MeasurableSet {y | ambientPhysicalBankGrid D J (a y) (b y) (G y) (f y)} := by
  have hm (m k : ℕ) : MeasurableSet
      {y | G y (D k)∈ambientBankStrip (a y) (b y) (1/((m:ℝ)+1))} := by
    unfold ambientBankStrip
    exact (measurableSet_lt (ha.sub_const _) (measurable_re.comp (hG k))).inter
      ((measurableSet_lt (measurable_re.comp (hG k)) (hb.add_const _)).inter
        ((measurableSet_lt measurable_const (measurable_im.comp (hG k))).inter
          (measurableSet_lt (measurable_im.comp (hG k)) measurable_const)))
  have hc (n m k : ℕ) : MeasurableSet {y | D k∈J →
      G y (D k)∈ambientBankStrip (a y) (b y) (1/((m:ℝ)+1)) → |f y (D k)|≤1/((n:ℝ)+1)} := by
    by_cases h : D k∈J
    · simp only [h,true_implies]
      have he : {y | G y (D k)∈ambientBankStrip (a y) (b y) (1/((m:ℝ)+1)) →
          |f y (D k)|≤1/((n:ℝ)+1)} =
        {y | G y (D k)∈ambientBankStrip (a y) (b y) (1/((m:ℝ)+1))}ᶜ ∪
          {y | |f y (D k)|≤1/((n:ℝ)+1)} := by ext y; simp only [mem_setOf_eq,mem_union,mem_compl_iff]; tauto
      rw [he]
      exact (hm m k).compl.union (measurableSet_le (continuous_abs.measurable.comp (hf k)) measurable_const)
    · simp [h]
  have he : {y | ambientPhysicalBankGrid D J (a y) (b y) (G y) (f y)} =
      ⋂ n : ℕ, ⋃ m : ℕ, ⋂ k : ℕ, {y | D k∈J →
        G y (D k)∈ambientBankStrip (a y) (b y) (1/((m:ℝ)+1)) → |f y (D k)|≤1/((n:ℝ)+1)} := by
    ext y
    simp [ambientPhysicalBankGrid]
  rw [he]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => MeasurableSet.iInter (hc n m)

theorem ambient_physical_bank_grid_of_limits (D : ℕ → ℂ) {J : Set ℂ} {a b : ℝ}
    (hab : a≤b) {G : ℂ → ℂ} {f g : ℂ → ℝ}
    (hread : ∀ z∈J, G z∈H → f z= -g (G z))
    (hlim : ∀ x∈Icc a b, Tendsto g (𝓝[H] (x:ℂ)) (𝓝 0)) :
    ambientPhysicalBankGrid D J a b G f := by
  intro n
  obtain ⟨m,hm⟩ := ambient_bank_uniform_bound_of_limits hab hlim n
  refine ⟨m,fun k hk hG => ?_⟩
  rw [hread _ hk hG.2.2.1,abs_neg]
  exact hm _ hG

theorem ambient_physical_pair_grid_bound {D : ℕ → ℂ} (hD : DenseRange D)
    {U J₁ J₂ : Set ℂ} (hU : IsOpen U) (hJ₁ : U⊆J₁) (hJ₂ : U⊆J₂)
    {a₁ b₁ a₂ b₂ : ℝ} {G₁ G₂ : ℂ → ℂ} {f₁ f₂ δ : ℂ → ℝ}
    (hG₁ : ContinuousOn G₁ U) (hG₂ : ContinuousOn G₂ U)
    (hδ : ContinuousOn δ U) (he : ∀ z∈U, δ z=f₂ z-f₁ z)
    (hc₁ : ambientPhysicalBankGrid D J₁ a₁ b₁ G₁ f₁)
    (hc₂ : ambientPhysicalBankGrid D J₂ a₂ b₂ G₂ f₂) :
    ∀ n : ℕ, ∃ m₁ m₂ : ℕ, ∀ z∈U,
      G₁ z∈ambientBankStrip a₁ b₁ (1/((m₁:ℝ)+1)) →
      G₂ z∈ambientBankStrip a₂ b₂ (1/((m₂:ℝ)+1)) → |δ z|≤2/((n:ℝ)+1) := by
  intro n
  obtain ⟨m₁,hm₁⟩ := hc₁ n
  obtain ⟨m₂,hm₂⟩ := hc₂ n
  let S₁ := ambientBankStrip a₁ b₁ (1/((m₁:ℝ)+1))
  let S₂ := ambientBankStrip a₂ b₂ (1/((m₂:ℝ)+1))
  have hopen (a b ε : ℝ) : IsOpen (ambientBankStrip a b ε) :=
    (isOpen_lt continuous_const continuous_re).inter
      ((isOpen_lt continuous_re continuous_const).inter ((isOpen_lt continuous_const continuous_im).inter
        (isOpen_lt continuous_im continuous_const)))
  let O := U∩G₁ ⁻¹' S₁∩G₂ ⁻¹' S₂
  have hO : IsOpen O := (hG₂.mono inter_subset_left).isOpen_inter_preimage
    (hG₁.isOpen_inter_preimage hU (hopen _ _ _)) (hopen _ _ _)
  have hD' : O⊆closure (O∩range D) := hD.open_subset_closure_inter hO
  have hsmall : EqOn (fun z => max (|δ z|-2/((n:ℝ)+1)) 0) (fun _ => (0:ℝ)) (O∩range D) := by
    rintro _ ⟨hz,⟨k,rfl⟩⟩
    have h₁ := hm₁ k (hJ₁ hz.1.1) hz.1.2
    have h₂ := hm₂ k (hJ₂ hz.1.1) hz.2
    apply max_eq_right
    rw [he _ hz.1.1]
    exact sub_nonpos.2 ((abs_sub _ _).trans ((add_le_add h₂ h₁).trans_eq (by ring)))
  have hc : ContinuousOn (fun z => max (|δ z|-2/((n:ℝ)+1)) 0) O :=
    continuous_max.comp_continuousOn (((hδ.mono (inter_subset_left.trans inter_subset_left)).abs.sub continuousOn_const).prodMk continuousOn_const)
  refine ⟨m₁,m₂,fun z hz h₁ h₂ => ?_⟩
  have h := hsmall.of_subset_closure hc continuousOn_const inter_subset_left hD' ⟨⟨hz,h₁⟩,h₂⟩
  exact sub_nonpos.1 ((le_max_left _ _).trans_eq h)

end IGBlueprint.Lib.N4_1
end


set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex QuantumZipper InteractingSLE ConformalImage
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open InteractingSLE.ZhanGT4 (stepC tendsto_stepC)

def ambientRecordPassive {Y : Type} (R : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)) (d : Y) (a : ℝ) : ℝ :=
  let T := (R d).1.toNNReal
  (R d).2 T+limUnder atTop (fun n : ℕ =>
    (ambientLiveForward (fun t (_ : Unit) => (R d).2 t) () ((a:ℂ)+stepC n*I) T).re)

theorem ambient_record_passive_measurable {Y : Type} [MeasurableSpace Y]
    {R : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)} (hR : Measurable R) (hRc : ∀ d, Continuous (R d).2) (a : ℝ) :
    Measurable (fun d => ambientRecordPassive R d a) := by
  let W (t : ℝ≥0) (d : Y) := (R d).2 t
  let T (d : Y) := (R d).1.toNNReal
  have hm (t : ℝ≥0) : Measurable (W t) := (measurable_pi_apply t).comp hR.snd
  have hT : Measurable T := ENNReal.measurable_toNNReal.comp hR.fst
  have hWm : Measurable (fun d => W (T d) d) :=
    (measurable_uncurry_of_continuous_of_measurable hRc hm).comp (hT.prodMk measurable_id)
  have hF := ambient_live_forward_joint hm hRc
  refine hWm.add (StronglyMeasurable.limUnder (l:=atTop) (f:=fun n d =>
    (ambientLiveForward W d ((a:ℂ)+stepC n*I) (T d)).re) ?_).measurable
  intro n
  exact (Complex.measurable_re.comp (hF.comp ((NNReal.continuous_coe.measurable.comp hT).prodMk
    (measurable_const.prodMk measurable_id)))).stronglyMeasurable

theorem ambient_record_passive_read {Y : Type} {R : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)} {d : Y}
    (hW : Continuous (R d).2) {a : ℝ} {u : ℝ → ℂ}
    (hu : IsForwardSol (Ito.rpath (R d).2) (a:ℂ) (R d).1.toNNReal u) :
    ambientRecordPassive R d a=(gmap (Ito.rpath (R d).2) (R d).1.toNNReal a).re := by
  let T := (R d).1.toNNReal
  let W := Ito.rpath (R d).2
  let z (n : ℕ) : ℂ := (a:ℂ)+stepC n*I
  have hWc : Continuous W := hW.comp continuous_real_toNNReal
  obtain ⟨δ,hδ,hlow⟩ := exists_two_mul_le_norm_of_isForwardSol T.coe_nonneg hu
  have hz : Tendsto z atTop (𝓝 (a:ℂ)) := by
    simpa only [z,zero_mul,add_zero] using (tendsto_stepC.mul_const I).const_add (a:ℂ)
  have hzH (n : ℕ) : z n∈H := by
    change 0<(z n).im
    simp only [z,add_im,ofReal_im,mul_im,stepC,ofReal_re,I_im,mul_one,I_re,mul_zero,zero_add,add_zero]
    positivity
  have hnear : ∀ᶠ n in atTop, z n∉fwdHull W T := by
    have hlim : Tendsto (fun n => ‖z n-(a:ℂ)‖*Real.exp (2/δ^2*(T:ℝ))) atTop (𝓝 0) := by
      simpa only [sub_self,norm_zero,zero_mul] using ((hz.sub_const (a:ℂ)).norm.mul_const (Real.exp (2/δ^2*(T:ℝ))))
    filter_upwards [hlim.eventually_lt_const hδ] with n hn
    exact not_mem_fwdHull_of_isForwardSol hWc hu hδ hlow (hzH n) hn
  have hEq : (fun n => (ambientLiveForward (fun t (_ : Unit) => (R d).2 t) () (z n) T).re)=ᶠ[atTop]
      (fun n => (fwdMap W T (z n)).re) := by
    filter_upwards [hnear] with n hn
    unfold ambientLiveForward
    rw [max_eq_left T.coe_nonneg,if_pos ⟨hzH n,hn⟩]
  have hlim : Tendsto (fun n => (fwdMap W T (z n)).re) atTop (𝓝 (u T).re) :=
    (continuous_re.tendsto _).comp ((tendsto_fwdMap_of_isForwardSol hWc T.coe_nonneg hu).comp
      (tendsto_nhdsWithin_iff.2 ⟨hz,Eventually.of_forall hzH⟩))
  unfold ambientRecordPassive
  change (R d).2 T+limUnder atTop (fun n => (ambientLiveForward (fun t (_ : Unit) => (R d).2 t) () (z n) T).re)=_
  rw [(hlim.congr' hEq.symm).limUnder_eq,gmap,fwdMap_eq_of_isForwardSol hWc hu ⟨T.coe_nonneg,le_rfl⟩,add_re,ofReal_re]
  change (R d).2 T+(u T).re=(u T).re+(R d).2 (T:ℝ).toNNReal
  rw [Real.toNNReal_coe,add_comm]

end IGBlueprint.Lib.N4_1
end


/-! All physical grid quantities are Borel reads of the two frozen
physical records. The active chart is read only at fixed physical
probe points, with zero on swallowed points. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory QuantumZipper InteractingSLE
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1

def ambientRecordLiveForward {Y : Type} (R : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)) (d : Y) (z : ℂ) : ℂ :=
  ambientLiveForward (fun t d => (R d).2 t) d z (R d).1.toNNReal

set_option maxHeartbeats 1000000 in
theorem ambient_record_live_forward_measurable {Y : Type} [MeasurableSpace Y]
    {R : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)} (hR : Measurable R) (hRc : ∀ d, Continuous (R d).2) (z : ℂ) :
    Measurable (fun d : Y => ambientRecordLiveForward R d z) := by
  let W (t : ℝ≥0) (d : Y) := (R d).2 t
  let T (d : Y) := (R d).1.toNNReal
  have hm (t : ℝ≥0) : Measurable (W t) := (measurable_pi_apply t).comp hR.snd
  have hT : Measurable T := ENNReal.measurable_toNNReal.comp hR.fst
  have hF := ambient_live_forward_joint hm hRc
  have hmap : Measurable (fun d : Y => ((T d:ℝ),(z,d))) :=
    (NNReal.continuous_coe.measurable.comp hT).prodMk (measurable_const.prodMk measurable_id)
  change Measurable (fun d : Y => ambientLiveForward W d z (T d))
  have hcomp := hF.comp hmap
  simpa only [Function.comp_def] using hcomp

set_option maxHeartbeats 1000000 in
theorem ambient_record_physical_bank_grid_measurable {Y : Type} [MeasurableSpace Y]
    {q : ℝ} {w v : Word} {R₁ R₂ : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)}
    (hR₁ : Measurable R₁) (hR₂ : Measurable R₂)
    (hc₁ : ∀ d, Continuous (R₁ d).2) (hc₂ : ∀ d, Continuous (R₂ d).2)
    {J : Set ℂ} (hJ : MeasurableSet J) {ψ : ℂ → ℂ} (hψ : Measurable ψ)
    {a₀ : ℂ → ℝ} (ha₀ : Measurable a₀) (f : ℂ → ℂ) (U : Set ℂ) (l r : ℝ) (D : ℕ → ℂ) :
    MeasurableSet {d | ambientPhysicalBankGrid D U
      (ambientRecordPassive R₁ d l-(R₁ d).2 (R₁ d).1.toNNReal)
      (ambientRecordPassive R₁ d r-(R₁ d).2 (R₁ d).1.toNNReal)
      (ambientRecordLiveForward R₁ d ∘ f)
      (fun z => ambientRecordPointTarget q w v R₁ R₂ J ψ a₀ (d,f z))} := by
  have hW : Measurable (fun d => (R₁ d).2 (R₁ d).1.toNNReal) :=
    (measurable_uncurry_of_continuous_of_measurable hc₁
      (fun t => (measurable_pi_apply t).comp hR₁.snd)).comp
      ((ENNReal.measurable_toNNReal.comp hR₁.fst).prodMk measurable_id)
  exact ambient_physical_bank_grid_measurable D U
    ((ambient_record_passive_measurable hR₁ hc₁ l).sub hW)
    ((ambient_record_passive_measurable hR₁ hc₁ r).sub hW)
    (fun k => ambient_record_live_forward_measurable hR₁ hc₁ (f (D k)))
    (fun k => (ambient_record_point_target_measurable hR₁ hR₂ hc₁ hc₂ hJ hψ ha₀).comp
      (measurable_id.prodMk measurable_const))

end IGBlueprint.Lib.N4_1
end


/-! Deterministic pointwise counterpart of the complete-stage
dilation, for the actual successful reference witness. -/
set_option autoImplicit false
noncomputable section
open InteractingSLE
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N61_1 InteractingSLE.Sec7.Dilation

theorem ambient_reference_path_reindex {q : ℝ} {nL nR mL mR : ℕ} (hL : nL=mL) (hR : nR=mR)
    {xL ρL : Fin nL → ℝ} {xR ρR : Fin nR → ℝ}
    {W B : ℝ≥0 → ℝ} {VL : Fin nL → ℝ≥0 → ℝ} {VR : Fin nR → ℝ≥0 → ℝ} {ζ : ℝ≥0∞}
    (h : IsIntegratedSLEPath q xL xR ρL ρR W VL VR B ζ) :
    IsIntegratedSLEPath q (fun i => xL (Fin.cast hL.symm i)) (fun i => xR (Fin.cast hR.symm i))
      (fun i => ρL (Fin.cast hL.symm i)) (fun i => ρR (Fin.cast hR.symm i)) W
      (fun i => VL (Fin.cast hL.symm i)) (fun i => VR (Fin.cast hR.symm i)) B ζ := by
  subst hL hR
  exact h

theorem ambient_reference_path_sdil {q : ℝ} {c : ℝ≥0} (hc : c≠0) {w : Word} {a : Stage} {B : ℝ≥0 → ℝ}
    (hp : IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR a.W
      (fun i => a.toDrive.left w i) (fun i => a.toDrive.right w i) B a.life) :
    let v := wdil (√(c:ℝ))⁻¹ w
    IsIntegratedSLEPath q v.xL v.xR v.ρL v.ρR (sdil c a).W
      (fun i => (sdil c a).toDrive.left v i) (fun i => (sdil c a).toDrive.right v i)
      (dilPath c B) (sdil c a).life := by
  intro v
  have h := ambient_reference_path_reindex (length_left (√(c:ℝ))⁻¹ w) (length_right (√(c:ℝ))⁻¹ w) (hp.dilate hc)
  change IsIntegratedSLEPath q (wdil (√(c:ℝ))⁻¹ w).xL (wdil (√(c:ℝ))⁻¹ w).xR
    (wdil (√(c:ℝ))⁻¹ w).ρL (wdil (√(c:ℝ))⁻¹ w).ρR (sdil c a).W _ _ _ _
  rw [xL_wdil,xR_wdil,ρL_wdil,ρR_wdil]
  exact h

end IGBlueprint.Lib.N4_1
end


/-! A single actual reference witness reads its restarted mean and
winding in the canonical normalized record, pointwise at every active
point. -/
set_option autoImplicit false
noncomputable section
open Set Complex QuantumZipper InteractingSLE
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N61_1 N2_2Integrand InteractingSLE.Sec7.Dilation

theorem ambient_reference_witness_mean {Y : Type} {q : ℝ} {c : ℝ≥0} (hc : c≠0)
    {w : Word} {a : Stage} {B : ℝ≥0 → ℝ}
    (hf : a.toDrive.frozen w)
    (hp : IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR a.W
      (fun i => a.toDrive.left w i) (fun i => a.toDrive.right w i) B a.life)
    {S : ℝ≥0} (hS : 0<S) (hle : (S:ℝ≥0∞)≤a.life)
    (ho : (a.reword w S).ordered) (hl : ∀ i,a.toDrive.left w i S≤a.W S)
    (hr : ∀ i,a.W S≤a.toDrive.right w i S)
    {R : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)} (d : Y)
    (hread : R d=(((S/c:ℝ≥0):ℝ≥0∞),fun t => (sdil c a).W (min t (S/c))))
    {z : ℂ} (hz : z∈H\fwdHull (Ito.rpath a.W) S) :
    ambientReferenceActiveMean q (wdil (√(c:ℝ))⁻¹ w) R d (z/(√(c:ℝ):ℂ))=
      (a.reword w S).mean q (fwdMap (Ito.rpath a.W) S z)-chi q*(logDerivFwd (Ito.rpath a.W) S z).im := by
  let X (_ : Unit) := a
  let T (_ : Unit) := S
  let Y' (_ : Unit) := sdil c a
  let T' (_ : Unit) := S/c
  let v := wdil (√(c:ℝ))⁻¹ w
  have hpos : 0<c := pos_iff_ne_zero.2 hc
  have hz' : z/(√(c:ℝ):ℂ)∈H := by
    change 0<(z/(√(c:ℝ):ℂ)).im
    rw [div_eq_mul_inv,←ofReal_inv,mul_im,ofReal_re,ofReal_im,mul_zero,zero_add]
    exact mul_pos (show 0<z.im from hz.1) (inv_pos.2 (Real.sqrt_pos.2 (NNReal.coe_pos.2 hpos)))
  have hS' : ((S/c:ℝ≥0):ℝ≥0∞)≤(sdil c a).life := by
    change ((S/c:ℝ≥0):ℝ≥0∞)≤a.life/(c:ℝ≥0∞)
    rw [ENNReal.coe_div hc]
    exact ENNReal.div_le_div_right hle _
  letI : MeasurableSpace Unit := ⊤
  have hnew := ambient_reference_active_read (X:=Y') (σ:=T')
    (B:=fun t (_ : Unit) => dilPath c B t) () d hread (ambient_reference_path_sdil hc hp)
    (frozen_sdil hc hf).1 (fun i => (frozen_sdil hc hf).2.1 .left i)
    (fun i => (frozen_sdil hc hf).2.1 .right i) (div_pos hS hpos) hS' hz'
  have hscale := ambient_reference_active_dilation (X:=X) (σ:=T) (w:=w) (q:=q) hc () hf.1 hz.1
  have hold := active_stage_mean_read (q:=q) (w:=w) (W:=drvW X)
    (VL:=drvL w X) (VR:=drvR w X) (σ:=T) () a hf.1 rfl (fun _ => rfl) (fun _ => rfl)
    ho hl hr hz
  exact hnew.symm.trans (hscale.trans hold)

end IGBlueprint.Lib.N4_1
end


set_option autoImplicit false
noncomputable section
open Classical Set Filter Topology MeasureTheory Complex QuantumZipper InteractingSLE ConformalImage Zhan.Retarget
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N61_1 N2_2Integrand

set_option maxHeartbeats 1800000 in
theorem ambient_record_physical_bank_read {Y : Type} [MeasurableSpace Y] {q : ℝ}
    {w v : Word} {A B : Stage} {T S : ℝ≥0} {a l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}
    (hfA : A.toDrive.frozen w) (hfB : B.toDrive.frozen v) {β β' : ℝ≥0 → ℝ}
    (hpA : IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR A.W
      (fun i => A.toDrive.left w i) (fun i => A.toDrive.right w i) β A.life)
    (hpB : IsIntegratedSLEPath q v.xL v.xR v.ρL v.ρR B.W
      (fun i => B.toDrive.left v i) (fun i => B.toDrive.right v i) β' B.life)
    (hT : 0<T) (hTl : (T:ℝ≥0∞)≤A.life) (hS : 0<S) (hSl : (S:ℝ≥0∞)≤B.life)
    (p : ProtectedChartGeometry (Ito.rpath A.W) T a l r K φ)
    (hφ : IsMapOut K φ)
    (hclock : (S:ℝ)=p.s (p.C T)) (δ₀ : ℝ)
    (hBW : ∀ u≤S,B.W u=p.U u-δ₀)
    (a₀ : ℂ → ℝ)
    {R₁ R₂ : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)} (d : Y)
    (hread₁ : R₁ d=((T:ℝ≥0∞),fun t => A.W (min t T)))
    {c : ℝ≥0} (hc : c≠0)
    (hread₂ : R₂ d=(((S/c:ℝ≥0):ℝ≥0∞),fun t => (sdil c B).W (min t (S/c))))
    {v₀ : Word} (hv₀ : v₀.ordered) (hv : (wdil (√(c:ℝ))⁻¹ v).ordered)
    (hCum : ∀ s r,v₀.cum s r=(wdil (√(c:ℝ))⁻¹ v).cum s r)
    :
    let J := H∩(Sec7.targetChange a)⁻¹' Kᶜ
    let ψ := fun z => (φ (Sec7.targetChange a z)-(δ₀:ℂ))/(√(c:ℝ):ℂ)
    ∀ z∈J, ambientRecordLiveForward R₁ d z∈H →
      ambientRecordPointTarget q w v₀ R₁ R₂ J (J.piecewise ψ (fun _ => 0)) (J.piecewise a₀ (fun _ => 0)) (d,z)=
        -centeredMeanDiscrepancy q A B w v T S (fun z => φ (Sec7.targetChange a z)-(δ₀:ℂ)) a₀
          (ambientRecordLiveForward R₁ d z) := by
  intro J ψ z hz hG
  let W := Ito.rpath A.W
  have hWc : Continuous W := hfA.1.comp continuous_real_toNNReal
  have hW0 : W 0=0 := by simpa [W,Ito.rpath] using hpA.1
  have hV : Continuous (Ito.rpath B.W) := hfB.1.comp continuous_real_toNNReal
  have hRT : (R₁ d).1.toNNReal=T := by rw [hread₁]; rfl
  have hpre : EqOn (Ito.rpath (R₁ d).2) W (Icc 0 (T:ℝ)) := by
    intro t ht
    change (R₁ d).2 t.toNNReal=A.W t.toNNReal
    rw [hread₁]
    exact congrArg A.W (min_eq_left (Real.toNNReal_le_iff_le_coe.2 ht.2))
  have hRc : Continuous (R₁ d).2 := by rw [hread₁]; exact hfA.1.comp (continuous_id.min continuous_const)
  have hHull : fwdHull (Ito.rpath (R₁ d).2) T=fwdHull W T :=
    Thm14FromThm13.fwdHull_eq_of_eqOn (hRc.comp continuous_real_toNNReal) hWc T.coe_nonneg hpre
  have hzA : z∈H\fwdHull W T := by
    by_contra h
    have hnot : z∉H\fwdHull (Ito.rpath (R₁ d).2) T := by rw [hHull]; exact h
    change 0<(ambientLiveForward (fun t d => (R₁ d).2 t) d z (R₁ d).1.toNNReal).im at hG
    unfold ambientLiveForward at hG
    rw [hRT,max_eq_left T.coe_nonneg,if_neg hnot,Complex.zero_im] at hG
    exact (lt_irrefl (0:ℝ)) hG
  have hF : ambientRecordLiveForward R₁ d z=fwdMap W T z := by
    have hmem : z∈H\fwdHull (Ito.rpath (R₁ d).2) T := hHull.symm ▸ hzA
    unfold ambientRecordLiveForward ambientLiveForward
    rw [hRT,max_eq_left T.coe_nonneg,if_pos hmem]
    exact Ito.fwdMap_congr_of_eqOn hpre
  have hpreB : EqOn (Ito.rpath B.W) (fun t => p.U t-δ₀) (Icc 0 (p.s (p.C T))) := by
    intro t ht
    change B.W t.toNNReal=p.U t-δ₀
    have ht' : t.toNNReal≤S := Real.toNNReal_le_iff_le_coe.2 (by rw [hclock]; exact ht.2)
    rw [hBW _ ht',Real.coe_toNNReal _ ht.1]
  have hBact := (ambient_normalized_active_iff hV p hφ δ₀ le_rfl hpreB hzA.1 hz.2).1 hzA
  rw [←hclock] at hBact
  obtain ⟨hoA,hLA,hRA⟩ := terminal_force_order hfA hpA hT hTl
  obtain ⟨hoB,hLB,hRB⟩ := terminal_force_order hfB hpB hS hSl
  letI : MeasurableSpace Unit := ⊤
  have hOld := ambient_record_point_target_read (X:=fun _ : Unit => A) (T:=fun _ => T)
    (B:=fun t (_ : Unit) => β t) (v:=v₀) (R₂:=R₂) () d hread₁ hpA hfA.1
    (fun i => hfA.2.1 .left i) (fun i => hfA.2.1 .right i) hT hTl
    (ψ:=J.piecewise ψ (fun _ => 0)) (a₀:=J.piecewise a₀ (fun _ => 0)) hz hzA.1
  have hAct := active_stage_mean_read (q:=q) (w:=w) (W:=drvW (fun _ : Unit => A))
    (VL:=drvL w (fun _ : Unit => A)) (VR:=drvR w (fun _ : Unit => A)) (σ:=fun _ => T)
    () A hfA.1 rfl (fun _ => rfl) (fun _ => rfl) hoA hLA hRA hzA
  have hRef := ambient_reference_witness_mean hc hfB hpB hS hSl hoB hLB hRB d hread₂ hBact
  rw [hOld,if_pos hzA.2,piecewise_eq_of_mem J _ _ hz,piecewise_eq_of_mem J _ _ hz,hAct]
  rw [ambient_cumulative_reference_active_mean hv₀ hv hCum]
  change ambientReferenceActiveMean q (wdil (√(c:ℝ))⁻¹ v) R₂ d
    ((φ (Sec7.targetChange a z)-(δ₀:ℂ))/(√(c:ℝ):ℂ))-_ -_ = _
  rw [hRef,hF]
  unfold centeredMeanDiscrepancy
  dsimp only []
  have hInv := RS.fwdMapInv_fwdMap hWc hW0 T.coe_nonneg hzA
  change _ = -((A.reword w T).mean q (fwdMap W T z)-chi q*(logDerivFwd W T (fwdMapInv W T (fwdMap W T z))).im-
    ((B.reword v S).mean q (fwdMap (Ito.rpath B.W) S (φ (Sec7.targetChange a (fwdMapInv W T (fwdMap W T z)))-(δ₀:ℂ)))-
      chi q*((logDerivFwd (Ito.rpath B.W) S (φ (Sec7.targetChange a (fwdMapInv W T (fwdMap W T z)))-(δ₀:ℂ))).im+
        a₀ (fwdMapInv W T (fwdMap W T z)))))
  rw [hInv]
  have hWe : W=(fun r : ℝ => A.W r.toNNReal) := rfl
  rw [hWe]
  ring

end IGBlueprint.Lib.N4_1
end


/-! The canonical passive reads set the exact centered bank interval
for the countable certificate on the full physical record. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex QuantumZipper InteractingSLE ConformalImage
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1

theorem ambient_record_passive_centered_eq {Y : Type} {A : Stage} {T : ℝ≥0}
    (hW : Continuous A.W) {R : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)} (d : Y)
    (hread : R d=((T:ℝ≥0∞),fun t => A.W (min t T)))
    {x : ℝ} {u : ℝ → ℂ} (hu : IsForwardSol (Ito.rpath A.W) (x:ℂ) T u) :
    ambientRecordPassive R d x-(R d).2 (R d).1.toNNReal=
      (gmap (Ito.rpath A.W) T x).re-A.W T := by
  let W := Ito.rpath A.W
  let V := Ito.rpath (R d).2
  have hWc : Continuous W := hW.comp continuous_real_toNNReal
  have hVc : Continuous (R d).2 := by rw [hread]; exact hW.comp (continuous_id.min continuous_const)
  have hV : Continuous V := hVc.comp continuous_real_toNNReal
  have hT : (R d).1.toNNReal=T := by rw [hread]; rfl
  have hpre : EqOn V W (Icc 0 (T:ℝ)) := by
    intro t ht
    change (R d).2 t.toNNReal=A.W t.toNNReal
    rw [hread]
    exact congrArg A.W (min_eq_left (Real.toNNReal_le_iff_le_coe.2 ht.2))
  have hvt : (R d).2 (R d).1.toNNReal=A.W T := by
    rw [hT,hread]
    change A.W (min T T)=A.W T
    rw [min_self]
  have hv : IsForwardSol V (x:ℂ) (R d).1.toNNReal u := by
    rw [hT]
    refine ⟨hu.1,fun t ht => ⟨(hu.2 t ht).1,?_⟩⟩
    rw [hpre ht]
    exact (hu.2 t ht).2
  rw [ambient_record_passive_read hVc hv,hvt,hT]
  have hv' : IsForwardSol V (x:ℂ) T u := by simpa only [hT] using hv
  unfold gmap
  rw [fwdMap_eq_of_isForwardSol hWc hu ⟨T.coe_nonneg,le_rfl⟩,
    fwdMap_eq_of_isForwardSol hV hv' ⟨T.coe_nonneg,le_rfl⟩]
  change (u T+(V T:ℂ)).re-A.W T=(u T+(W T:ℂ)).re-A.W T
  rw [hpre ⟨T.coe_nonneg,le_rfl⟩]

theorem ambient_bank_certificate_from_stage {Y : Type} {A : Stage} {T : ℝ≥0}
    {a l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}
    (hW : Continuous A.W) (hW0 : A.W 0=0)
    (p : ProtectedChartGeometry (Ito.rpath A.W) T a l r K φ)
    (hl : l<0) (hr : 0<r)
    {R : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)} (d : Y)
    (hread : R d=((T:ℝ≥0∞),fun t => A.W (min t T)))
    (D : ℕ → ℂ) {f : ℂ → ℝ}
    (hlim : ∀ y : ℝ,y+A.W T∈Icc (gmap (Ito.rpath A.W) T l).re (gmap (Ito.rpath A.W) T r).re →
      Tendsto f (𝓝[H] (y:ℂ)) (𝓝 0)) :
    ambientBankCertificate D
      (ambientRecordPassive R d l-(R d).2 (R d).1.toNNReal)
      (ambientRecordPassive R d r-(R d).2 (R d).1.toNNReal) f := by
  have hWc := hW.comp continuous_real_toNNReal
  have hWz : Ito.rpath A.W 0=0 := by simpa [Ito.rpath] using hW0
  have hl' := ambient_record_passive_centered_eq hW d hread p.leftFlow
  have hr' := ambient_record_passive_centered_eq hW d hread p.rightFlow
  have hbank := (canonical_force_bounds hWc hWz T.coe_nonneg hl hr p.leftFlow p.rightFlow).1 T ⟨T.coe_nonneg,le_rfl⟩
  change (Ito.rpath A.W T)∈Ioo (gmap (Ito.rpath A.W) T l).re (gmap (Ito.rpath A.W) T r).re at hbank
  rw [hl',hr']
  apply ambient_bank_certificate_of_limits D (by linarith [hbank.1,hbank.2])
  intro y hy
  exact hlim y ⟨by linarith [hy.1],by linarith [hy.2]⟩

end IGBlueprint.Lib.N4_1
end


set_option autoImplicit false
noncomputable section
open Classical Set Filter Topology MeasureTheory Complex QuantumZipper InteractingSLE ConformalImage Zhan.Retarget
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N61_1 N2_2Integrand

set_option maxHeartbeats 1800000 in
theorem ambient_record_physical_bank_grid_from_stage {Y : Type} [MeasurableSpace Y] {q : ℝ}
    {w v : Word} {A B : Stage} {T S : ℝ≥0} {a l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}
    (hfA : A.toDrive.frozen w) (hfB : B.toDrive.frozen v) {β β' : ℝ≥0 → ℝ}
    (hpA : IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR A.W
      (fun i => A.toDrive.left w i) (fun i => A.toDrive.right w i) β A.life)
    (hpB : IsIntegratedSLEPath q v.xL v.xR v.ρL v.ρR B.W
      (fun i => B.toDrive.left v i) (fun i => B.toDrive.right v i) β' B.life)
    (hT : 0<T) (hTl : (T:ℝ≥0∞)≤A.life) (hS : 0<S) (hSl : (S:ℝ≥0∞)≤B.life)
    (p : ProtectedChartGeometry (Ito.rpath A.W) T a l r K φ)
    (hl : l<0) (hr : 0<r) (hφ : IsMapOut K φ)
    (hclock : (S:ℝ)=p.s (p.C T)) (δ₀ : ℝ)
    (hBW : ∀ u≤S,B.W u=p.U u-δ₀)
    (a₀ : ℂ → ℝ)
    {R₁ R₂ : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)} (d : Y)
    (hread₁ : R₁ d=((T:ℝ≥0∞),fun t => A.W (min t T)))
    {c : ℝ≥0} (hc : c≠0)
    (hread₂ : R₂ d=(((S/c:ℝ≥0):ℝ≥0∞),fun t => (sdil c B).W (min t (S/c))))
    {v₀ : Word} (hv₀ : v₀.ordered) (hv : (wdil (√(c:ℝ))⁻¹ v).ordered)
    (hCum : ∀ s r,v₀.cum s r=(wdil (√(c:ℝ))⁻¹ v).cum s r)
    (hbank : ∀ y : ℝ, y+A.W T∈Icc (gmap (Ito.rpath A.W) T l).re (gmap (Ito.rpath A.W) T r).re →
      Tendsto (centeredMeanDiscrepancy q A B w v T S (fun z => φ (Sec7.targetChange a z)-(δ₀:ℂ)) a₀)
        (𝓝[H] (y:ℂ)) (𝓝 0))
    (D : ℕ → ℂ) {U : Set ℂ} {f : ℂ → ℂ}
    (hJ : MapsTo f U (H∩(Sec7.targetChange a)⁻¹' Kᶜ)) :
    let J := H∩(Sec7.targetChange a)⁻¹' Kᶜ
    let ψ := fun z => (φ (Sec7.targetChange a z)-(δ₀:ℂ))/(√(c:ℝ):ℂ)
    ambientPhysicalBankGrid D U
      (ambientRecordPassive R₁ d l-(R₁ d).2 (R₁ d).1.toNNReal)
      (ambientRecordPassive R₁ d r-(R₁ d).2 (R₁ d).1.toNNReal)
      (ambientRecordLiveForward R₁ d ∘ f)
      (fun z => ambientRecordPointTarget q w v₀ R₁ R₂ J (J.piecewise ψ (fun _ => 0)) (J.piecewise a₀ (fun _ => 0)) (d,f z)) := by
  intro J ψ
  have hWc := hfA.1.comp continuous_real_toNNReal
  have hW0 : Ito.rpath A.W 0=0 := by simpa [Ito.rpath] using hpA.1
  have hl' := ambient_record_passive_centered_eq hfA.1 d hread₁ p.leftFlow
  have hr' := ambient_record_passive_centered_eq hfA.1 d hread₁ p.rightFlow
  have hinterval := (canonical_force_bounds hWc hW0 T.coe_nonneg hl hr p.leftFlow p.rightFlow).1 T ⟨T.coe_nonneg,le_rfl⟩
  change (Ito.rpath A.W T)∈Ioo (gmap (Ito.rpath A.W) T l).re (gmap (Ito.rpath A.W) T r).re at hinterval
  rw [hl',hr']
  apply ambient_physical_bank_grid_of_limits D (by linarith [hinterval.1,hinterval.2])
    (g:=centeredMeanDiscrepancy q A B w v T S (fun z => φ (Sec7.targetChange a z)-(δ₀:ℂ)) a₀)
  · intro z hz hG
    exact ambient_record_physical_bank_read hfA hfB hpA hpB hT hTl hS hSl p hφ hclock δ₀ hBW a₀ d hread₁ hc hread₂ hv₀ hv hCum (f z) (hJ hz) hG
  · intro y hy
    exact hbank y ⟨by linarith [hy.1],by linarith [hy.2]⟩

end IGBlueprint.Lib.N4_1
end


set_option autoImplicit false
noncomputable section
open Classical Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open IGBlueprint InteractingSLE QuantumZipper ConformalImage Zhan.Retarget InteractingSLE.ZhanGT4
namespace IGBlueprint.Lib.N4_1
open N61_1 Sec2 Sec2.Assembly2 InteractingSLE.Ito InteractingSLE.Ito.GenCont N2_2Ito N2_2Adapt N2_2Integrand N4_1Cut

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {β : ℝ≥0 → Ω → ℝ} {X : Ω → Stage}

set_option maxHeartbeats 2100000 in
theorem ambient_completed_launch_bank_grid {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x L R : ℝ} (hx : x∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l≤L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x)
    (hl : A.wall L<0) (hr : 0<A.wall R)
    (hK : IsHPHull (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)))
    {q : ℝ} (hq : 0<q)
    {nL nR : ℕ} (eL : nL≤A.word.left.length) (eR : nR≤A.word.right.length)
    (hXL : ∀ i : Fin nL, A.word.xL (Fin.castLE eL i)∈Icc (A.wall L) 0)
    (hXR : ∀ i : Fin nR, A.word.xR (Fin.castLE eR i)∈Icc 0 (A.wall R))
    (hLo : ∀ i, i∉range (Fin.castLEEmb eL) → A.word.xL i<A.wall L)
    (hRo : ∀ i, i∉range (Fin.castLEEmb eR) → A.wall R<A.word.xR i)
    (hWord : (prefixWord A.word eL eR (initialRealChart (A.wall x)
      (mapOut (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside))))).ready)
    {h : Ω → HField} (hC : SignedCoupling q A.word P F X β h)
    (hXm : Measurable X) (r : RecordedDrive A.word X)
    {σ : Ω → ℝ≥0∞} (hσ : IsStoppingTime (driveInfo P A.word X r) σ)
    {Z : Ω → Curve}
    (hGood : ∀ᵐ ω ∂P, (X ω).generated ∧ (X ω).toDrive.frozen A.word ∧
      0<σ ω ∧ σ ω≠⊤ ∧ σ ω≤(X ω).life ∧ Z ω=A.segment N (X ω).path ∧
      (∀ t<(σ ω).toNNReal, pt ((X ω).η t)∉A.embed '' N.inner.edge.trace) ∧
      (σ ω=(X ω).life ∨ pt ((X ω).η (σ ω).toNNReal)∈A.embed '' N.inner.edge.trace))
    {F₀ : Sph → Sph} (hFc : ContinuousOn F₀ (closure (onSphere N.inner.inside)))
    (hFi : InjOn F₀ (closure (onSphere N.inner.inside)))
    {c : ℝ≥0} (hc : c≠0)
    {R₀ : Curve → ℝ≥0∞ × (ℝ≥0 → ℝ)} (hR : Measurable R₀) (hRc : ∀ d, Continuous (R₀ d).2)
    (hRread : ∀ (a : Stage) (s : ℝ≥0), a.generated → Continuous a.W → a.W 0=0 → 0<s →
        (s:ℝ≥0∞)≤a.life → (∀ t<s, pt (a.η t)∉F₀ '' N.inner.edge.trace) →
        ((s:ℝ≥0∞)=a.life ∨ pt (a.η s)∈F₀ '' N.inner.edge.trace) →
        (a.path.through (F₀ '' N.inner.edge.trace)).trace⊆F₀ '' closure (onSphere N.inner.inside) →
        R₀ (referenceRecord N F₀ a.path)=((s:ℝ≥0∞),fun t => a.W (min t s)))
    {Rold : Curve → ℝ≥0∞ × (ℝ≥0 → ℝ)} (hRoM : Measurable Rold)
    (hRoC : ∀ d, Continuous (Rold d).2)
    (hRoRead : ∀ (a : Stage) (s : ℝ≥0), a.generated → Continuous a.W → a.W 0=0 → 0<s →
      (s:ℝ≥0∞)≤a.life → (∀ t<s, pt (a.η t)∉A.embed '' N.inner.edge.trace) →
      ((s:ℝ≥0∞)=a.life ∨ pt (a.η s)∈A.embed '' N.inner.edge.trace) →
      Rold (A.segment N a.path)=((s:ℝ≥0∞),fun t => a.W (min s t)))
    (hZm : Measurable Z) (D : ℕ → ℂ) {a₀ : ℂ → ℝ} {v₀ : Word} (hv₀ : v₀.ordered) :
    let K := H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)
    let φ := mapOut K
    let u := prefixWord A.word eL eR (initialRealChart (A.wall x) φ)
    let J := H∩(Sec7.targetChange (A.wall x)) ⁻¹' Kᶜ
    let d₀ := recordImageValue (A.wall x) K (fun _ => 0) 0
    let ψ := fun z => (φ (Sec7.targetChange (A.wall x) z)-(d₀:ℂ))/(√(c:ℝ):ℂ)
    let G := targetPhysicalChart A x φ
    let v := wdil (√(c:ℝ))⁻¹ u
    MeasurableSet J → ContinuousOn ψ J → ContinuousOn a₀ J →
    (∀ z∈J, ArgOf (a₀ z) (deriv (φ ∘ Sec7.targetChange (A.wall x)) z)) →
    Tendsto a₀ (𝓝[H] (A.wall L:ℂ)) (𝓝 0) →
    MapsTo (localCoord A.embed) (points N.outer.inside) J →
    EqOn F₀ (dilation (√(c:ℝ))⁻¹ ∘ G) (closure (onSphere N.inner.inside)) →
    v.ordered → (∀ s r,v₀.cum s r=v.cum s r) →
    ∀ᵐ y ∂P.map Z,
      ambientPhysicalBankGrid D (points N.outer.inside)
        (ambientRecordPassive Rold y (A.wall L)-(Rold y).2 (Rold y).1.toNNReal)
        (ambientRecordPassive Rold y (A.wall R)-(Rold y).2 (Rold y).1.toNNReal)
        (ambientRecordLiveForward Rold y ∘ localCoord A.embed)
        (fun z => ambientRecordPointTarget q A.word v₀ Rold R₀ J
          (J.piecewise ψ (fun _ => 0)) (J.piecewise a₀ (fun _ => 0)) (y,localCoord A.embed z)) := by
  intro K φ u J d₀ ψ G v hJm hψc ha₀c ha₀ ha₀lim hJphys hFG hv hCum
  have hφ : IsMapOut K φ := ConformalImage.isMapOut_mapOut hK
  obtain ⟨ha,_,hra,_,_,_,_,_,_⟩ := launch_initial_chart_data hN hA hx hL hLi hRi hRx
  obtain ⟨hGc,hGi,_,_⟩ := target_physical_chart hN hA hx hL hLi hRi hRx hK hφ
  have hWit := ambient_completed_launch_reference hN hA hx hL hLi hRi hRx hl hr hK hq eL eR hXL hXR
    (fun i hi => (hLo i hi).le) (fun i hi => (hRo i hi).le) hWord hC hXm r hσ hGood
  have hψm : Measurable (J.piecewise ψ (fun _ => 0)) := hψc.measurable_piecewise continuousOn_const hJm
  have ha₀m : Measurable (J.piecewise a₀ (fun _ => 0)) := ha₀c.measurable_piecewise continuousOn_const hJm
  have hMeas := ambient_record_physical_bank_grid_measurable (q:=q) (w:=A.word) (v:=v₀)
    hRoM hR hRoC hRc hJm hψm ha₀m (localCoord A.embed) (points N.outer.inside)
    (A.wall L) (A.wall R) D
  apply (ae_map_iff (μ:=P) hZm.aemeasurable hMeas).2
  filter_upwards [hWit,hGood,hC.2.1.1.2.2.2.2] with ω hwit h hp
  have hT : 0<(σ ω).toNNReal := ENNReal.toNNReal_pos (ne_of_gt h.2.2.1) h.2.2.2.1
  have hTl : ((σ ω).toNNReal:ℝ≥0∞)≤(X ω).life := by rw [ENNReal.coe_toNNReal h.2.2.2.1]; exact h.2.2.2.2.1
  have hterm : ((σ ω).toNNReal:ℝ≥0∞)=(X ω).life ∨
      pt ((X ω).η (σ ω).toNNReal)∈A.embed '' N.inner.edge.trace := by
    rw [ENNReal.coe_toNNReal h.2.2.2.1]
    exact h.2.2.2.2.2.2.2
  have hOld : Rold (Z ω)=(((σ ω).toNNReal:ℝ≥0∞),fun t => (X ω).W (min t (σ ω).toNNReal)) := by
    rw [h.2.2.2.2.2.1,hRoRead _ _ h.1 h.2.1.1 hp.1 hT hTl h.2.2.2.2.2.2.1 hterm]
    congr 1
    funext t
    rw [min_comm]
  obtain ⟨p,b,S,B',hbg,hbf,hb0,hS,hSl,hbp,hclock,hmarks,hrec,hbefore,hterminal,hsupport⟩ := hwit
  have hRef : R₀ (Z ω)=(((S/c:ℝ≥0):ℝ≥0∞),fun t => (sdil c b).W (min t (S/c))) := by
    rw [h.2.2.2.2.2.1,←hrec]
    exact ambient_reference_dilation_record hN hFc hFi hGc hGi hc hFG hRread hbg hbf.1 hb0 hS hSl hbefore hterminal hsupport
  have hbank := ambient_prefix_stage_bank (q:=q) (X ω) b A.word eL eR (initialRealChart (A.wall x) φ)
    hp h.2.1.1 hp.1 p hT hl hr hra hK hφ hXL hXR hLo hRo
    (fun i => h.2.1.2.1 .left i) (fun i => h.2.1.2.1 .right i) d₀ ha₀c ha₀ ha₀lim
    hS hclock hTl hSl (fun t ht => (hmarks t ht).1) h.2.1 hbp hbf
    (fun i t ht => (hmarks t ht).2.1 i) (fun i t ht => (hmarks t ht).2.2 i)
  exact ambient_record_physical_bank_grid_from_stage h.2.1 hbf hp hbp hT hTl hS hSl p hl hr hφ hclock d₀
    (fun t ht => (hmarks t ht).1) a₀ (Z ω) hOld hc hRef hv₀ hv hCum hbank D hJphys

end IGBlueprint.Lib.N4_1
end


/-! The test comparison chart is exactly the centered physical reference
chart on the whole ambient half-plane domain. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open SupercriticalConformalCovariance InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

theorem ambient_initial_chart_test_data {W : ℝ≥0 → ℝ} {T : ℝ≥0} {a l r : ℝ} {K : Set ℂ}
    (hW : Continuous W) (hW0 : W 0=0)
    (p : ProtectedChartGeometry (Ito.rpath W) T a l r K (mapOut K)) (hK : IsHPHull K) :
    let J := H∩(Sec7.targetChange a) ⁻¹' Kᶜ
    let ψ := fun z => mapOut K (Sec7.targetChange a z)-(recordImageValue a K (fun _ => 0) 0:ℂ)
    IsOpen J ∧ DifferentiableOn ℂ ψ J ∧ InjOn ψ J ∧ MapsTo ψ J H ∧
      (∀ z∈J, deriv ψ z≠0) ∧ EqOn ψ (targetInitialChart a (mapOut K)) J := by
  intro J ψ
  have hφ := ConformalImage.isMapOut_mapOut hK
  have hψ := targetChange_conformal p.pull.pos
  have hJe : J=H∩(Sec7.targetChange a) ⁻¹' (H\K) := by
    ext z
    exact ⟨fun h => ⟨h.1,hψ.2.mapsTo h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  have hJo : IsOpen J := by
    rw [hJe]
    exact hψ.1.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H hK.isOpen
  have hψJ : IsConformalBijection (Sec7.targetChange a) J (H\K) := by
    refine ⟨hψ.1.mono inter_subset_left,⟨fun z hz => ⟨hψ.2.mapsTo hz.1,hz.2⟩,hψ.2.injOn.mono inter_subset_left,?_⟩⟩
    intro y hy
    obtain ⟨z,hz,rfl⟩ := hψ.2.surjOn hy.1
    exact ⟨z,⟨hz,hy.2⟩,rfl⟩
  have hF : IsConformalBijection (mapOut K ∘ Sec7.targetChange a) J H := isConformalBijection_comp hφ.1 hψJ
  have hd : DifferentiableOn ℂ ψ J := hF.1.sub_const _
  have hi : InjOn ψ J := by
    intro z hz w hw he
    apply hF.2.injOn hz hw
    change mapOut K (Sec7.targetChange a z)-(recordImageValue a K (fun _ => 0) 0:ℂ)=
      mapOut K (Sec7.targetChange a w)-(recordImageValue a K (fun _ => 0) 0:ℂ) at he
    change mapOut K (Sec7.targetChange a z)=mapOut K (Sec7.targetChange a w)
    linear_combination he
  have hH : MapsTo ψ J H := by
    intro z hz
    change 0<(mapOut K (Sec7.targetChange a z)-(recordImageValue a K (fun _ => 0) 0:ℂ)).im
    simpa only [sub_im,ofReal_im,sub_zero] using (show 0<(mapOut K (Sec7.targetChange a z)).im from hF.2.mapsTo hz)
  have hcenter : recordImageValue a K (fun _ => 0) 0=(reflectMapOut (mapOut K) 0).re := by
    unfold recordImageValue
    rw [←canonicalChart_at_zero hW0]
    have he := p.initial_value (hW.comp continuous_real_toNNReal) hK (show (0:ℝ)≠a from p.pull.pos.ne)
    simpa only [Ito.rpath,Function.comp_apply,Real.toNNReal_coe,ofReal_zero,Sec7.targetChangeReal,zero_div] using congrArg Complex.re he
  refine ⟨hJo,hd,hi,hH,fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn hJo hd hi hz,?_⟩
  intro z hz
  unfold ψ targetInitialChart
  rw [hcenter,reflectMapOut_of_pos _ (hψ.2.mapsTo hz.1)]

end IGBlueprint.Lib.N4_1
end


set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex MeasureTheory
open scoped NNReal ENNReal
open IGBlueprint InteractingSLE QuantumZipper ConformalImage SupercriticalConformalCovariance Zhan.Retarget
namespace IGBlueprint.Lib.N4_1

/-- The common chart geometry for a launch is determined by its initial
cap and the calibrated left anchor, using any genuine protected record. -/
theorem launch_initial_record_chart {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x L R : ℝ} (hx : x∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l≤L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x)
    (hl : A.wall L<0) (hr : 0<A.wall R)
    {a : Stage} (hag : a.generated) (hW : Continuous a.W) (ha0 : a.W 0=0)
    {T : ℝ≥0} (hT : 0<T) (hTl : (T:ℝ≥0∞)≤a.life)
    (hcap : ∀ t∈Icc 0 T,a.η t∈launchClosedCap N A) :
    let K := H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)
    let φ := mapOut K
    let J := H∩(Sec7.targetChange (A.wall x)) ⁻¹' Kᶜ
    let ψ := fun z => φ (Sec7.targetChange (A.wall x) z)-(recordImageValue (A.wall x) K (fun _ => 0) 0:ℂ)
    IsOpen J ∧ DifferentiableOn ℂ ψ J ∧ InjOn ψ J ∧ MapsTo ψ J H ∧
      (∀ z∈J,deriv ψ z≠0) ∧ EqOn ψ (targetInitialChart (A.wall x) φ) J ∧
      MapsTo (localCoord A.embed) (points N.outer.inside) J ∧
      ∃ α : ℂ → ℝ, Lift J (φ ∘ Sec7.targetChange (A.wall x)) α ∧
        Tendsto α (𝓝[H] (A.wall L:ℂ)) (𝓝 0) := by
  intro K φ J ψ
  have hK : IsHPHull K := launch_target_outer_hull hN hA hx
  have hφ : IsMapOut K φ := ConformalImage.isMapOut_mapOut hK
  obtain ⟨hpa,_,hra,_,_,_,_,_,_⟩ := launch_initial_chart_data hN hA hx hL hLi hRi hRx
  obtain ⟨p⟩ := generated_record_protection hN hA hx hL hLi hRi hRx hag hW ha0 hT hTl hcap hφ
  obtain ⟨hJo,hd,hi,hH,hnd,hEq⟩ := ambient_initial_chart_test_data hW ha0 p hK
  have hJ : MapsTo (localCoord A.embed) (points N.outer.inside) J := by
    intro z hz
    exact ⟨(embed_pt hA hz).2,fun he => he.2 ⟨_,⟨z,hz,rfl⟩,rfl⟩⟩
  obtain ⟨α,hα,hαlim⟩ := p.ambient_initial_lift (hW.comp continuous_real_toNNReal)
    (by simpa using ha0) hl hr hra hK hφ
  exact ⟨hJo,hd,hi,hH,hnd,hEq,hJ,α,hα,hαlim⟩

end IGBlueprint.Lib.N4_1
end


set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex MeasureTheory
open scoped NNReal ENNReal
open IGBlueprint InteractingSLE QuantumZipper ConformalImage
open IGBlueprint.Lib.N61_1
namespace IGBlueprint.Lib.N4_1

/-- Real dilation of the retained prefix and its inverse are exact,
including repeated force coordinates. -/
theorem prefixWord_normalize {w : Word} {nL nR : ℕ} (hL : nL≤w.left.length) (hR : nR≤w.right.length)
    (g : ℝ → ℝ) {c : ℝ} (hc : 0<c) :
    wdil c⁻¹ (prefixWord w hL hR g)=prefixWord w hL hR (fun y => g y/c) := by
  unfold wdil prefixWord
  congr 1 <;> rw [List.map_ofFn] <;> congr 1 <;> funext i <;> apply Prod.ext <;> dsimp
  all_goals first | rfl | rw [div_eq_mul_inv,mul_comm]

theorem prefixWord_normalization_ready {u : Word} (hu : u.ready) {c : ℝ} (hc : 0<c) :
    (wdil c u).ready := by
  refine ready_of (ordered_wdil hc hu.1) fun s => ?_
  rw [cum_wdil_zero hc]
  cases s with
  | left =>
    rw [←sum_filter_left]
    exact lt_of_not_ge (fun h => hu.2 (Or.inl h))
  | right =>
    rw [←sum_filter_right]
    exact lt_of_not_ge (fun h => hu.2 (Or.inr h))

/-- The common physical reference chart is the inverse dilation of
the other chart on the entire compact inner physical record. -/
theorem common_reference_chart_normalized {N : Nest} (hN : N.valid) {A B : Launch} {x : ℝ}
    {φ ψ : ℂ → ℂ} {c : ℝ} (hc : 0<c)
    (hchart : ∀ z∈closure (points N.inner.inside),targetInitialChart (B.wall x) ψ (localCoord B.embed z)=
      (c:ℂ)*targetInitialChart (A.wall x) φ (localCoord A.embed z)) :
    EqOn (targetPhysicalChart A x φ) (dilation c⁻¹ ∘ targetPhysicalChart B x ψ)
      (closure (onSphere N.inner.inside)) := by
  intro p hp
  have hn : p≠pole := fun he => hN.1.2.2.2.2.2.2.2 (he ▸ hp)
  rcases p with _ | z
  · exact (hn rfl).elim
  · have hz : z∈closure (points N.inner.inside) := by
      rw [OnePoint.isOpenEmbedding_coe.isEmbedding.closure_eq_preimage_closure_image]
      exact hp
    have he : targetPhysicalChart B x ψ (pt z)=dilation c (targetPhysicalChart A x φ (pt z)) :=
      congrArg pt (hchart z hz)
    change targetPhysicalChart A x φ (pt z)=dilation c⁻¹ (targetPhysicalChart B x ψ (pt z))
    rw [he]
    exact (congrFun (dil_inv_comp hc.ne') _).symm

end IGBlueprint.Lib.N4_1
end


set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex QuantumZipper InteractingSLE IGBlueprint Classical
open scoped NNReal ENNReal
open ConformalImage
namespace IGBlueprint.Lib.N4_1

/-- The measured physical bank grid controls the actual centered
canonical profile at every active probe from a generated record. -/
theorem canonical_record_grid_bound {N : Nest} {A : Launch} (hA : A.valid N)
    {q : ℝ} {a : Stage} (hW : Continuous a.W) (hW0 : a.W 0=0)
    {Y : Type} [MeasurableSpace Y] {R₁ R₂ : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)}
    {d : Y} (hread : R₁ d=(a.life,a.W)) {v : Word}
    {J : Set ℂ} {ψ : ℂ → ℂ} {α : ℂ → ℝ} (hJ : MapsTo (localCoord A.embed) (points N.outer.inside) J)
    {L R : ℝ} {e : ℕ → ℂ}
    {uL uR : ℝ → ℂ}
    (hl : IsForwardSol (Ito.rpath a.W) (A.wall L:ℂ) a.life.toNNReal uL)
    (hr : IsForwardSol (Ito.rpath a.W) (A.wall R:ℂ) a.life.toNNReal uR)
    (hgrid : ambientPhysicalBankGrid e (points N.outer.inside)
      (ambientRecordPassive R₁ d (A.wall L)-(R₁ d).2 (R₁ d).1.toNNReal)
      (ambientRecordPassive R₁ d (A.wall R)-(R₁ d).2 (R₁ d).1.toNNReal)
      (ambientRecordLiveForward R₁ d ∘ localCoord A.embed)
      (fun z => ambientRecordPointTarget q A.word v R₁ R₂ J ψ α (d,localCoord A.embed z))) :
    let b := recordForceStage A.word a
    let T := a.life.toNNReal
    let W := fun t : ℝ => a.W t.toNNReal
    ∀ ε>0, ∃ η>0, ∀ k : ℕ, e k∈points N.outer.inside →
      localCoord A.embed (e k)∈H\fwdHull W T →
      fwdMap W T (localCoord A.embed (e k))∈{z | (gmap W T (A.wall L)).re-W T-η<z.re ∧
        z.re<(gmap W T (A.wall R)).re-W T+η ∧ 0<z.im ∧ z.im<η} →
      |canonicalCenteredDiscrepancy q A b T (ambientReferenceActiveMean q v R₂ d) ψ α
        (fwdMap W T (localCoord A.embed (e k)))|≤ε := by
  intro b T W ε hε
  have hWc : Continuous (R₁ d).2 := by rw [hread]; exact hW
  have hleft : ambientRecordPassive R₁ d (A.wall L)=(gmap W T (A.wall L)).re := by
    have he := ambient_record_passive_read hWc (by rw [hread]; exact hl)
    have hEq : (gmap (Ito.rpath (R₁ d).2) (R₁ d).1.toNNReal (A.wall L)).re=(gmap W T (A.wall L)).re := by
      rw [hread]
      rfl
    exact he.trans hEq
  have hright : ambientRecordPassive R₁ d (A.wall R)=(gmap W T (A.wall R)).re := by
    have he := ambient_record_passive_read hWc (by rw [hread]; exact hr)
    have hEq : (gmap (Ito.rpath (R₁ d).2) (R₁ d).1.toNNReal (A.wall R)).re=(gmap W T (A.wall R)).re := by
      rw [hread]
      rfl
    exact he.trans hEq
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨m,hm⟩ := hgrid n
  refine ⟨1/((m:ℝ)+1),by positivity,fun k hk hact hstrip => ?_⟩
  have hF : ambientRecordLiveForward R₁ d (localCoord A.embed (e k))=fwdMap W T (localCoord A.embed (e k)) := by
    unfold ambientRecordLiveForward ambientLiveForward
    change (if localCoord A.embed (e k)∈H\fwdHull (Ito.rpath (R₁ d).2) (max ((R₁ d).1.toNNReal:ℝ) 0)
      then fwdMap (Ito.rpath (R₁ d).2) (max ((R₁ d).1.toNNReal:ℝ) 0) (localCoord A.embed (e k)) else 0)=_
    rw [hread,max_eq_left T.coe_nonneg]
    change (if localCoord A.embed (e k)∈H\fwdHull W T then fwdMap W T (localCoord A.embed (e k)) else 0)=_
    rw [if_pos hact]
  have hWT : (R₁ d).2 (R₁ d).1.toNNReal=W T := by
    rw [hread]
    change a.W T=a.W (T:ℝ).toNNReal
    rw [Real.toNNReal_coe]
  have hs : (ambientRecordLiveForward R₁ d ∘ localCoord A.embed) (e k)∈
      ambientBankStrip (ambientRecordPassive R₁ d (A.wall L)-(R₁ d).2 (R₁ d).1.toNNReal)
        (ambientRecordPassive R₁ d (A.wall R)-(R₁ d).2 (R₁ d).1.toNNReal) (1/((m:ℝ)+1)) := by
    rw [Function.comp_apply,hF,hleft,hright,hWT]
    exact hstrip
  have h := hm k hk hs
  have hDis := canonical_record_discrepancy_direct (q:=q) hA hW (v:=v) (R₂:=R₂) d hread (ψ:=ψ) (α:=α) hJ (e k) hk
  have hRead := canonical_centered_read (a:=b) (q:=q) (s:=T) (R:=ambientReferenceActiveMean q v R₂ d)
    (ψ:=ψ) (α:=α) hW hW0 hact
  change canonicalLaunchDiscrepancy q A b T (ambientReferenceActiveMean q v R₂ d) ψ α (e k)=
    -ambientRecordPointTarget q A.word v R₁ R₂ J ψ α (d,localCoord A.embed (e k)) at hDis
  rw [hRead] at hDis
  change canonicalCenteredDiscrepancy q A b T (ambientReferenceActiveMean q v R₂ d) ψ α
    (fwdMap W T (localCoord A.embed (e k))) =
      -ambientRecordPointTarget q A.word v R₁ R₂ J ψ α (d,localCoord A.embed (e k)) at hDis
  rw [hDis,abs_neg]
  exact h.trans hn.le

end IGBlueprint.Lib.N4_1
end


set_option autoImplicit false
noncomputable section
open Classical Set Filter Topology MeasureTheory ProbabilityTheory Complex LQGMetric
open scoped NNReal ENNReal
open IGBlueprint InteractingSLE QuantumZipper ConformalImage SupercriticalConformalCovariance Zhan.Retarget
namespace IGBlueprint.Lib.N4_1
open N61_1 N2_2Integrand

set_option maxHeartbeats 4000000 in
theorem experiment_equiv_actual_record {N : Nest} {A B : Launch} {q : ℝ} (hq : 0<q)
    (hN : N.valid) (hA : A.valid N) (hB : B.valid N) (hAB : A.matchesOn N q B) :
    Equivalent (A.experiment N q) (B.experiment N q) := by
  haveI : IsProbabilityMeasure (paired q A.word) := isProbabilityMeasure_paired hq hA.1.1
  haveI : IsProbabilityMeasure (paired q B.word) := isProbabilityMeasure_paired hq hB.1.1
  haveI : IsFiniteMeasure (A.experiment N q) := by unfold Launch.experiment; infer_instance
  haveI : IsFiniteMeasure (B.experiment N q) := by unfold Launch.experiment; infer_instance
  have hAC := experiment_path_equiv hq hN hA hB hAB
  obtain ⟨L,R,x,hL,hRi,hRx,hxm,hm⟩ := exists_common_buffer hN hA hAB
  have hx : x∈Ioo N.inner.r N.middle.r := ⟨hRi.trans hRx,hxm⟩
  have hmL := hm L (by simp)
  have hmR := hm R (by simp)
  let KA := H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)
  let KB := H \ Sec7.targetChange (B.wall x) '' (localCoord B.embed '' points N.outer.inside)
  have hKA : IsHPHull KA := launch_target_outer_hull hN hA hx
  have hKB : IsHPHull KB := launch_target_outer_hull hN hB hx
  let φ := mapOut KA
  let ψ := mapOut KB
  have hφ : IsMapOut KA φ := ConformalImage.isMapOut_mapOut hKA
  have hψ : IsMapOut KB ψ := ConformalImage.isMapOut_mapOut hKB
  obtain ⟨c,nAL,nAR,nBL,nBR,hAL,hAR,hBL,hBR,hc,hu,hv,hcum,hlaw,hmAL,hmAR,hmBL,hmBR,hoAL,hoAR,hoBL,hoBR,hchart⟩ :=
    common_target_words_data hq hN hA hB hAB hx hL.1 hL.2 hRi hRx hmL hmR hKA hKB hφ hψ
  have hL0 : L<0 := hL.2.trans hN.1.1
  have hR0 : 0<R := hN.1.2.1.trans hRi
  have hI : Icc L R⊆Ioo N.outer.l N.outer.r := fun y hy =>
    ⟨(hN.2.2.2.2.1.trans hL.1).trans_le hy.1,hy.2.trans_lt (hRx.trans (hxm.trans hN.2.2.2.2.2.1))⟩
  have hleft (E : Launch) (hE : E.valid N) : E.wall L<0 := by
    rw [← wall_origin hE]
    exact hE.2.2.2.2.2.2.2.2.1 (Ioo_subset_Icc_self (hI ⟨le_rfl,(hL0.trans hR0).le⟩))
      (Ioo_subset_Icc_self (hI ⟨hL0.le,hR0.le⟩)) hL0
  have hright (E : Launch) (hE : E.valid N) : 0<E.wall R := by
    rw [← wall_origin hE]
    exact hE.2.2.2.2.2.2.2.2.1 (Ioo_subset_Icc_self (hI ⟨hL0.le,hR0.le⟩))
      (Ioo_subset_Icc_self (hI ⟨(hL0.trans hR0).le,le_rfl⟩)) hR0
  let u := prefixWord A.word hAL hAR (initialRealChart (A.wall x) φ)
  let v := prefixWord B.word hBL hBR (fun y => initialRealChart (B.wall x) ψ y/c)
  let v' := prefixWord B.word hBL hBR (initialRealChart (B.wall x) ψ)
  have hv' : wdil c v=v' := prefixWord_dilate hBL hBR _ hc
  have hv'r : v'.ready := hv' ▸ prefixWord_normalization_ready hv hc
  have hvnorm : wdil c⁻¹ v'=v := prefixWord_normalize hBL hBR _ hc
  have hunorm : wdil 1 u=u := by simp [wdil]
  let cB : ℝ≥0 := ⟨c^2,sq_nonneg c⟩
  have hcB : cB≠0 := by
    intro he
    have h : (cB:ℝ)=0 := by rw [he,NNReal.coe_zero]
    exact (pow_ne_zero 2 hc.ne') h
  have hsqrtB : √(cB:ℝ)=c := Real.sqrt_sq hc.le
  let F₀ := targetPhysicalChart A x φ
  let G₀ := targetPhysicalChart B x ψ
  obtain ⟨hFc,hFi,_,_⟩ := target_physical_chart hN hA hx hL.1.le hL.2 hRi hRx hKA hφ
  have hFGA : EqOn F₀ (dilation (√((1:ℝ≥0):ℝ))⁻¹ ∘ targetPhysicalChart A x φ)
      (closure (onSphere N.inner.inside)) := by
    intro p hp
    simp only [NNReal.coe_one,Real.sqrt_one,inv_one,Function.comp_apply]
    change F₀ p=dilation 1 (F₀ p)
    have h1 (z : Sph) : dilation 1 z=z := by
      induction z using OnePoint.rec with
      | infty => rfl
      | coe z =>
        change pt ((1:ℂ)*z)=pt z
        rw [one_mul]
    exact (h1 _).symm
  have hFGB : EqOn F₀ (dilation (√(cB:ℝ))⁻¹ ∘ G₀) (closure (onSphere N.inner.inside)) := by
    rw [hsqrtB]
    exact common_reference_chart_normalized hN hc hchart
  have hRef : (chordal q v').map (referenceRecord N G₀)=(chordal q u).map (referenceRecord N F₀) := by
    have h := reference_law_dilate hN hA hB hx hL.1.le hL.2 hRi hRx hKA hKB hφ hψ hc hchart hq hv
    rw [hv',←hlaw] at h
    exact h
  obtain ⟨R₀,hR₀m,hR₀c,hR₀read⟩ := exists_ambient_reference_physical_read (N:=N) hFc hFi
  obtain ⟨eA,XA,fA,hCCA,hLawA⟩ := exists_paired_launch_coupling hq hA.1.1
  obtain ⟨eB,XB,fB,hCCB,hLawB⟩ := exists_paired_launch_coupling hq hB.1.1
  obtain ⟨FA,BA,hCA⟩ := hCCA.2.1
  obtain ⟨FB,BB,hCB⟩ := hCCB.2.1
  haveI := hCA.1
  haveI := hCB.1
  let rA := N2_2.recordedDrive_of_coupling hCA
  let rB := N2_2.recordedDrive_of_coupling hCB
  obtain ⟨σA,hσA,ZA,hZAm,hgeomA,hjointA,pA,MA,CA,hpA,hpairA,hlocalA,hMAm,hCAm,hmeanA,hcovA,hcharA⟩ :=
    launch_conditional_closed_of_coupling hq hN hA hCCA hLawA hCA rA
  obtain ⟨σB,hσB,ZB,hZBm,hgeomB,hjointB,pB,MB,CB,hpB,hpairB,hlocalB,hMBm,hCBm,hmeanB,hcovB,hcharB⟩ :=
    launch_conditional_closed_of_coupling hq hN hB hCCB hLawB hCB rB
  have hZA : eA.law.map ZA=(A.experiment N q).fst :=
    (Measure.map_congr (hgeomA.mono fun _ h=>h.2.2.2.2.1)).trans (experiment_fst_of_coupling hq hN hA hLawA).symm
  have hZB : eB.law.map ZB=(B.experiment N q).fst :=
    (Measure.map_congr (hgeomB.mono fun _ h=>h.2.2.2.2.1)).trans (experiment_fst_of_coupling hq hN hB hLawB).symm
  haveI : IsProbabilityMeasure (A.experiment N q).fst := by
    rw [←hZA]
    exact (Measure.isProbabilityMeasure_map_iff hZAm.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure (B.experiment N q).fst := by
    rw [←hZB]
    exact (Measure.isProbabilityMeasure_map_iff hZBm.aemeasurable).2 inferInstance
  have hGoodA := hgeomA.and hCCA.2.2
  have hGoodA' : ∀ᵐ ω ∂eA.law, (XA ω).generated ∧ (XA ω).toDrive.frozen A.word ∧
      0<σA ω ∧ σA ω≠⊤ ∧ σA ω≤(XA ω).life ∧ ZA ω=A.segment N (XA ω).path ∧
      (∀ t<(σA ω).toNNReal,pt ((XA ω).η t)∉A.embed '' N.inner.edge.trace) ∧
      (σA ω=(XA ω).life ∨ pt ((XA ω).η (σA ω).toNNReal)∈A.embed '' N.inner.edge.trace) :=
    hGoodA.mono fun _ h => ⟨h.1.1,h.2.1,h.1.2⟩
  have hGoodB' : ∀ᵐ ω ∂eB.law, (XB ω).generated ∧ (XB ω).toDrive.frozen B.word ∧
      0<σB ω ∧ σB ω≠⊤ ∧ σB ω≤(XB ω).life ∧ ZB ω=B.segment N (XB ω).path ∧
      (∀ t<(σB ω).toNNReal,pt ((XB ω).η t)∉B.embed '' N.inner.edge.trace) ∧
      (σB ω=(XB ω).life ∨ pt ((XB ω).η (σB ω).toNNReal)∈B.embed '' N.inner.edge.trace) :=
    (hgeomB.and hCCB.2.2).mono fun _ h => ⟨h.1.1,h.2.1,h.1.2⟩
  obtain ⟨GA,RA,hGA,hRAm,hRAc,hRAg,hRAread⟩ := exists_protected_record_reader hN hA
  obtain ⟨GB,RB,hGB,hRBm,hRBc,hRBg,hRBread⟩ := exists_protected_record_reader hN hB
  let RoA := fun d => ((RA d).life,(RA d).W)
  let RoB := fun d => ((RB d).life,(RB d).W)
  have hRoAm : Measurable RoA := (PathMeasurable.measurable_life.comp hRAm).prodMk
    (measurable_pi_iff.2 fun t => (N4_1Stage.measurable_W_at t).comp hRAm)
  have hRoBm : Measurable RoB := (PathMeasurable.measurable_life.comp hRBm).prodMk
    (measurable_pi_iff.2 fun t => (N4_1Stage.measurable_W_at t).comp hRBm)
  have hRoAc : ∀ d, Continuous (RoA d).2 := fun d => (hRAc d).1
  have hRoBc : ∀ d, Continuous (RoB d).2 := fun d => (hRBc d).1
  have hRoAread := protected_record_driver_read hN hA (R:=RA) (fun a d hg hW h0 hp hf hfr hpath htr =>
    (hRAread a d hg hW h0 hp hf hfr hpath htr).2)
  have hRoBread := protected_record_driver_read hN hB (R:=RB) (fun a d hg hW h0 hp hf hfr hpath htr =>
    (hRBread a d hg hW h0 hp hf hfr hpath htr).2)
  have hStageA := (launch_record_stage_ae hN hA hZAm hGA hRAm hRAc hRAg hRAread hGoodA' hCA.2.1.1.2.2.2.2).1
  have hStageB := (launch_record_stage_ae hN hB hZBm hGB hRBm hRBc hRBg hRBread hGoodB' hCB.2.1.1.2.2.2.2).1
  rw [hZA] at hStageA
  rw [hZB] at hStageB
  have hStageB' := hAC.1.ae_le hStageB
  obtain ⟨d₀,h₀A,h₀B⟩ := (hStageA.and hStageB').exists
  let a₀ := recordForceStage A.word (RA d₀)
  let b₀ := recordForceStage B.word (RB d₀)
  obtain ⟨hJoA,hdA,hiA,hψHA,hndA,hEqA,hJA,α,hα,hαlim⟩ :=
    launch_initial_record_chart hN hA hx hL.1.le hL.2 hRi hRx (hleft A hA) (hright A hA)
      h₀A.1 (hRAc d₀).1 h₀A.2.1 h₀A.2.2.1 h₀A.2.2.2.1.ge (fun t _=>h₀A.2.2.2.2.2.1 t)
  obtain ⟨hJoB,hdB,hiB,hψHB,hndB,hEqB,hJB,β,hβ,hβlim⟩ :=
    launch_initial_record_chart hN hB hx hL.1.le hL.2 hRi hRx (hleft B hB) (hright B hB)
      h₀B.1 (hRBc d₀).1 h₀B.2.1 h₀B.2.2.1 h₀B.2.2.2.1.ge (fun t _=>h₀B.2.2.2.2.2.1 t)
  let JA := H∩(Sec7.targetChange (A.wall x)) ⁻¹' KAᶜ
  let JB := H∩(Sec7.targetChange (B.wall x)) ⁻¹' KBᶜ
  let ψA := fun z => φ (Sec7.targetChange (A.wall x) z)-(recordImageValue (A.wall x) KA (fun _ => 0) 0:ℂ)
  let ψB := fun z => ψ (Sec7.targetChange (B.wall x) z)-(recordImageValue (B.wall x) KB (fun _ => 0) 0:ℂ)
  have hchart' := common_initial_outer_scale hN hA hB hx hL.1.le hL.2 hRi hRx hKA hKB hφ hψ hc hchart
  have hchartN : EqOn (fun z => ψB (localCoord B.embed z)/(c:ℂ)) (ψA ∘ localCoord A.embed)
      (points N.outer.inside) := by
    intro z hz
    change ψB (localCoord B.embed z)/(c:ℂ)=ψA (localCoord A.embed z)
    have hA' : ψA (localCoord A.embed z)=targetInitialChart (A.wall x) φ (localCoord A.embed z) := hEqA (hJA hz)
    have hB' : ψB (localCoord B.embed z)=targetInitialChart (B.wall x) ψ (localCoord B.embed z) := hEqB (hJB hz)
    rw [hA',hB',hchart' z hz]
    exact mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr hc.ne')
  have hlift := common_reference_lift hN hA hB hAB hx hL hφ hψ hα hβ hαlim hβlim
  let ΨA := JA.piecewise ψA (fun _=>0)
  let ΨB := JB.piecewise (fun z=>ψB z/(c:ℂ)) (fun _=>0)
  let αA := JA.piecewise α (fun _=>0)
  let αB := JB.piecewise β (fun _=>0)
  have hcharts : EqOn (ΨA ∘ localCoord A.embed) (ΨB ∘ localCoord B.embed) (points N.outer.inside) := by
    intro z hz
    change ΨA (localCoord A.embed z)=ΨB (localCoord B.embed z)
    rw [show ΨA (localCoord A.embed z)=ψA (localCoord A.embed z) from piecewise_eq_of_mem _ _ _ (hJA hz),
      show ΨB (localCoord B.embed z)=ψB (localCoord B.embed z)/(c:ℂ) from piecewise_eq_of_mem _ _ _ (hJB hz)]
    exact (hchartN hz).symm
  have hlifts : EqOn (fun z=>αA (localCoord A.embed z)+A.arg z)
      (fun z=>αB (localCoord B.embed z)+B.arg z) (points N.outer.inside) := by
    intro z hz
    change αA (localCoord A.embed z)+A.arg z=αB (localCoord B.embed z)+B.arg z
    rw [show αA (localCoord A.embed z)=α (localCoord A.embed z) from piecewise_eq_of_mem _ _ _ (hJA hz),
      show αB (localCoord B.embed z)=β (localCoord B.embed z) from piecewise_eq_of_mem _ _ _ (hJB hz)]
    exact hlift hz
  have hJAphys : localCoord A.embed '' points N.middle.inside⊆JA := by
    rintro _ ⟨z,hz,rfl⟩
    exact hJA (middle_subset_outer hN hz)
  have hJBphys : localCoord B.embed '' points N.middle.inside⊆JB := by
    rintro _ ⟨z,hz,rfl⟩
    exact hJB (middle_subset_outer hN hz)
  let dA := fun d z => ambientRecordPointTarget q A.word u RoA R₀ JA ΨA αA (d,localCoord A.embed z)
  let dB := fun d z => ambientRecordPointTarget q B.word v RoB R₀ JB ΨB αB (d,localCoord B.embed z)
  have htest (ξ : Test N.middle.inside) :
      ∃ (m : ℝ) (j : Curve → ℝ),
      (∀ᵐ d ∂(A.experiment N q).fst, Integrable (fun z=>dA d z*ξ z) ∧
        Integrable (fun z=>chi q*(α (localCoord A.embed z)+A.arg z)*ξ z) ∧
        MA d ξ=m-j d-against (fun z=>chi q*(α (localCoord A.embed z)+A.arg z)) ξ-against (dA d) ξ) ∧
      (∀ᵐ d ∂(B.experiment N q).fst, Integrable (fun z=>dB d z*ξ z) ∧
        Integrable (fun z=>chi q*(β (localCoord B.embed z)+B.arg z)*ξ z) ∧
        MB d ξ=m-j d-against (fun z=>chi q*(β (localCoord B.embed z)+B.arg z)) ξ-against (dB d) ξ) := by
    obtain ⟨ξA,_,hξA⟩ := ambient_test_push hJoA hdA hiA hψHA hndA (pA ξ) ((hpA ξ).trans hJAphys)
    obtain ⟨ξB,_,hξB⟩ := ambient_test_push hJoB hdB hiB hψHB hndB (pB ξ) ((hpB ξ).trans hJBphys)
    have hpairRef := ambient_common_reference_test ξ (pA ξ) (pB ξ) ξA ξB (fun f=>hpairA f ξ)
      (fun f=>hpairB f ξ) hξA hξB hc (hchartN.mono (middle_subset_outer hN))
    obtain ⟨j,hjm,hjlim⟩ := exists_ambient_full_reference_law hN hA hx hL.1.le hL.2 hRi hRx hKA hφ hq hu
      hR₀m hR₀c hR₀read ξA
    have hRefScalars := ambient_paired_reference_scalars (c:=cB) hcB hu.1
      (show (wdil (√(cB:ℝ))⁻¹ v').ordered by rw [hsqrtB,hvnorm]; exact hv.1)
      (fun s r=>by rw [hsqrtB,hvnorm]; exact hcum s r) ξA ξB (by rw [hsqrtB]; exact hpairRef)
      hRef.symm hjlim
    have hAmean := ambient_completed_physical_mean hN hA hx hL.1.le hL.2 hRi hRx (hleft A hA) (hright A hA)
      hKA hq hAL hAR (fun i=>⟨(hmAL i).1.le,hA.1.1.2.1 _⟩) (fun i=>⟨hA.1.1.2.2.2 _,(hmAR i).2.le⟩)
      (fun i hi=>(hoAL i hi).le) (fun i hi=>(hoAR i hi).le) hu hCA hCCA.1 rA hσA hGoodA'
      ξ (pA ξ) ξA ξA (fun f=>hpairA f ξ) hMAm hZAm (hmeanA ξ) hFc hFi
      (c:=1) one_ne_zero hR₀m hR₀c hR₀read hRoAm hRoAc hRoAread hjm
      (fun f=>by simp) hJoA.measurableSet hdA.continuousOn hψHA hα.1 hα.2 hαlim
      ((hpA ξ).trans hJAphys) hξA hJAphys hFGA (by
        simp only [NNReal.coe_one,Real.sqrt_one,inv_one]
        change TendstoInMeasure ((chordal q u).map (referenceRecord N F₀))
          (ambientReferenceSum q (wdil 1 u) R₀ ξA) atTop j
        rw [hunorm]
        exact hjlim)
    have hBmean := ambient_completed_physical_mean hN hB hx hL.1.le hL.2 hRi hRx (hleft B hB) (hright B hB)
      hKB hq hBL hBR (fun i=>⟨(hmBL i).1.le,hB.1.1.2.1 _⟩) (fun i=>⟨hB.1.1.2.2.2 _,(hmBR i).2.le⟩)
      (fun i hi=>(hoBL i hi).le) (fun i hi=>(hoBR i hi).le) hv'r hCB hCCB.1 rB hσB hGoodB'
      ξ (pB ξ) ξB ξA (fun f=>hpairB f ξ) hMBm hZBm (hmeanB ξ) hFc hFi
      hcB hR₀m hR₀c hR₀read hRoBm hRoBc hRoBread hjm (by rw [hsqrtB]; exact hpairRef)
      hJoB.measurableSet hdB.continuousOn hψHB hβ.1 hβ.2 hβlim
      ((hpB ξ).trans hJBphys) hξB hJBphys hFGB hRefScalars.2
    rw [hZA] at hAmean
    rw [hZB] at hBmean
    refine ⟨against (u.mean q) ξA,j,?_,?_⟩
    · simpa only [NNReal.coe_one,Real.sqrt_one,inv_one,ofReal_one,div_one,hunorm,dA,ΨA,αA,ψA,JA,KA,φ,u,RoA] using hAmean
    · rw [←hRefScalars.1] at hBmean
      simpa only [hsqrtB,hvnorm,dB,ΨB,αB,ψB,JB,KB,ψ,v,v',RoB] using hBmean
  have hTestMean := ambient_paired_physical_means hAC.1 (M₁:=MA) (M₂:=MB) (d₁:=dA) (d₂:=dB)
    (fun z hz => congrArg (fun t=>chi q*t) (hlift (middle_subset_outer hN hz))) htest
  obtain ⟨D,hD⟩ := TopologicalSpace.exists_dense_seq ℂ
  have hgridA := ambient_completed_launch_bank_grid hN hA hx hL.1.le hL.2 hRi hRx (hleft A hA) (hright A hA)
    hKA hq hAL hAR (fun i=>⟨(hmAL i).1.le,hA.1.1.2.1 _⟩) (fun i=>⟨hA.1.1.2.2.2 _,(hmAR i).2.le⟩)
    hoAL hoAR hu hCA hCCA.1 rA hσA hGoodA' hFc hFi (c:=1) one_ne_zero hR₀m hR₀c hR₀read
    hRoAm hRoAc hRoAread hZAm D (v₀:=u) hu.1 hJoA.measurableSet
    (by simpa only [NNReal.coe_one,Real.sqrt_one,ofReal_one,div_one] using hdA.continuousOn)
    hα.1 hα.2 hαlim hJA hFGA
    (by simp only [NNReal.coe_one,Real.sqrt_one,inv_one]; change (wdil 1 u).ordered; rw [hunorm]; exact hu.1)
    (fun s r=>by simp only [NNReal.coe_one,Real.sqrt_one,inv_one]; change u.cum s r=(wdil 1 u).cum s r; rw [hunorm])
  have hgridB := ambient_completed_launch_bank_grid hN hB hx hL.1.le hL.2 hRi hRx (hleft B hB) (hright B hB)
    hKB hq hBL hBR (fun i=>⟨(hmBL i).1.le,hB.1.1.2.1 _⟩) (fun i=>⟨hB.1.1.2.2.2 _,(hmBR i).2.le⟩)
    hoBL hoBR hv'r hCB hCCB.1 rB hσB hGoodB' hFc hFi hcB hR₀m hR₀c hR₀read
    hRoBm hRoBc hRoBread hZBm D (v₀:=u) hu.1 hJoB.measurableSet
    (by rw [hsqrtB]; exact hdB.continuousOn.div_const _) hβ.1 hβ.2 hβlim hJB hFGB
    (by rw [hsqrtB,hvnorm]; exact hv.1) (fun s r=>by rw [hsqrtB,hvnorm]; exact hcum s r)
  rw [hZA] at hgridA
  rw [hZB] at hgridB
  have hGridA : ∀ᵐ d ∂(A.experiment N q).fst, ambientPhysicalBankGrid D (points N.outer.inside)
      (ambientRecordPassive RoA d (A.wall L)-(RoA d).2 (RoA d).1.toNNReal)
      (ambientRecordPassive RoA d (A.wall R)-(RoA d).2 (RoA d).1.toNNReal)
      (ambientRecordLiveForward RoA d ∘ localCoord A.embed) (dA d) := by
    simpa only [NNReal.coe_one,Real.sqrt_one,ofReal_one,div_one,dA,ΨA,αA,JA,KA,ψA,φ,RoA] using hgridA
  have hGridB : ∀ᵐ d ∂(B.experiment N q).fst, ambientPhysicalBankGrid D (points N.outer.inside)
      (ambientRecordPassive RoB d (B.wall L)-(RoB d).2 (RoB d).1.toNNReal)
      (ambientRecordPassive RoB d (B.wall R)-(RoB d).2 (RoB d).1.toNNReal)
      (ambientRecordLiveForward RoB d ∘ localCoord B.embed)
      (fun z=>ambientRecordPointTarget q B.word u RoB R₀ JB ΨB αB (d,localCoord B.embed z)) := by
    simpa only [hsqrtB,ΨB,αB,JB,KB,ψB,ψ,RoB] using hgridB
  have hcovA' (i j : CoordJ) := launch_record_covariance_ae hN hA hZAm
    (hGoodA'.mono fun _ h=>⟨h.1,h.2.1.1,h.2.2⟩) (pA (comb N.middle.inside i)) (pA (comb N.middle.inside j))
    (hCAm i j) (hcovA i j)
  have hcovB' (i j : CoordJ) := launch_record_covariance_ae hN hB hZBm
    (hGoodB'.mono fun _ h=>⟨h.1,h.2.1.1,h.2.2⟩) (pB (comb N.middle.inside i)) (pB (comb N.middle.inside j))
    (hCBm i j) (hcovB i j)
  have hCovA := ae_all_iff.2 fun i=>ae_all_iff.2 fun j=>hcovA' i j
  have hCovB := ae_all_iff.2 fun i=>ae_all_iff.2 fun j=>hcovB' i j
  rw [hZA] at hCovA
  rw [hZB] at hCovB
  have htrace : ∀ᵐ d ∂(A.experiment N q).fst, d.trace⊆closure (onSphere N.inner.inside) := by
    rw [←hZA]
    apply (ae_map_iff hZAm.aemeasurable (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet).2
    filter_upwards [hgeomA] with ω h
    rw [h.2.2.2.2.1]
    exact physical_segment_trace_inner hN hA (by simpa [realPt] using N4_3Start.path_start h.1) (trace_path_subset h.1)
  apply experiment_equiv_of_field_fibers hq hN hA hB hAB
  filter_upwards [htrace,hStageA,hStageB',hCovA,hAC.1.ae_le hCovB,hcharA,hAC.1.ae_le hcharB,
    hTestMean,hGridA,hAC.1.ae_le hGridB] with d hd hsta hstb hca hcb hcha hchb htest hga hgb
  let a := recordForceStage A.word (RA d)
  let b := recordForceStage B.word (RB d)
  let s := a.life.toNNReal
  let t := b.life.toNNReal
  obtain ⟨haga,ha0,hs,hal,hap,hcapA,haL,haR⟩ := hsta
  obtain ⟨hbga,hb0,ht,hbl,hbp,hcapB,hbL,hbR⟩ := hstb
  have haw : Continuous a.W := (hRAc d).1
  have hbw : Continuous b.W := (hRBc d).1
  obtain ⟨p⟩ := generated_record_protection hN hA hx hL.1.le hL.2 hRi hRx haga haw ha0 hs hal.ge (fun r _=>hcapA r) hφ
  obtain ⟨r⟩ := generated_record_protection hN hB hx hL.1.le hL.2 hRi hRx hbga hbw hb0 ht hbl.ge (fun r _=>hcapB r) hψ
  have hCov₁ (i j : CoordJ) : CA d i j=greenCov (H\(a.η '' Icc 0 s))
      (pA (comb N.middle.inside i)) (pA (comb N.middle.inside j)) := by
    rw [hca i j,←hap]
    exact record_stage_cov_read haga hs hal _ _
  have hCov₂ (i j : CoordJ) : CB d i j=greenCov (H\(b.η '' Icc 0 t))
      (pB (comb N.middle.inside i)) (pB (comb N.middle.inside j)) := by
    rw [hcb i j,←hbp]
    exact record_stage_cov_read hbga ht hbl _ _
  let Mref := ambientReferenceActiveMean q u R₀ d
  have hRefMean : ambientReferenceActiveMean q v R₀ d=Mref := by
    funext z
    exact (ambient_cumulative_reference_active_mean hu.1 hv.1 hcum q R₀ d z).symm
  have hDisA := canonical_record_discrepancy_direct (q:=q) hA haw (v:=u) (R₂:=R₀) d (show RoA d=((RA d).life,(RA d).W) from rfl)
    (ψ:=ΨA) (α:=αA) hJA
  have hDisB := canonical_record_discrepancy_direct (q:=q) hB hbw (v:=v) (R₂:=R₀) d (show RoB d=((RB d).life,(RB d).W) from rfl)
    (ψ:=ΨB) (α:=αB) hJB
  let δ := fun z=>canonicalLaunchDiscrepancy q A a s Mref ΨA αA z-
    canonicalLaunchDiscrepancy q B b t Mref ΨB αB z
  have hEqδ : ∀ z∈points N.outer.inside, δ z=dB d z-dA d z := by
    intro z hz
    have ha := hDisA z hz
    have hb := hDisB z hz
    rw [hRefMean] at hb
    change canonicalLaunchDiscrepancy q A a s Mref ΨA αA z= -dA d z at ha
    change canonicalLaunchDiscrepancy q B b t Mref ΨB αB z= -dB d z at hb
    unfold δ
    rw [ha,hb]
    ring
  have htesteq (ξ : Test N.middle.inside) : (fun z=>δ z*ξ z)=(fun z=>(dB d z-dA d z)*ξ z) := by
    funext z
    by_cases hz : z∈points N.middle.inside
    · rw [hEqδ z (middle_subset_outer hN hz)]
    · rw [image_eq_zero_of_notMem_tsupport (fun h=>hz (ξ.tsupport_subset h)),mul_zero,mul_zero]
  have hInt (ξ : Test N.middle.inside) : Integrable (fun z=>δ z*ξ z) := by rw [htesteq]; exact htest.1 ξ
  have hMean (ξ : Test N.middle.inside) : MA d ξ-MB d ξ=∫ z,δ z*ξ z := by
    rw [htesteq]
    exact htest.2 ξ
  have haLc (i : Fin A.word.left.length) : Continuous (a.toDrive.left A.word i) := by rw [recordForceStage_left]; exact recordLeft_continuous haw _
  have haRc (i : Fin A.word.right.length) : Continuous (a.toDrive.right A.word i) := by rw [recordForceStage_right]; exact recordRight_continuous haw _
  have hbLc (i : Fin B.word.left.length) : Continuous (b.toDrive.left B.word i) := by rw [recordForceStage_left]; exact recordLeft_continuous hbw _
  have hbRc (i : Fin B.word.right.length) : Continuous (b.toDrive.right B.word i) := by rw [recordForceStage_right]; exact recordRight_continuous hbw _
  have haL0 (i : Fin A.word.left.length) : a.toDrive.left A.word i 0=A.word.xL i := by
    rw [recordForceStage_left]; exact recordLeft_zero haw ha0 (hA.1.1.2.1 i)
  have haR0 (i : Fin A.word.right.length) : a.toDrive.right A.word i 0=A.word.xR i := by
    rw [recordForceStage_right]; exact recordRight_zero haw ha0 (hA.1.1.2.2.2 i)
  have hbL0 (i : Fin B.word.left.length) : b.toDrive.left B.word i 0=B.word.xL i := by
    rw [recordForceStage_left]; exact recordLeft_zero hbw hb0 (hB.1.1.2.1 i)
  have hbR0 (i : Fin B.word.right.length) : b.toDrive.right B.word i 0=B.word.xR i := by
    rw [recordForceStage_right]; exact recordRight_zero hbw hb0 (hB.1.1.2.2.2 i)
  have hbankA := canonical_record_grid_bound hA haw ha0 (v:=u) (R₂:=R₀)
    (d:=d) (show RoA d=((RA d).life,(RA d).W) from rfl) hJA p.leftFlow p.rightFlow hga
  have hbankB := canonical_record_grid_bound hB hbw hb0 (v:=u) (R₂:=R₀)
    (d:=d) (show RoB d=((RB d).life,(RB d).W) from rfl) hJB r.leftFlow r.rightFlow hgb
  exact actual_pair_field_of_canonical_grid hN hA hB hAB hd haga hbga haw hbw ha0 hb0 hs ht hal hbl hap hbp
    haLc haRc hbLc hbRc haL haR hbL hbR haL0 haR0 hbL0 hbR0 hx hL.1.le hL.2 hRi hRx
    (hleft A hA) (hright A hA) (hleft B hB) (hright B hB) hD hcharts hlifts pA pB hpairA hpairB
    (MA d) (MB d) (CA d) (CB d) hCov₁ hCov₂ hcha hchb hInt hMean hbankA hbankB

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.experiment_equiv_actual_record

namespace IGBlueprint
theorem n4_1 (q : ℝ) (hq : 0 < q) :
    (∀ (N : Nest) (A B : Launch), N.valid → A.valid N → B.valid N → A.matchesOn N q B →
      Equivalent (A.experiment N q) (B.experiment N q) ∧
      ∃ G, Measurable G ∧ A.agreement N q G ∧ B.agreement N q G) ∧
    (∀ (C : Corridor) (V : Window) (w : Word) (m : ℂ → ℝ), C.fits V →
      w.ordered → Harmonic (points V) m → C.matched q w m → C.comparison V q w m) := by
  exact Lib.N4_1.n4_1_of hq (fun N A B hN hA hB hAB =>
    Lib.N4_1.experiment_equiv_actual_record hq hN hA hB hAB) (Lib.N4_1.corridor_clause q)


theorem n4_6 (k : ℝ) (hk : ordinary k) (s : Side) (v : ℝ) (hv : -2 < v) :
    (∀ N : Nest, N.valid → InteriorRecordGraph N k ∧ BoundaryRecordGraph N k v s) ∧
    (∀ (C : Cap) (A B : BankView), C.valid → A.good C v s → B.good C v s →
      (∀ x ∈ Ioo C.l C.r, ∃ l,
        Tendsto A.a (𝓝[points C.inside] (x : ℂ)) (𝓝 l) ∧
        Tendsto B.a (𝓝[points C.inside] (x : ℂ)) (𝓝 l)) →
      ∀ J : Measure ((Curve × HField) × (Curve × HField)), IsProbabilityMeasure J →
        J.map Prod.fst ≪ paired k A.w → J.map Prod.snd ≪ paired k B.w →
        ∀ᵐ p ∂J, A.read C k p.1.2 = B.read C k p.2.2 →
          BankView.agreesPast C A B p.1.1 p.2.1) := by
  exact Lib.N4_6Complete.of_launch41 hk (n4_1 k hk.1).1 s hv


end IGBlueprint
#print axioms IGBlueprint.n4_1
#print axioms IGBlueprint.n4_6
