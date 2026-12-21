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
import IGBlueprint.Lib.N4_1AmbientReferenceRecordStopRead
import IGBlueprint.Lib.N4_1LaunchExperimentPair
import IGBlueprint.Lib.N4_1ConditionalObservation
import IGBlueprint.Lib.N4_1ProtectedRecord
import IGBlueprint.Lib.N4_1RecordForceGeometry
import IGBlueprint.Lib.N4_1OriginalStageRecord
import IGBlueprint.Lib.N4_1ClosedStageForce
import IGBlueprint.Lib.N4_1ClosedForcePath
import IGBlueprint.Lib.N21_1PairCodeIntegrals
import IGBlueprint.Lib.N4_1GeneratedRecordProtection
import IGBlueprint.Lib.N4_1LaunchRecordRead
import IGBlueprint.Lib.N4_1Stage
import IGBlueprint.Lib.N61_1B
import IGBlueprint.Lib.N4_1CommonReferenceLaw
import IGBlueprint.Lib.N4_1OuterScaleRead
import IGBlueprint.Lib.N4_1AmbientInitialLift
import IGBlueprint.Lib.N4_1AmbientTestPush
import IGBlueprint.Lib.N4_1ProtectedChartInitial
import IGBlueprint.Lib.N4_1RecordControlVector
import IGBlueprint.Lib.N4_1PhysicalReferenceRead
import IGBlueprint.Lib.N4_1CommonReferenceLift


set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex QuantumZipper InteractingSLE IGBlueprint
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N4_1Cut N2_2Integrand N21_1Pair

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
open Set Filter Topology Complex MeasureTheory
open scoped NNReal ENNReal
open IGBlueprint InteractingSLE QuantumZipper ConformalImage SupercriticalConformalCovariance Zhan.Retarget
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
open Classical Set Filter Topology MeasureTheory ProbabilityTheory Complex LQGMetric
open scoped NNReal ENNReal
open IGBlueprint InteractingSLE QuantumZipper ConformalImage SupercriticalConformalCovariance Zhan.Retarget
namespace IGBlueprint.Lib.N4_1
open N61_1 N2_2Integrand


set_option maxHeartbeats 4000000 in
theorem experiment_equiv_actual_record_mean_trial {N : Nest} {A B : Launch} {q : ℝ} (hq : 0<q)
    (hN : N.valid) (hA : A.valid N) (hB : B.valid N) (hAB : A.matchesOn N q B) :
    True := by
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
  exact True.intro

end IGBlueprint.Lib.N4_1
