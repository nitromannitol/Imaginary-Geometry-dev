import IGBlueprint.Lib.N4_1ProtectedRecord
import IGBlueprint.Lib.N4_1RecordForceGeometry
import IGBlueprint.Lib.N4_1OriginalStageRecord
import IGBlueprint.Lib.N4_1ClosedStageForce
import IGBlueprint.Lib.N4_1ClosedForcePath
import IGBlueprint.Lib.N21_1PairCodeIntegrals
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
#print axioms IGBlueprint.Lib.N4_1.record_force_closed_measurable
#print axioms IGBlueprint.Lib.N4_1.record_force_closed_of_actual
#print axioms IGBlueprint.Lib.N4_1.launch_record_stage_ae
