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



/-- On the canonical physical record the force and geometry reads
are the exact ones of the stopped generated stage. The certificate
of closed force evolution is measurable. -/
set_option maxHeartbeats 1500000 in
theorem exists_launch_force_record_reader {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N) :
    ∃ (G : Set Curve) (R : Curve → Stage) (Gf : Set Curve), MeasurableSet G ∧ Measurable R∧
      MeasurableSet Gf ∧
      (∀ d, Continuous (R d).W ∧ Continuous (R d).η) ∧
      (∀ d∈G, (R d).generated ∧ (R d).W 0=0 ∧ 0<(R d).life ∧ (R d).life≠⊤ ∧
        (R d).path=launchRecordMap N A d ∧ ∀ t : ℝ≥0, (R d).η t∈launchClosedCap N A) ∧
      (∀ d∈Gf,
        let b := recordForceStage A.word (R d)
        let W := fun u : ℝ => b.W u.toNNReal
        let T := b.life.toNNReal
        (∀ i, ClosedForce W (fun u => b.toDrive.left A.word i u.toNNReal) T) ∧
        (∀ i, ClosedForce W (fun u => b.toDrive.right A.word i u.toNNReal) T)) ∧
      ∀ {q : ℝ} (a : Stage) (β : ℝ≥0 → ℝ) (T : ℝ≥0), a.generated → a.toDrive.frozen A.word →
        IsIntegratedSLEPath q A.word.xL A.word.xR A.word.ρL A.word.ρR a.W
          (fun i => a.toDrive.left A.word i) (fun i => a.toDrive.right A.word i) β a.life →
        0<T → (T:ℝ≥0∞)≤a.life →
        (∀ t<T, pt (a.η t)∉A.embed '' N.inner.edge.trace) →
        ((T:ℝ≥0∞)=a.life ∨ pt (a.η T)∈A.embed '' N.inner.edge.trace) →
        let d := A.segment N a.path
        let c := R d
        let b := recordForceStage A.word c
        d∈G ∩ Gf ∧ b.life=T ∧ b.W=(actualStoppedStage a T).W ∧ b.η=(actualStoppedStage a T).η ∧
        (∀ i, EqOn (b.toDrive.left A.word i) (a.toDrive.left A.word i) (Icc 0 T)) ∧
        (∀ i, EqOn (b.toDrive.right A.word i) (a.toDrive.right A.word i) (Icc 0 T)) := by
  obtain ⟨G,R,hG,hRm,hRc,hRg,hRead⟩ := exists_protected_record_reader hN hA
  let W : Curve → ℝ≥0 → ℝ := fun d => (R d).W
  let T : Curve → ℝ≥0 := fun d => (R d).life.toNNReal
  let L (i : Fin A.word.left.length) (d : Curve) := recordLeft (A.word.xL i) (W d)
  let V (i : Fin A.word.right.length) (d : Curve) := recordRight (A.word.xR i) (W d)
  let Gf := {d | (∀ i, ClosedForce (fun u : ℝ => W d u.toNNReal) (fun u => L i d u.toNNReal) (T d)) ∧
    (∀ i, ClosedForce (fun u : ℝ => W d u.toNNReal) (fun u => V i d u.toNNReal) (T d))}
  have hT : Measurable T := ENNReal.measurable_toNNReal.comp (PathMeasurable.measurable_life.comp hRm)
  have hW (t : ℝ≥0) : Measurable (fun d => W d t) := (N4_1Stage.measurable_W_at t).comp hRm
  have hWc (d : Curve) : Continuous (W d) := (hRc d).1
  have hWa : Adapted (⊤ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Curve)) (fun t d => W d t) := hW
  have hWL (i : Fin A.word.left.length) (t : ℝ≥0) : Measurable (fun d => L i d t) :=
    adapted_recordLeft hWa hWc (A.word.xL i) t
  have hWR (i : Fin A.word.right.length) (t : ℝ≥0) : Measurable (fun d => V i d t) :=
    adapted_recordRight hWa hWc (A.word.xR i) t
  have hL (i : Fin A.word.left.length) (d : Curve) : Continuous (L i d) := recordLeft_continuous (hWc d) _
  have hV (i : Fin A.word.right.length) (d : Curve) : Continuous (V i d) := recordRight_continuous (hWc d) _
  have hjW : Measurable (fun p : Curve × ℝ => W p.1 p.2.toNNReal) :=
    (measurable_uncurry_of_continuous_of_measurable hWc hW).comp
      ((continuous_real_toNNReal.measurable.comp measurable_snd).prodMk measurable_fst)
  have hjL (i : Fin A.word.left.length) : Measurable (fun p : Curve × ℝ => L i p.1 p.2.toNNReal) :=
    (measurable_uncurry_of_continuous_of_measurable (hL i) (hWL i)).comp
      ((continuous_real_toNNReal.measurable.comp measurable_snd).prodMk measurable_fst)
  have hjV (i : Fin A.word.right.length) : Measurable (fun p : Curve × ℝ => V i p.1 p.2.toNNReal) :=
    (measurable_uncurry_of_continuous_of_measurable (hV i) (hWR i)).comp
      ((continuous_real_toNNReal.measurable.comp measurable_snd).prodMk measurable_fst)
  have hGf : MeasurableSet Gf := by
    change MeasurableSet ({d | ∀ i, ClosedForce (fun u : ℝ => W d u.toNNReal) (fun u => L i d u.toNNReal) (T d)} ∩
      {d | ∀ i, ClosedForce (fun u : ℝ => W d u.toNNReal) (fun u => V i d u.toNNReal) (T d)})
    rw [setOf_forall,setOf_forall]
    exact (MeasurableSet.iInter fun i => measurableSet_closedForce hT hjW (hjL i)
      (fun d => (hL i d).comp continuous_real_toNNReal)).inter (MeasurableSet.iInter fun i =>
        measurableSet_closedForce hT hjW (hjV i) (fun d => (hV i d).comp continuous_real_toNNReal))
  refine ⟨G,R,Gf,hG,hRm,hGf,hRc,hRg,?_,?_⟩
  · intro d hd
    exact ⟨fun i => by rw [recordForceStage_left]; exact hd.1 i,
      fun i => by rw [recordForceStage_right]; exact hd.2 i⟩
  · intro q a β t hg hf hp ht htl hbefore hterm d c b
    let a' := actualStoppedStage a t
    obtain ⟨hag,hap,hat,_⟩ := actual_launch_record_stage hN hA hg hf.1 ht htl hbefore hterm
    have haw : Continuous a'.W := hf.1.comp (continuous_const.min continuous_id)
    have ha0 : a'.W 0=0 := by simpa [a'] using hp.1
    have hafr (u : ℝ≥0) (hu : a'.life≤u) : a'.W u=a'.W a'.life.toNNReal := by
      have hu' : t≤u := ENNReal.coe_le_coe.1 hu
      simp [a',min_eq_left hu']
    obtain ⟨hd,hcl,hcw,hcη⟩ := hRead a' d hag haw ha0 (ENNReal.coe_pos.2 ht)
      ENNReal.coe_ne_top hafr hap hat
    have hcl' : c.life=t := hcl
    have hcw' : c.W=a'.W := hcw
    have hη' : c.η=a'.η := hcη
    have hprefix : EqOn c.W a.W (Icc 0 t) := fun u hu => by rw [hcw']; exact congrArg a.W (min_eq_right hu.2)
    obtain ⟨hL',hV'⟩ := recordForceStage_actual_prefix hf hp ht htl (hRc d).1 hprefix
    obtain ⟨_,_,_,_,hLc,hRc',_,_,_⟩ := actual_stopped_force_data hf hp ht htl
    have hW'e : EqOn (fun u : ℝ => a'.W u.toNNReal) (fun u => b.W u.toNNReal) (Icc 0 (t:ℝ)) :=
      fun u hu => by rw [show b.W=c.W from rfl,hcw']
    have hLf (i : Fin A.word.left.length) : ClosedForce (fun u : ℝ => b.W u.toNNReal)
        (fun u => b.toDrive.left A.word i u.toNNReal) t := by
      refine (hLc i).congr_prefix t.coe_nonneg hW'e ?_
      intro u hu
      change a.toDrive.left A.word i (min t u.toNNReal)=b.toDrive.left A.word i u.toNNReal
      rw [min_eq_right (Real.toNNReal_le_iff_le_coe.2 hu.2)]
      exact (hL' i ⟨bot_le,Real.toNNReal_le_iff_le_coe.2 hu.2⟩).symm
    have hVf (i : Fin A.word.right.length) : ClosedForce (fun u : ℝ => b.W u.toNNReal)
        (fun u => b.toDrive.right A.word i u.toNNReal) t := by
      refine (hRc' i).congr_prefix t.coe_nonneg hW'e ?_
      intro u hu
      change a.toDrive.right A.word i (min t u.toNNReal)=b.toDrive.right A.word i u.toNNReal
      rw [min_eq_right (Real.toNNReal_le_iff_le_coe.2 hu.2)]
      exact (hV' i ⟨bot_le,Real.toNNReal_le_iff_le_coe.2 hu.2⟩).symm
    have hdf : d∈Gf := by
      change (∀ i,ClosedForce (fun u : ℝ => c.W u.toNNReal) (fun u => L i d u.toNNReal) c.life.toNNReal) ∧ _
      rw [hcl',ENNReal.toNNReal_coe]
      exact ⟨fun i => by simpa only [b,recordForceStage_W,recordForceStage_left,L,W,c] using hLf i,
        fun i => by simpa only [b,recordForceStage_W,recordForceStage_right,V,W,c] using hVf i⟩
    exact ⟨⟨hd,hdf⟩,hcl',hcw',hη',hL',hV'⟩

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.exists_launch_force_record_reader
