import IGBlueprint.Lib.N5_3MarkedChart
import IGBlueprint.Lib.N5_3PastedContact

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set Topology Metric Filter MeasureTheory
open scoped Classical
namespace IGBlueprint.Lib.N5_3
open IGBlueprint N3_2 N6_6Region
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
local instance : CompactSpace BankDomain := isCompact_iff_compactSpace.mp isClosed_closure.isCompact

theorem measurable_simple_halfChord : MeasurableSet {c : Curve | c.Simple ∧ halfChord c} := by
  have hstart : MeasurableSet {c : Curve | c.start = pt 0} := N4_3Start.measurableSet_start _
  have hfinish : MeasurableSet {c : Curve | c.finish = pole} := N1_1.measurable_run 1 (measurableSet_singleton _)
  have htrace : MeasurableSet {c : Curve | c.trace ⊆ closure half} :=
    (N17_2Chart.isClosed_traceIn (K := closure half) isClosed_closure).measurableSet
  exact N4_5I.measurableSet_simple.inter (hstart.inter (hfinish.inter htrace))

theorem measurable_sideThin (side : Side) : MeasurableSet {c : Curve | SideThin side c} := by
  have he : {c : Curve | SideThin side c} = ⋂ q : ℚ, {c : Curve | (q : ℝ) ∈ side.ray → realPt q ∉ c.trace} := by
    ext c; simp [SideThin]
  rw [he]
  apply MeasurableSet.iInter
  intro q
  by_cases h : (q : ℝ) ∈ side.ray
  · simpa [h,Set.disjoint_singleton_right] using
      (N4_1.measurableSet_disjoint_trace (C := {realPt q}) isCompact_singleton)
  · simp [h]

theorem measurable_tracePoint : MeasurableSet {z : Curve × Sph | z.2 ∈ z.1.trace} := by
  have h := closed_hits (f := fun z : RawCurve × Sph => z.1) (g := Prod.snd) (by fun_prop) (by fun_prop)
  have hm : Measurable (fun z : Curve × Sph => (z.1.rep,z.2)) :=
    (CurveRepMeasurable.measurable_rep.comp measurable_fst).prodMk measurable_snd
  convert hm h.measurableSet using 1
  ext z
  simp [N7_1C.trace_eq_range]

theorem measurable_precedes_points : MeasurableSet {z : Curve × Sph × Sph | z.1.precedes z.2.1 z.2.2} := by
  let A : Curve × Sph × Sph → Curve × Sph := fun z => (z.1,z.2.1)
  let B : Curve × Sph × Sph → Curve × Sph := fun z => (z.1,z.2.2)
  have hA : Measurable A := measurable_fst.prodMk measurable_snd.fst
  have hB : Measurable B := measurable_fst.prodMk measurable_snd.snd
  let F : Curve × Sph → ℝ := fun z => z.1.firstTime {z.2}
  have hF : Measurable F := N14_1.measurable_firstTime_point
  have hFA : Measurable (F ∘ A) := hF.comp hA
  have hFB : Measurable (F ∘ B) := hF.comp hB
  change MeasurableSet (A ⁻¹' {z : Curve × Sph | z.2 ∈ z.1.trace} ∩
    (B ⁻¹' {z : Curve × Sph | z.2 ∈ z.1.trace} ∩ {z | (F ∘ A) z ≤ (F ∘ B) z}))
  exact (hA measurable_tracePoint).inter ((hB measurable_tracePoint).inter (measurableSet_le hFA hFB))

def markSelected (side : Side) (c : Curve) (n : ℕ) : Prop := markValid c n ∧ markedSide n = side

theorem measurable_markSelected (side : Side) (n : ℕ) : MeasurableSet {c : Curve | markSelected side c n} :=
  (measurable_markValid n).inter (MeasurableSet.const _)

def markedBetween (n : ℕ) (z : Curve × Curve) : Curve :=
  z.2.between (markEnds n z.1).1 (markEnds n z.1).2

theorem measurable_markedBetween (n : ℕ) : Measurable (markedBetween n) := by
  let F : Curve × Sph × Sph → Curve := fun z => z.1.between z.2.1 z.2.2
  let M : Curve × Curve → Curve × Sph × Sph := fun z => (z.2,markEnds n z.1)
  have hF : Measurable F := N14_1.measurable_between_points
  have hM : Measurable M := measurable_snd.prodMk ((measurable_markEnds n).comp measurable_fst)
  change Measurable (F ∘ M)
  exact hF.comp hM

def markedTimes (n : ℕ) (z : Curve) : ℝ × ℝ :=
  (z.firstTime {(markEnds n z).1},z.firstTime {(markEnds n z).2})

theorem measurable_markedTimes (n : ℕ) : Measurable (markedTimes n) := by
  let R : Curve × Sph → ℝ := fun z => z.1.firstTime {z.2}
  let A : Curve → Curve × Sph := fun c => (c,(markEnds n c).1)
  let B : Curve → Curve × Sph := fun c => (c,(markEnds n c).2)
  have hR : Measurable R := N14_1.measurable_firstTime_point
  have hA : Measurable A := measurable_id.prodMk (measurable_markEnds n).fst
  have hB : Measurable B := measurable_id.prodMk (measurable_markEnds n).snd
  change Measurable (fun c => ((R ∘ A) c,(R ∘ B) c))
  exact (hR.comp hA).prodMk (hR.comp hB)

theorem markedTimes_spec {c : Curve} (hc : c.Simple ∧ halfChord c) {n : ℕ} (hn : markValid c n) :
    markedTimes n c = ((incident c (rationalMark n)).first,(incident c (rationalMark n)).last) := by
  let p := incident c (rationalMark n)
  have hp := (marked_incident_spec hc hn).1
  have hclock (t : ℝ) (ht : t ∈ unitInterval) : c.firstTime {c.run t} = t := by
    obtain ⟨hu,he⟩ := N17_2Step.firstTime_spec (N9_8.run_mem_trace c t)
    exact hc.1 hu ht he
  unfold markedTimes
  rw [markEnds_spec hc hn]
  change (c.firstTime {p.chart (pt 0)},c.firstTime {p.chart pole}) = (p.first,p.last)
  rw [hp.2.2.2.2.1.1.2.1,hp.2.2.2.2.1.1.2.2,hclock _ ⟨hp.1,hp.2.1.le.trans hp.2.2.1⟩,
    hclock _ ⟨hp.1.trans hp.2.1.le,hp.2.2.1⟩]

def markedFollows (n : ℕ) (z : Curve × Curve) : Prop :=
  z.2.precedes (markEnds n z.1).1 (markEnds n z.1).2 ∧
    (markedBetween n z).trace ⊆ range (markChart n z.1)

theorem measurable_markedFollows (n : ℕ) : MeasurableSet {z : Curve × Curve | markedFollows n z} := by
  have hA : MeasurableSet {z : Curve × Curve | z.2.precedes (markEnds n z.1).1 (markEnds n z.1).2} :=
    (measurable_snd.prodMk ((measurable_markEnds n).comp measurable_fst)) measurable_precedes_points
  have hB : MeasurableSet {z : Curve × Curve | (markedBetween n z).trace ⊆ range (markChart n z.1)} := by
    have he : {z : Curve × Curve | (markedBetween n z).trace ⊆ range (markChart n z.1)} =
        ⋂ r : ℚ, {z | (markedBetween n z).run r ∈ range (markChart n z.1)} := by
      ext z
      rw [mem_setOf_eq,N4_1.trace_eq_closure]
      constructor
      · intro h
        exact mem_iInter.2 fun r => h (subset_closure (mem_range_self r))
      · intro h
        exact closure_minimal (fun x hx => by obtain ⟨r,rfl⟩ := hx; exact mem_iInter.1 h r) (isCompact_range (markChart n z.1).continuous).isClosed
    rw [he]
    apply MeasurableSet.iInter
    intro r
    have h := closed_hits (f := fun z : BankMap × Sph => z.1) (g := Prod.snd) (by fun_prop) (by fun_prop)
    exact (((measurable_markChart n).comp measurable_fst).prodMk
      ((N1_1.measurable_run r).comp (measurable_markedBetween n))) h.measurableSet
  exact hA.inter hB

theorem markedFollows_spec {c y : Curve} (hc : c.Simple ∧ halfChord c) {n : ℕ} (hn : markValid c n) :
    markedFollows n (c,y) ↔ (incident c (rationalMark n)).follows y := by
  let p := incident c (rationalMark n)
  have hp := (marked_incident_spec hc hn).1
  have hchart := markChart_spec hc hn
  have hr : range (markChart n c) = closure (onSphere p.dom) := by
    rw [←N6_6Branch.closed_image hp]
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨z,z.2,(hchart z.2).symm.trans (fill_at _ z.2)⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨z,hz⟩,(fill_at _ hz).symm.trans (hchart hz)⟩
  unfold markedFollows markedBetween Pocket.follows
  rw [markEnds_spec hc hn,hr]

theorem marked_cover_equiv {c y : Curve} {side : Side} (hc : c.Simple ∧ halfChord c) :
    (⋃ n : ℕ, ⋃ (_ : markSelected side c n), (markedBetween n (c,y)).trace) =
      ⋃ p : Pocket, ⋃ (_ : p.ofChord c ∧ p.side = side), (y.between p.entry p.exit).trace := by
  ext z
  simp only [mem_iUnion,exists_prop]
  constructor
  · rintro ⟨n,hn,hz⟩
    refine ⟨_,⟨(marked_incident_spec hc hn.1).1,(marked_incident_side hc hn.1).trans hn.2⟩,?_⟩
    simpa [markedBetween,markEnds_spec hc hn.1] using hz
  · rintro ⟨p,⟨hp,hs⟩,hz⟩
    obtain ⟨n,hn,hdom⟩ := rational_incident_cover hc hp
    have hvalid : markValid c n := disjoint_left.1 hn.1.2.2.2.2.2.2.1 hn.2.1
    have hside := side_eq_of_pocket_region hn.1 hp (congrArg onSphere hdom)
    have ⟨hE,hL⟩ := same_ends hn.1 hp hc.1 (congrArg onSphere hdom)
    refine ⟨n,⟨hvalid,(marked_incident_side hc hvalid).symm.trans (hside.trans hs)⟩,?_⟩
    simpa [markedBetween,markEnds_spec hc hvalid,hE,hL] using hz

private theorem closure_markedTrace_range (side : Side) (z : Curve × Curve) :
    closure (⋃ n : ℕ, ⋃ (_ : markSelected side z.1 n), (markedBetween n z).trace) =
      closure (⋃ n : ℕ, ⋃ (_ : markSelected side z.1 n), range (fun q : ℚ => (markedBetween n z).run q)) := by
  apply Subset.antisymm
  · apply closure_minimal _ isClosed_closure
    rintro x hx
    obtain ⟨n,hn,hx'⟩ := mem_iUnion₂.1 hx
    rw [N4_1.trace_eq_closure] at hx'
    exact closure_mono (fun u hu => mem_iUnion₂.2 ⟨n,hn,hu⟩) hx'
  · apply closure_mono
    rintro x hx
    obtain ⟨n,hn,⟨r,rfl⟩⟩ := mem_iUnion₂.1 hx
    exact mem_iUnion₂.2 ⟨n,hn,N9_8.run_mem_trace _ _⟩

theorem measurable_markedCover (side : Side) :
    MeasurableSet {z : Curve × Curve | z.2.trace ⊆ closure (⋃ n : ℕ, ⋃ (_ : markSelected side z.1 n), (markedBetween n z).trace)} := by
  have he : {z : Curve × Curve | z.2.trace ⊆ closure (⋃ n : ℕ, ⋃ (_ : markSelected side z.1 n), (markedBetween n z).trace)} =
      ⋂ q : ℚ, ⋂ j : ℕ, ⋃ n : ℕ, ⋃ r : ℚ,
        {z | markSelected side z.1 n ∧ dist ((markedBetween n z).run r) (z.2.run q) < 1/((j : ℝ)+1)} := by
    ext z
    rw [mem_setOf_eq,closure_markedTrace_range,N4_1.trace_eq_closure]
    simp only [mem_iInter,mem_iUnion,mem_setOf_eq]
    constructor
    · intro h q j
      have hh := h (subset_closure (mem_range_self q))
      obtain ⟨w,hw,hw'⟩ := Metric.mem_closure_iff.1 hh _ (by positivity : 0 < 1/((j:ℝ)+1))
      obtain ⟨n,hn,⟨r,rfl⟩⟩ := mem_iUnion₂.1 hw
      exact ⟨n,r,hn,by simpa only [dist_comm] using hw'⟩
    · intro h
      apply closure_minimal _ isClosed_closure
      rintro _ ⟨q,rfl⟩
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨j,hj⟩ := exists_nat_one_div_lt hε
      obtain ⟨n,r,hn,hr⟩ := h q j
      exact ⟨_,mem_iUnion₂.2 ⟨n,hn,mem_range_self r⟩,by simpa only [dist_comm] using hr.trans hj⟩
  rw [he]
  refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun j => MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun r => ?_
  let D : Curve × Curve → Sph := (fun c : Curve => c.run r) ∘ markedBetween n
  let E : Curve × Curve → Sph := (fun c : Curve => c.run q) ∘ Prod.snd
  have hD : Measurable D := (N1_1.measurable_run r).comp (measurable_markedBetween n)
  have hE : Measurable E := (N1_1.measurable_run q).comp measurable_snd
  have hdist : Measurable (fun z => dist (D z) (E z)) := hD.dist hE
  change MeasurableSet ((Prod.fst ⁻¹' {c | markSelected side c n}) ∩ {z | dist (D z) (E z) < 1/((j:ℝ)+1)})
  exact (measurable_fst (measurable_markSelected side n)).inter (measurableSet_lt hdist measurable_const)

/-- On ordinary simple holder paths the exact pasted relation is Borel.
All pocket tests can be made at countably many genuine boundary marks. -/
theorem measurable_ordinary_pasted (side : Side) :
    MeasurableSet {z : Curve × Curve | (z.1.Simple ∧ halfChord z.1) ∧ SideThin side z.1 ∧ Pasted z.1 z.2 side} := by
  let A : Set (Curve × Curve) := {z | (z.1.Simple ∧ halfChord z.1) ∧ SideThin side z.1 ∧
    (z.2.Simple ∧ halfChord z.2) ∧
    (∀ n, markSelected side z.1 n → markedFollows n z) ∧
    (∀ n m, markSelected side z.1 n → markSelected side z.1 m →
      (markedTimes n z.1).2 ≤ (markedTimes m z.1).1 →
      z.2.precedes (markEnds n z.1).2 (markEnds m z.1).1) ∧
    z.2.trace ⊆ closure (⋃ n : ℕ, ⋃ (_ : markSelected side z.1 n), (markedBetween n z).trace)}
  have hA : MeasurableSet A := by
    unfold A
    simp only [setOf_and]
    refine (measurable_fst measurable_simple_halfChord).inter ((measurable_fst (measurable_sideThin side)).inter
      ((measurable_snd measurable_simple_halfChord).inter ((?_ : MeasurableSet _).inter ((?_ : MeasurableSet _).inter ?_))))
    · rw [setOf_forall]
      apply MeasurableSet.iInter
      intro n
      exact (measurable_fst (measurable_markSelected side n)).compl.union (measurable_markedFollows n)
        |>.congr (by ext z; simp [imp_iff_not_or])
    · rw [setOf_forall]
      apply MeasurableSet.iInter
      intro n
      rw [setOf_forall]
      apply MeasurableSet.iInter
      intro m
      have hP : MeasurableSet {z : Curve × Curve | z.2.precedes (markEnds n z.1).2 (markEnds m z.1).1} :=
        (measurable_snd.prodMk ((((measurable_markEnds n).comp measurable_fst).snd).prodMk
          ((measurable_markEnds m).comp measurable_fst).fst)) measurable_precedes_points
      have hT : MeasurableSet {z : Curve × Curve | (markedTimes n z.1).2 ≤ (markedTimes m z.1).1} := measurableSet_le ((measurable_markedTimes n).comp measurable_fst).snd ((measurable_markedTimes m).comp measurable_fst).fst
      exact ((measurable_fst (measurable_markSelected side n)).compl.union
        ((measurable_fst (measurable_markSelected side m)).compl.union (hT.compl.union hP))).congr
          (by ext z; simp [imp_iff_not_or])
    · exact measurable_markedCover side
  refine hA.congr ?_
  ext z
  constructor
  · rintro ⟨hc,hm,hy,hf,ho,hcov⟩
    have hf' (p : Pocket) (hp : p.ofChord z.1) (hs : p.side = side) : p.follows z.2 := by
      obtain ⟨n,hn,hdom⟩ := rational_incident_cover hc hp
      have hvalid : markValid z.1 n := disjoint_left.1 hn.1.2.2.2.2.2.2.1 hn.2.1
      have hside := side_eq_of_pocket_region hn.1 hp (congrArg onSphere hdom)
      obtain ⟨hE,hL⟩ := same_ends hn.1 hp hc.1 (congrArg onSphere hdom)
      have h := (markedFollows_spec hc hvalid).1 (hf n ⟨hvalid,(marked_incident_side hc hvalid).symm.trans (hside.trans hs)⟩)
      simpa [Pocket.follows,hE,hL,hdom] using h
    refine ⟨hc,hm,hy.2,hy.1,?_,hf',?_,?_⟩
    · intro x hx
      obtain ⟨t,ht,rfl⟩ := hx.1
      exact contact_mem_of_pocket_ends hc hm (fun p hp hs => ⟨(hf' p hp hs).1.1,(hf' p hp hs).1.2.1⟩)
        ⟨ht,subset_closure hx.2⟩
    · intro p q hp hs hq hqs hpq
      obtain ⟨n,hn,hdn⟩ := rational_incident_cover hc hp
      obtain ⟨m,hM,hdm⟩ := rational_incident_cover hc hq
      have hnv : markValid z.1 n := disjoint_left.1 hn.1.2.2.2.2.2.2.1 hn.2.1
      have hmv : markValid z.1 m := disjoint_left.1 hM.1.2.2.2.2.2.2.1 hM.2.1
      have hsN := (marked_incident_side hc hnv).symm.trans ((side_eq_of_pocket_region hn.1 hp (congrArg onSphere hdn)).trans hs)
      have hsM := (marked_incident_side hc hmv).symm.trans ((side_eq_of_pocket_region hM.1 hq (congrArg onSphere hdm)).trans hqs)
      obtain ⟨hfn,hln⟩ := times_of_dom hc hn.1 hp hdn
      obtain ⟨hfm,hlm⟩ := times_of_dom hc hM.1 hq hdm
      have hT : (markedTimes n z.1).2 ≤ (markedTimes m z.1).1 := by rw [markedTimes_spec hc hnv,markedTimes_spec hc hmv]; exact hln.trans_le (hpq.trans_eq hfm.symm)
      have hh := ho n m ⟨hnv,hsN⟩ ⟨hmv,hsM⟩ hT
      obtain ⟨he₀,he₁⟩ := same_ends hn.1 hp hc.1 (congrArg onSphere hdn)
      obtain ⟨he₀',he₁'⟩ := same_ends hM.1 hq hc.1 (congrArg onSphere hdm)
      simpa [markEnds_spec hc hnv,markEnds_spec hc hmv,he₁,he₀'] using hh
    · simpa [marked_cover_equiv hc] using hcov
  · rintro ⟨hc,hm,hy⟩
    refine ⟨hc,hm,⟨hy.2.1,hy.1⟩,?_,?_,?_⟩
    · intro n hn
      exact (markedFollows_spec hc hn.1).2 (hy.2.2.2.1 _ (marked_incident_spec hc hn.1).1 ((marked_incident_side hc hn.1).trans hn.2))
    · intro n m hn hm' ht
      rw [markedTimes_spec hc hn.1,markedTimes_spec hc hm'.1] at ht
      rw [markEnds_spec hc hn.1,markEnds_spec hc hm'.1]
      exact hy.2.2.2.2.1 _ _ (marked_incident_spec hc hn.1).1 ((marked_incident_side hc hn.1).trans hn.2)
        (marked_incident_spec hc hm'.1).1 ((marked_incident_side hc hm'.1).trans hm'.2) ht
    · simpa [marked_cover_equiv hc] using hy.2.2.2.2.2

end IGBlueprint.Lib.N5_3
