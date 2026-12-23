import IGBlueprint.Lib.N78_MomRst
import IGBlueprint.Lib.N78_MocMea
import IGBlueprint.Lib.N79_1PosOpnPts
import IGBlueprint.Lib.N79_1SubarcKit
import IGBlueprint.Lib.N79_1CrossSets

/-!
# Node 78.1, `InnerStep`: the event is null measurable

`null_times`: a property of all times of a random curve, with countably many pieces, is null measurable (the image of a Borel set). `meas_disc`: a disc ray is
a measurable function of the field. `onRay_iff`: the pieces can be taken between rational times.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mir

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N78_Moc
open IGBlueprint.Lib.N78_Mom (OkDisc OnRay)
open IGBlueprint.Lib.N79_1Pos (discRay)

attribute [-instance] curveTopology

/-- **A property of all times.** -/
theorem null_times {μ : Measure HField} [IsFiniteMeasure μ] {ι : Type} [Countable ι] {E : Set (HField × ℝ)} (hE : MeasurableSet E) {I : ι → Set ℝ}
    (hI : ∀ i, MeasurableSet (I i)) {R : ι → Set HField} (hR : ∀ i, NullMeasurableSet (R i) μ) :
    NullMeasurableSet {h | ∀ s ∈ Ioo (0:ℝ) 1, (h, s) ∈ E → ∃ i, s ∈ I i ∧ h ∈ R i} μ := by
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  choose R' h1 h2 h3 using fun i => (hR i).exists_measurable_superset_ae_eq
  set B : Set (HField × ℝ) := (E ∩ univ ×ˢ Ioo (0:ℝ) 1) \ ⋃ i, R' i ×ˢ I i with hB
  have hBm : MeasurableSet B := (hE.inter (MeasurableSet.univ.prod measurableSet_Ioo)).diff (MeasurableSet.iUnion fun i => (h2 i).prod (hI i))
  have hn : NullMeasurableSet (Prod.fst '' B) μ := by
    obtain ⟨t, hb, hp⟩ := StandardBorelSpace.polish (α := HField)
    let _ := t
    exact InteractingSLE.analyticSet_nullMeasurableSet (hBm.analyticSet_image measurable_fst) _
  refine hn.compl.congr ?_
  have h4 : ∀ᵐ h ∂μ, ∀ i, h ∈ R' i ↔ h ∈ R i := ae_all_iff.2 fun i => (h3 i).mem_iff
  filter_upwards [h4] with h a
  refine propext ⟨fun hh s hs he => ?_, fun hh => ?_⟩
  · by_contra hcon
    refine hh ⟨(h, s), ⟨⟨he, trivial, hs⟩, fun h5 => ?_⟩, rfl⟩
    obtain ⟨i, h6, h7⟩ := mem_iUnion.1 h5
    exact hcon ⟨i, h7, (a i).1 h6⟩
  · rintro ⟨⟨h', s⟩, ⟨⟨he, -, hs⟩, h5⟩, rfl⟩
    obtain ⟨i, h6, h7⟩ := hh s hs he
    exact h5 (mem_iUnion.2 ⟨i, (a i).2 h7, h6⟩)

/-- A disc ray is a measurable function of the field. -/
theorem meas_disc {q : ℝ} (hq : flowing q) {d : ℂ × ℂ × ℚ × ℚ × ℚ} (hd : OkDisc d) :
    Measurable fun h : HField => discRay q d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2 h := by
  obtain ⟨-, -, h1, h2, h3, h4⟩ := hd
  have hV : win (ball d.1 (d.2.2.2.1 : ℝ)) ≤ hWin := by
    change points _ ⊆ points _
    rw [N79_1.points_disc]; exact ((ball_subset_ball h3.le).trans ball_subset_closedBall).trans h4
  exact (N26_3Fin.measurable_mapCurve (N30_2Trace.continuous_translate _)).comp ((N79_1Pos.reads_epsilon hq h1 h2 h3).1.comp
    ((N28_2Fin.measurable_moveField fun _ hv => N25_1Fin.mem_around.1 hv).comp (N37_3.measurable_restrictField hV)))

/-- The countable set of the rational data. -/
abbrev Dat : Type := {d : ℂ × ℂ × ℚ × ℚ × ℚ // OkDisc d} × {t : ℚ × ℚ // (0:ℝ) ≤ t.1 ∧ (t.1 : ℝ) < t.2 ∧ (t.2 : ℝ) ≤ 1}

instance count_dat : Countable Dat := by
  have hc : {d : ℂ × ℂ × ℚ × ℚ × ℚ | OkDisc d}.Countable := by
    refine (countable_range fun q : ((ℚ × ℚ) × (ℚ × ℚ)) × ℚ × ℚ × ℚ =>
      (((q.1.1.1 : ℂ) + (q.1.1.2 : ℂ) * Complex.I, (q.1.2.1 : ℂ) + (q.1.2.2 : ℂ) * Complex.I, q.2) : ℂ × ℂ × ℚ × ℚ × ℚ)).mono ?_
    rintro ⟨a, z, d⟩ ⟨⟨u, v, h⟩, ⟨u', v', h'⟩, -⟩
    exact ⟨(((u, v), (u', v')), d), by rw [show a = _ from h, show z = _ from h']⟩
  have : Countable {d : ℂ × ℂ × ℚ × ℚ × ℚ // OkDisc d} := hc.to_subtype
  exact instCountableProd

/-- Rational times around a time. -/
theorem rat_times {a s b : ℝ} (ha : 0 ≤ a) (h1 : a < s) (h2 : s < b) (hb : b ≤ 1) :
    ∃ t : {t : ℚ × ℚ // (0:ℝ) ≤ t.1 ∧ (t.1 : ℝ) < t.2 ∧ (t.2 : ℝ) ≤ 1}, a ≤ t.1.1 ∧ (t.1.2 : ℝ) ≤ b ∧ s ∈ Ioo (t.1.1 : ℝ) t.1.2 := by
  obtain ⟨u, u1, u2⟩ := exists_rat_btwn h1
  obtain ⟨v, v1, v2⟩ := exists_rat_btwn h2
  exact ⟨⟨(u, v), ha.trans u1.le, u2.trans v1, v2.le.trans hb⟩, u1.le, v2.le, u2, v1⟩

theorem onRay_iff {q : ℝ} {h : HField} {C : Curve} {s : ℝ} : OnRay q h C s ↔ ∃ i : Dat, s ∈ Ioo (i.2.1.1 : ℝ) i.2.1.2 ∧
    (C.part i.2.1.1 i.2.1.2).subarc (discRay q i.1.1.1 i.1.1.2.1 i.1.1.2.2.1 i.1.1.2.2.2.1 i.1.1.2.2.2.2 h) := by
  constructor
  · rintro ⟨d, hd, a, b, h1, h2, h3, h4, h5⟩
    obtain ⟨t, t1, t2, t3⟩ := rat_times h1 h2 h3 h4
    exact ⟨(⟨d, hd⟩, t), t3, N63_1Fin.subarc_trans (N79_1Pos.part_subarc C t1 (t.2.2.1.le) t2 (h2.trans h3)) h5⟩
  · rintro ⟨⟨⟨d, hd⟩, t⟩, h1, h2⟩
    exact ⟨d, hd, t.1.1, t.1.2, t.2.1, h1.1, h1.2, t.2.2.2, h2⟩

/-- The piece with the data `i`. -/
def Pc (q : ℝ) (i : Dat) (h : HField) (c : Curve) : Prop :=
  (c.part i.2.1.1 i.2.1.2).subarc (discRay q i.1.1.1 i.1.1.2.1 i.1.1.2.2.1 i.1.1.2.2.2.1 i.1.1.2.2.2.2 h)

theorem meas_sub {A B : HField → Curve} (hA : Measurable A) (hB : Measurable B) : MeasurableSet {h | (A h).subarc (B h)} := by
  have h : MeasurableSet ((fun h => (A h, B h)) ⁻¹' {z : Curve × Curve | z.1.subarc z.2}) := (hA.prodMk hB) N79_1SubarcKit.measurableSet_subarc
  exact h

theorem meas_cut {C : HField → Curve} (hC : Measurable C) (a b : ℝ) : Measurable fun h => (C h).part a b := by
  have h : Measurable fun h => (C h, a, b) := hC.prodMk measurable_const
  exact CurveMeas.measurable_part.comp h

theorem meas_pc {q : ℝ} (hq : flowing q) {C : HField → Curve} (hC : Measurable C) (i : Dat) : MeasurableSet {h | Pc q i h (C h)} := by
  unfold Pc
  exact meas_sub (meas_cut hC _ _) (meas_disc hq i.1.2)

theorem meas_off {C L : HField → Curve} (hC : Measurable C) (hL : Measurable L) :
    MeasurableSet {p : HField × ℝ | (C p.1).run p.2 ∈ half ∧ (C p.1).run p.2 ∉ (L p.1).trace} := by
  have hr : Measurable fun p : HField × ℝ => (C p.1).run p.2 :=
    N79_1Cross.measurable_run.comp ((hC.comp measurable_fst).prodMk measurable_snd)
  have h1 : MeasurableSet {p : HField × ℝ | (C p.1).run p.2 ∈ half} := hr N1_2.isRegion_half.1.measurableSet
  have h2 : MeasurableSet {p : HField × ℝ | (C p.1).run p.2 ∈ (L p.1).trace} :=
    (hr.prodMk (hL.comp measurable_fst)) ExtWangWuLevel.measurableSet_mem_trace_pair
  exact h1.inter h2.compl

/-- The event for given curves. -/
def Inr (q : ℝ) (h : HField) (C L : Curve) : Prop := ∀ s ∈ Ioo (0:ℝ) 1, C.run s ∈ half → C.run s ∉ L.trace → OnRay q h C s

theorem null_inr {μ : Measure HField} [IsFiniteMeasure μ] {q : ℝ} (hq : flowing q) {C L : HField → Curve} (hC : Measurable C) (hL : Measurable L) :
    NullMeasurableSet {h | Inr q h (C h) (L h)} μ := by
  have h1 := null_times (μ := μ) (meas_off hC hL) (I := fun i : Dat => Ioo (i.2.1.1 : ℝ) i.2.1.2) (fun i => measurableSet_Ioo)
    (R := fun i => {h | Pc q i h (C h)}) fun i => (meas_pc hq hC i).nullMeasurableSet
  refine (congrArg (fun S => NullMeasurableSet S μ) (Set.ext fun h => ?_)).mp h1
  constructor
  · exact fun a s hs b c => onRay_iff.2 (a s hs ⟨b, c⟩)
  · exact fun a s hs b => onRay_iff.1 (a s hs b.1 b.2)

/-- **The event of `InnerStep` is null measurable.** -/
theorem null_inner {μ : Measure HField} [IsFiniteMeasure μ] {q : ℝ} (hq : flowing q) {C L : HField → Curve} (hC : AEMeasurable C μ) (hL : AEMeasurable L μ) :
    NullMeasurableSet {h | Inr q h (C h) (L h)} μ := by
  refine (null_inr (μ := μ) hq hC.measurable_mk hL.measurable_mk).congr ?_
  filter_upwards [hC.ae_eq_mk, hL.ae_eq_mk] with h a b
  exact congrArg₂ (Inr q h) a.symm b.symm

end IGBlueprint.Lib.N78_Mir
