import MoT.S13C2A
import MoT.S05M2

/-!
# 13.C2: `IsCode` is a Borel relation between the walls and the code
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory IGBlueprint IGBlueprint.Lib.CurveBorel
open MoT.S05M2 (cpt Disky rmap rpt)
open scoped ComplexConjugate

namespace MoT.S13C2

attribute [local instance] sphMetric sph_secondCountable

local instance : BorelSpace Sph := ⟨rfl⟩

variable {Ω : Type*} [MeasurableSpace Ω] {V : Window} {A : Ω → Side → Curve}

theorem countable_side : Countable Side :=
  ⟨⟨fun s => if s = .left then 0 else 1, fun a b h => by cases a <;> cases b <;> simp_all⟩⟩

theorem trace_range (c : Curve) : c.trace = range c.rep := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, (Lib.N17_2Chart.run_coe c ⟨t, ht⟩).symm⟩
  · rintro ⟨t, rfl⟩; exact ⟨t, t.2, Lib.N17_2Chart.run_coe c t⟩

/-- **The complement of the walls is a Borel function of the walls.** -/
theorem meas_gap (hA : ∀ s, Measurable fun ω => A ω s) : Measurable fun ω => gap V (A ω) := by
  refine S05M2.measurable_window_iff.2 fun q r _ => ?_
  set B := closedBall (rpt q) (r : ℝ)
  have hO : IsOpen (pt '' B)ᶜ := ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed.isOpen_compl
  have hs : ∀ s, MeasurableSet {ω | MapsTo (A ω s).rep univ (pt '' B)ᶜ} := fun s =>
    (Lib.CurveRepMeasurable.measurable_rep.comp (hA s))
      (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ hO).measurableSet
  by_cases hB : B ⊆ points V
  · have e : {ω | B ⊆ points (gap V (A ω))} =
        {ω | MapsTo (A ω .left).rep univ (pt '' B)ᶜ} ∩ {ω | MapsTo (A ω .right).rep univ (pt '' B)ᶜ} := by
      ext ω
      show B ⊆ points V ∩ pt ⁻¹' _ ↔ _
      rw [subset_inter_iff, and_iff_right hB, trace_range, trace_range]
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · rintro t - ⟨x, hx, e⟩; exact h hx (Or.inl ⟨t, e.symm⟩)
        · rintro t - ⟨x, hx, e⟩; exact h hx (Or.inr ⟨t, e.symm⟩)
      · rintro ⟨h1, h2⟩ x hx (⟨t, e⟩ | ⟨t, e⟩)
        · exact h1 (mem_univ t) ⟨x, hx, e.symm⟩
        · exact h2 (mem_univ t) ⟨x, hx, e.symm⟩
    rw [e]; exact (hs _).inter (hs _)
  · have e : {ω | B ⊆ points (gap V (A ω))} = ∅ :=
      eq_empty_of_forall_notMem fun ω h => hB fun x hx => (h hx).1
    rw [e]; exact MeasurableSet.empty

/-- Strict monotonicity of a continuous function is seen on a dense sequence. -/
theorem strictMono_iff (u : C(unitInterval, ℝ)) : StrictMono u ↔ Monotone u ∧ ∀ i j : ℕ,
    TopologicalSpace.denseSeq unitInterval i < TopologicalSpace.denseSeq unitInterval j →
      u (TopologicalSpace.denseSeq unitInterval i) < u (TopologicalSpace.denseSeq unitInterval j) := by
  refine ⟨fun h => ⟨h.monotone, fun i j hij => h hij⟩, fun ⟨h, h'⟩ x y hxy => ?_⟩
  have hd := TopologicalSpace.denseRange_denseSeq unitInterval
  obtain ⟨m, hm⟩ := exists_between hxy
  obtain ⟨_, ⟨h1, h2⟩, ⟨i, rfl⟩⟩ := hd.exists_mem_open isOpen_Ioo ⟨_, (exists_between hm.1).choose_spec⟩ |>.elim
    fun i hi => (⟨_, hi, ⟨i, rfl⟩⟩ : ∃ a, a ∈ Ioo x m ∧ a ∈ range (TopologicalSpace.denseSeq unitInterval))
  obtain ⟨_, ⟨h3, h4⟩, ⟨j, rfl⟩⟩ := hd.exists_mem_open isOpen_Ioo ⟨_, (exists_between hm.2).choose_spec⟩ |>.elim
    fun i hi => (⟨_, hi, ⟨i, rfl⟩⟩ : ∃ a, a ∈ Ioo m y ∧ a ∈ range (TopologicalSpace.denseSeq unitInterval))
  exact (h h1.le).trans_lt ((h' i j (h2.trans h3)).trans_le (h h4.le))

theorem meas_strictMono : MeasurableSet {u : C(unitInterval, ℝ) | StrictMono u} := by
  have h1 : MeasurableSet (⋂ (x : unitInterval) (y : unitInterval) (_ : x ≤ y), {u : C(unitInterval, ℝ) | u x ≤ u y}) :=
    (isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_le (continuous_eval_const x) (continuous_eval_const y)).measurableSet
  have h2 : MeasurableSet (⋂ (i : ℕ) (j : ℕ) (_ : TopologicalSpace.denseSeq unitInterval i < TopologicalSpace.denseSeq unitInterval j),
      {u : C(unitInterval, ℝ) | u (TopologicalSpace.denseSeq unitInterval i) < u (TopologicalSpace.denseSeq unitInterval j)}) :=
    MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_lt (continuous_eval_const _).measurable (continuous_eval_const _).measurable
  refine (h1.inter h2).congr (Set.ext fun u => ?_)
  simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq, strictMono_iff]
  exact Iff.rfl

theorem cont_wall (t : unitInterval) : Continuous fun x : RawCurve × C(closure half, Sph) × C(unitInterval, ℝ) =>
    x.1 (projIcc 0 1 zero_le_one (x.2.2 t)) :=
  continuous_fst.eval (continuous_projIcc.comp ((continuous_eval_const t).comp (continuous_snd.comp continuous_snd)))

/-- The walls run along the chart: a closed condition. -/
theorem closed_wall (s : Side) : IsClosed {x : RawCurve × C(closure half, Sph) × C(unitInterval, ℝ) |
    ∀ t, x.2.1 ⟨rayPt s t, rayPt_mem s t⟩ = x.1 (projIcc 0 1 zero_le_one (x.2.2 t))} := by
  have e : ∀ t, IsClosed {x : RawCurve × C(closure half, Sph) × C(unitInterval, ℝ) |
      x.2.1 ⟨rayPt s t, rayPt_mem s t⟩ = x.1 (projIcc 0 1 zero_le_one (x.2.2 t))} := fun t => isClosed_eq
    ((continuous_eval_const _).comp (continuous_fst.comp continuous_snd)) (cont_wall t)
  convert isClosed_iInter e using 1
  ext x
  simp only [mem_iInter, mem_ofPred_eq]

instance : Nonempty H := ⟨⟨Complex.I, by show 0 < Complex.I.im; simp⟩⟩

/-- The points at which the chart is compared. -/
def dn (n : ℕ) : H := TopologicalSpace.denseSeq H n

theorem isCode_iff {B : Side → Curve} {z : ℂ} {q : Code} : IsCode V B z q ↔
    (Disky (gap V B) z ∧ q.1 ∈ H ∧ ‖q.1‖ = 1 ∧ ‖q.2.1‖ = 1) ∧
    (∀ n, q.2.2.1 ⟨pt (dn n), pt_mem_cl (dn n).2⟩ = pt (rmap (gap V B) z (q.2.1 * mob q.1 (dn n)))) ∧
    ∀ s, (∀ t, q.2.2.1 ⟨rayPt s t, rayPt_mem s t⟩ = (B s).rep (projIcc 0 1 zero_le_one (q.2.2.2 s t))) ∧
      StrictMono (q.2.2.2 s) ∧ 0 ≤ q.2.2.2 s 0 ∧ q.2.2.2 s 1 ≤ 1 := by
  constructor
  · intro h
    exact ⟨⟨h.disky, h.base, h.unit, h.rot⟩, fun n => h.chart _ (dn n).2, fun s => ⟨h.wall s, h.mono s, h.low s, h.high s⟩⟩
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩
    refine ⟨h1, h2, h3, h4, fun v hv => ?_, fun s => (h6 s).1, fun s => (h6 s).2.1, fun s => (h6 s).2.2.1,
      fun s => (h6 s).2.2.2⟩
    have c1 : Continuous fun v : H => q.2.2.1 ⟨pt v, pt_mem_cl v.2⟩ :=
      q.2.2.1.continuous.comp ((OnePoint.continuous_coe.comp continuous_subtype_val).subtype_mk _)
    have c2 : Continuous fun v : H => pt (rmap (gap V B) z (q.2.1 * mob q.1 v)) :=
      OnePoint.continuous_coe.comp (continuousOn_iff_continuous_domRestrict.1 (chart_conf h1 h2 h4).1.continuousOn)
    exact congrFun (Continuous.ext_on (TopologicalSpace.denseRange_denseSeq H) c1 c2
      (by rintro _ ⟨n, rfl⟩; exact h5 n)) ⟨v, hv⟩

/-- **`IsCode` is Borel.** -/
theorem meas_isCode (hA : ∀ s, Measurable fun ω => A ω s) (z : ℂ) :
    MeasurableSet {p : Ω × Code | IsCode V (A p.1) z p.2} := by
  have hg : Measurable fun p : Ω × Code => gap V (A p.1) := (meas_gap hA).comp measurable_fst
  have m1 : Measurable fun p : Ω × Code => p.2.1 := measurable_fst.comp measurable_snd
  have m2 : Measurable fun p : Ω × Code => p.2.2.1 := measurable_fst.comp (measurable_snd.comp measurable_snd)
  have m3 : Measurable fun p : Ω × Code => p.2.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have m4 : ∀ s, Measurable fun p : Ω × Code => p.2.2.2.2 s := fun s =>
    (measurable_pi_apply s).comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have me : ∀ x : closure half, Measurable fun f : C(closure half, Sph) => f x := fun x =>
    (continuous_eval_const x).measurable
  have mu : ∀ x : unitInterval, Measurable fun f : C(unitInterval, ℝ) => f x := fun x =>
    (continuous_eval_const x).measurable
  have h1 : MeasurableSet ({p : Ω × Code | Disky (gap V (A p.1)) z} ∩ ({p | p.2.1 ∈ H} ∩ ({p | ‖p.2.1‖ = 1} ∩ {p | ‖p.2.2.1‖ = 1}))) :=
    ((hg.prodMk measurable_const) S05M2.measurableSet_disky).inter ((m1 QuantumZipper.isOpen_H.measurableSet).inter
      ((measurableSet_eq_fun m1.norm measurable_const).inter (measurableSet_eq_fun m2.norm measurable_const)))
  have h2 : MeasurableSet (⋂ n, {p : Ω × Code | p.2.2.2.1 ⟨pt (dn n), pt_mem_cl (dn n).2⟩ =
      pt (rmap (gap V (A p.1)) z (p.2.2.1 * mob p.2.1 (dn n)))}) := by
    refine MeasurableSet.iInter fun n => measurableSet_eq_fun ((me _).comp m3)
      (OnePoint.continuous_coe.measurable.comp (S05M2.measurable_rmap.comp (hg.prodMk (measurable_const.prodMk ?_))))
    exact m2.mul ((measurable_const.sub m1).div (measurable_const.sub (Complex.continuous_conj.measurable.comp m1)))
  have : Countable Side := countable_side
  have h3 : MeasurableSet (⋂ s, ({p : Ω × Code | ∀ t, p.2.2.2.1 ⟨rayPt s t, rayPt_mem s t⟩ =
      (A p.1 s).rep (projIcc 0 1 zero_le_one (p.2.2.2.2 s t))} ∩ ({p | StrictMono (p.2.2.2.2 s)} ∩
        ({p | 0 ≤ p.2.2.2.2 s 0} ∩ {p | p.2.2.2.2 s 1 ≤ 1})))) :=
    MeasurableSet.iInter fun s => MeasurableSet.inter
      (((Lib.CurveRepMeasurable.measurable_rep.comp ((hA s).comp measurable_fst)).prodMk (m3.prodMk (m4 s)))
        (closed_wall s).measurableSet)
      (((m4 s) meas_strictMono).inter ((measurableSet_le measurable_const ((mu 0).comp (m4 s))).inter
        (measurableSet_le ((mu 1).comp (m4 s)) measurable_const)))
  refine (h1.inter (h2.inter h3)).congr (Set.ext fun p => ?_)
  simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq, isCode_iff]

end MoT.S13C2
