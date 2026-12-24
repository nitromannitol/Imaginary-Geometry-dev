import IGBlueprint.Lib.N11_4CardMVisit
import IGBlueprint.Lib.N10_9MsFin
import IGBlueprint.StripFactor

/-! # Node 11.4: the relation `matchEnds` is analytic

`Ana S`: the set `S` is the projection of a Borel set along a standard Borel space. This needs no topology on the space of `S`;
`Ana.analyticSet` gives Mathlib's `AnalyticSet` in every Polish topology of the space. Proved: `Ana` is closed under preimages, products of
conditions (countable), projections; `ana_orderedMatch`, `ana_sameEndVisits`, `ana_uninterrupted`, and
`ana_matchEnds`: the pairs of outputs which match at the ends to the depth `R` are an analytic set. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped unitInterval

noncomputable section

namespace IGBlueprint.Lib.N11_4Rdd2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4

attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-! ### Projections of Borel sets -/

/-- `S` is the projection of a Borel set along a standard Borel space. -/
def Ana {X : Type} [MeasurableSpace X] (S : Set X) : Prop :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (M : Set (X × Y)), MeasurableSet M ∧ S = {x | ∃ y, (x, y) ∈ M}

section
variable {X X' : Type} [MeasurableSpace X] [MeasurableSpace X']

theorem _root_.MeasurableSet.ana {S : Set X} (h : MeasurableSet S) : Ana S :=
  ⟨Unit, inferInstance, inferInstance, Prod.fst ⁻¹' S, measurable_fst h, by ext x; simp⟩

theorem Ana.preimage {S : Set X} (h : Ana S) {f : X' → X} (hf : Measurable f) : Ana (f ⁻¹' S) := by
  obtain ⟨Y, i, j, M, hM, rfl⟩ := h
  exact ⟨Y, i, j, (fun z : X' × Y => (f z.1, z.2)) ⁻¹' M, ((hf.comp measurable_fst).prodMk measurable_snd) hM, rfl⟩

theorem Ana.iInter {ι : Type} [Countable ι] {S : ι → Set X} (h : ∀ i, Ana (S i)) : Ana (⋂ i, S i) := by
  choose Y i j M hM hS using h
  refine ⟨∀ n, Y n, inferInstance, inferInstance, ⋂ n, (fun z : X × (∀ n, Y n) => (z.1, z.2 n)) ⁻¹' M n,
    MeasurableSet.iInter fun n => (measurable_fst.prodMk ((measurable_pi_apply n).comp measurable_snd)) (hM n), ?_⟩
  ext x
  simp only [mem_iInter, hS, mem_ofPred_eq, mem_preimage]
  exact ⟨fun h => ⟨fun n => (h n).choose, fun n => (h n).choose_spec⟩, fun ⟨y, hy⟩ n => ⟨y n, hy n⟩⟩

theorem Ana.inter {S T : Set X} (h : Ana S) (h' : Ana T) : Ana (S ∩ T) := by
  rw [inter_eq_iInter]
  exact Ana.iInter fun b => by cases b; exacts [h', h]

/-- Projections of analytic sets along standard Borel spaces. -/
theorem Ana.proj {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] {S : Set (X × Y)} (h : Ana S) :
    Ana {x | ∃ y, (x, y) ∈ S} := by
  obtain ⟨W, i, j, M, hM, rfl⟩ := h
  refine ⟨Y × W, inferInstance, inferInstance, (fun z : X × Y × W => ((z.1, z.2.1), z.2.2)) ⁻¹' M,
    ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)) hM, ?_⟩
  ext x
  exact ⟨fun ⟨y, w, h⟩ => ⟨(y, w), h⟩, fun ⟨⟨y, w⟩, h⟩ => ⟨y, w, h⟩⟩

/-- Conditions with a fixed premise. -/
theorem Ana.imp (P : Prop) {S : X → Prop} (h : Ana {x | S x}) : Ana {x | P → S x} := by
  by_cases hP : P
  · simpa [hP] using h
  · simpa [hP] using (MeasurableSet.univ (α := X)).ana

/-- **Analytic in every Polish topology of the space.** -/
theorem Ana.analyticSet [TopologicalSpace X] [PolishSpace X] [BorelSpace X] {S : Set X} (h : Ana S) : AnalyticSet S := by
  obtain ⟨Y, i, j, M, hM, rfl⟩ := h
  have e : {x | ∃ y, (x, y) ∈ M} = Prod.fst '' M := by
    ext x; exact ⟨fun ⟨y, h⟩ => ⟨(x, y), h, rfl⟩, fun ⟨⟨x', y⟩, h, e⟩ => ⟨y, by rw [← e]; exact h⟩⟩
  rw [e]
  exact hM.analyticSet_image measurable_fst

end

/-! ### `OrderedMatch` -/

local instance : MeasurableSpace C(I, I) := borel _
local instance : BorelSpace C(I, I) := ⟨rfl⟩

/-- The pairs of maps which are inverse to each other and increasing. -/
def isos : Set (C(I, I) × C(I, I)) :=
  {q | (∀ t, q.1 (q.2 t) = t) ∧ (∀ t, q.2 (q.1 t) = t) ∧ (∀ s t, s ≤ t → q.1 s ≤ q.1 t) ∧ ∀ s t, s ≤ t → q.2 s ≤ q.2 t}

private theorem isClosed_setOf_forall {ι : Sort*} {X : Type} [TopologicalSpace X] {S : ι → X → Prop} (h : ∀ i, IsClosed {x | S i x}) :
    IsClosed {x | ∀ i, S i x} := by
  rw [show {x | ∀ i, S i x} = ⋂ i, {x | S i x} by ext x; simp]
  exact isClosed_iInter h

theorem isClosed_isos : IsClosed isos := by
  have e1 : ∀ t : I, Continuous fun q : C(I, I) × C(I, I) => q.1 t := fun t => (continuous_eval_const t).comp continuous_fst
  have e2 : ∀ t : I, Continuous fun q : C(I, I) × C(I, I) => q.2 t := fun t => (continuous_eval_const t).comp continuous_snd
  have c1 : ∀ t : I, Continuous fun q : C(I, I) × C(I, I) => q.1 (q.2 t) := fun t =>
    continuous_eval.comp (continuous_fst.prodMk (e2 t))
  have c2 : ∀ t : I, Continuous fun q : C(I, I) × C(I, I) => q.2 (q.1 t) := fun t =>
    continuous_eval.comp (continuous_snd.prodMk (e1 t))
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · exact isClosed_setOf_forall fun t => isClosed_eq (c1 t) continuous_const
  · exact isClosed_setOf_forall fun t => isClosed_eq (c2 t) continuous_const
  · exact isClosed_setOf_forall fun s => isClosed_setOf_forall fun t => isClosed_setOf_forall fun _ => isClosed_le (e1 s) (e1 t)
  · exact isClosed_setOf_forall fun s => isClosed_setOf_forall fun t => isClosed_setOf_forall fun _ => isClosed_le (e2 s) (e2 t)

/-- `OrderedMatch` over an open region, with the change of the parameter as a pair of maps. The condition is asked at a dense sequence only. -/
theorem orderedMatch_iff {Z : Region} (hZ : IsOpen Z) (c d : Curve) : OrderedMatch Z c d ↔ ∃ q ∈ isos, ∀ n : ℕ,
    c.rep (denseSeq I n) ∈ Z ∨ d.rep (q.1 (denseSeq I n)) ∈ Z → c.rep (denseSeq I n) = d.rep (q.1 (denseSeq I n)) := by
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨(⟨u, u.continuous⟩, ⟨u.symm, u.symm.continuous⟩), ⟨u.apply_symm_apply, u.symm_apply_apply, fun _ _ h => u.monotone h,
      fun _ _ h => u.symm.monotone h⟩, fun n => hu _⟩
  · rintro ⟨q, ⟨h1, h2, h3, h4⟩, hq⟩
    refine ⟨⟨⟨q.1, q.2, h2, h1⟩, @fun s t => ⟨fun h => ?_, fun h => h3 _ _ h⟩⟩, fun t => ?_⟩
    · have := h4 _ _ h
      exact (h2 s).symm.le.trans (this.trans (h2 t).le)
    · show c.rep t ∈ Z ∨ d.rep (q.1 t) ∈ Z → c.rep t = d.rep (q.1 t)
      intro ht
      by_contra hne
      have k1 : Continuous fun t => c.rep t := c.rep.continuous
      have k2 : Continuous fun t => d.rep (q.1 t) := d.rep.continuous.comp q.1.continuous
      have ho : IsOpen {t | (c.rep t ∈ Z ∨ d.rep (q.1 t) ∈ Z) ∧ c.rep t ≠ d.rep (q.1 t)} :=
        ((hZ.preimage k1).union (hZ.preimage k2)).inter (isOpen_ne_fun k1 k2)
      obtain ⟨_, ⟨a, b⟩, n, rfl⟩ := (denseRange_denseSeq I).inter_open_nonempty _ ho ⟨t, ht, hne⟩
      exact b (hq n a)

theorem ana_orderedMatch {Z : Region} (hZ : IsOpen Z) : Ana {z : Curve × Curve | OrderedMatch Z z.1 z.2} := by
  have : PolishSpace RawCurve := inferInstance
  have : PolishSpace C(I, I) := inferInstance
  have hr : Measurable Curve.rep := CurveRepMeasurable.measurable_rep
  have r1 : ∀ n, Measurable fun z : (Curve × Curve) × (C(I, I) × C(I, I)) => z.1.1.rep (denseSeq I n) := fun n =>
    (continuous_eval_const (F := RawCurve) (denseSeq I n)).measurable.comp (hr.comp (measurable_fst.comp measurable_fst))
  have ev : Measurable fun y : RawCurve × I => y.1 y.2 := (continuous_eval (F := RawCurve)).measurable
  have r2 : ∀ n, Measurable fun z : (Curve × Curve) × (C(I, I) × C(I, I)) => z.1.2.rep (z.2.1 (denseSeq I n)) := fun n =>
    ev.comp ((hr.comp (measurable_snd.comp measurable_fst)).prodMk
      ((continuous_eval_const (F := C(I, I)) (denseSeq I n)).measurable.comp (measurable_fst.comp measurable_snd)))
  refine ⟨C(I, I) × C(I, I), inferInstance, inferInstance, (Prod.snd ⁻¹' isos) ∩ ⋂ n, {z | z.1.1.rep (denseSeq I n) ∈ Z ∨
    z.1.2.rep (z.2.1 (denseSeq I n)) ∈ Z → z.1.1.rep (denseSeq I n) = z.1.2.rep (z.2.1 (denseSeq I n))}, ?_, ?_⟩
  · refine (measurable_snd isClosed_isos.measurableSet).inter (MeasurableSet.iInter fun n => ?_)
    exact ((r1 n hZ.measurableSet).union (r2 n hZ.measurableSet)).himp (measurableSet_eq_fun (r1 n) (r2 n))
  · ext ⟨c, d⟩
    simp only [mem_ofPred_eq, orderedMatch_iff hZ, mem_inter_iff, mem_preimage, mem_iInter]

/-! ### `SameEndVisits` and `uninterrupted` -/

/-- The curves and times after which the curve avoids `Z`. -/
def Off (Z : Region) : Set (Curve × ℝ) :=
  {z | z.2 ∈ unitInterval ∧ N10_9Fin.aft (z.1, z.1.part 0 z.2) ∈ {c : Curve | c.trace ⊆ Zᶜ}}

theorem meas_cutAt : Measurable fun z : Curve × ℝ => z.1.part 0 z.2 :=
  CurveMeas.measurable_part.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))

theorem meas_off {Z : Region} (hZ : IsOpen Z) : MeasurableSet (Off Z) :=
  (measurable_snd measurableSet_Icc).inter
    ((N10_9Fin.measurable_aft.comp (measurable_fst.prodMk meas_cutAt)) (measurableSet_trace_sub hZ.isClosed_compl))

theorem mem_off {Z : Region} {a : Curve} {t : ℝ} :
    (a, t) ∈ Off Z ↔ t ∈ unitInterval ∧ Disjoint (a.after (a.part 0 t)).trace Z := by
  unfold Off
  rw [mem_ofPred_eq]
  refine and_congr_right fun ht => ?_
  rw [N10_9Fin.after_eq ⟨t, ht, rfl⟩, mem_ofPred_eq, subset_compl_iff_disjoint_right]

/-- A prefix with a Borel property after which the curve avoids an open set. -/
theorem ana_cut {Z : Region} (hZ : IsOpen Z) {P : Set Curve} (hP : MeasurableSet P) :
    Ana {a : Curve | ∃ d, d.Prefix a ∧ d ∈ P ∧ Disjoint (a.after d).trace Z} := by
  refine ⟨ℝ, inferInstance, inferInstance, Off Z ∩ (fun z : Curve × ℝ => z.1.part 0 z.2) ⁻¹' P, (meas_off hZ).inter (meas_cutAt hP), ?_⟩
  ext a
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, h1, h2⟩
    exact ⟨t, mem_off.2 ⟨ht, h2⟩, h1⟩
  · rintro ⟨t, h1, h2⟩
    exact ⟨_, ⟨t, (mem_off.1 h1).1, rfl⟩, h2, (mem_off.1 h1).2⟩

theorem ana_sameEndVisits {Z : Region} (hZ : IsOpen Z) : Ana {z : Curve × Curve | SameEndVisits Z z.1 z.2} := by
  have f1 : Measurable fun z : (Curve × Curve) × (ℝ × ℝ) => (z.1.1, z.2.1) :=
    (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
  have f2 : Measurable fun z : (Curve × Curve) × (ℝ × ℝ) => (z.1.2, z.2.2) :=
    (measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)
  refine ⟨ℝ × ℝ, inferInstance, inferInstance, _, ((f1 (meas_off hZ)).inter (f2 (meas_off hZ))).inter
    (measurableSet_curve_eq (meas_cutAt.comp f1) (meas_cutAt.comp f2)), ?_⟩
  ext ⟨a, b⟩
  constructor
  · rintro ⟨c, ⟨s, hs, rfl⟩, ⟨t, ht, e⟩, h1, h2⟩
    refine ⟨(s, t), ⟨mem_off.2 ⟨hs, h1⟩, mem_off.2 ⟨ht, ?_⟩⟩, e.symm⟩
    exact e.symm ▸ h2
  · rintro ⟨⟨s, t⟩, ⟨h1, h2⟩, e⟩
    have h1 := mem_off.1 h1
    have h2 := mem_off.1 h2
    have e : a.part 0 s = b.part 0 t := e
    exact ⟨a.part 0 s, ⟨s, h1.1, rfl⟩, ⟨t, h2.1, e.symm⟩, h1.2, e.symm ▸ h2.2⟩

theorem ana_uninterrupted (p : Profile) (e : End) (R : ℝ) : Ana {w : Walks | w.uninterrupted p e R} := by
  have hZ := near_open e R
  have ma : ∀ s b, Measurable fun w : Walks => e.outward (walkArc w s b) := fun s b =>
    (measurable_outward e).comp (measurable_walkArc s b)
  have key : ∀ s : Side, Ana {w : Walks |
      let a := e.outward (walkArc w s true)
      let b := e.outward (walkArc w s false)
      let u := e.wallValue (p.wall s)
      let Z := e.near R
      ((0 < u → SameEndVisits Z a b) ∧
        (u ≤ 0 → a.trace ∩ Z ⊆ closure s.physicalRay ∧
          ∃ d, d.Prefix a ∧ d.trace ⊆ closure s.physicalRay ∧ Disjoint (a.after d).trace Z) ∧
        (u = 0 → SameEndVisits Z a b) ∧
        (u ≠ 0 → ∃ d, d.Prefix b ∧ noRealInterval d s ∧ Disjoint (b.after d).trace Z))} := by
    intro s
    have h1 : Ana {w : Walks | SameEndVisits (e.near R) (e.outward (walkArc w s true)) (e.outward (walkArc w s false))} :=
      (ana_sameEndVisits hZ).preimage ((ma s true).prodMk (ma s false))
    have h2 : Ana {w : Walks | (e.outward (walkArc w s true)).trace ∩ e.near R ⊆ closure s.physicalRay} := by
      have := ((ma s true) (measurableSet_trace_sub (hZ.isClosed_compl.union (isClosed_closure (s := s.physicalRay))))).ana
      refine cast (congrArg Ana ?_) this
      ext w
      constructor
      · rintro h x ⟨hx, hxZ⟩
        exact (h hx).resolve_left fun h' => h' hxZ
      · intro h x hx
        by_cases hxZ : x ∈ e.near R
        · exact Or.inr (h ⟨hx, hxZ⟩)
        · exact Or.inl hxZ
    have h3 := (ana_cut hZ (measurableSet_trace_sub (isClosed_closure (s := s.physicalRay)))).preimage (ma s true)
    have h4 := (ana_cut hZ (measurableSet_noRealInterval s)).preimage (ma s false)
    exact (h1.imp _).inter (((h2.inter h3).imp _).inter ((h1.imp _).inter (h4.imp _)))
  have := Ana.iInter fun b : Bool => key (cond b .left .right)
  refine cast (congrArg Ana ?_) this
  ext w
  rw [mem_iInter]
  constructor
  · intro h s
    cases s
    exacts [h true, h false]
  · exact fun h b => h _

/-- **The outputs which match at the ends to the depth `R` are an analytic set of pairs.** -/
theorem ana_matchEnds {A : Scheme} (C : Copy A) (p : Profile) (L D R : ℝ) :
    Ana {x : Output × Output | C.matchEnds p L D R x.1 x.2} := by
  have key : ∀ e : End, Ana {x : Output × Output | let u := C.shieldHeight L D e - R
       let Z := e.near u
       x.1.1.agree Z x.2.1 ∧ x.1.1.uninterrupted p e u ∧ x.2.1.uninterrupted p e u ∧
       OrderedMatch (e.near (C.height L D true e - R)) x.1.2 x.2.2} := by
    intro e
    have h0 : Ana {x : Output × Output | x.1.1.agree (e.near (C.shieldHeight L D e - R)) x.2.1} := by
      have := Ana.iInter fun b : Bool × Bool => (ana_orderedMatch (near_open e (C.shieldHeight L D e - R))).preimage
        (((measurable_walkArc (cond b.1 .left .right) b.2).comp (measurable_fst.comp measurable_fst)).prodMk
          ((measurable_walkArc (cond b.1 .left .right) b.2).comp (measurable_fst.comp (measurable_snd (α := Output) (β := Output)))))
      refine cast (congrArg Ana ?_) this
      ext x
      rw [mem_iInter]
      constructor
      · intro h s i
        cases s
        exacts [h (true, i), h (false, i)]
      · exact fun h b => h _ _
    exact h0.inter (((ana_uninterrupted p e _).preimage (measurable_fst.comp measurable_fst)).inter
      (((ana_uninterrupted p e _).preimage (measurable_fst.comp measurable_snd)).inter
        ((ana_orderedMatch (near_open e _)).preimage ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))))
  have := Ana.iInter fun b : Bool => key (cond b .bottom .top)
  refine cast (congrArg Ana ?_) this
  ext x
  rw [mem_iInter]
  constructor
  · intro h e
    cases e
    exacts [h true, h false]
  · exact fun h b => h _

end IGBlueprint.Lib.N11_4Rdd2
