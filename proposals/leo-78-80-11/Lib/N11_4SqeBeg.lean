import IGBlueprint.Lib.N11_4SgsSee
import IGBlueprint.Lib.N11_4ShwPfx
import IGBlueprint.Lib.N11_4SdmPar
import IGBlueprint.Lib.N11_4StrokesUp
import IGBlueprint.Lib.N72_2FinLegFol
import IGBlueprint.Lib.N77_3FinPull
import IGBlueprint.Lib.N63_6FinSeg

/-! # Node 11.4, the strokes: the conditions on a path are Borel

`meas_begin`: a beginning on the wall or on a second curve, after which the curve avoids an open set, is a BOREL condition on the two curves (`N11_4Sgs.ana_begin₂` says
analytic). So `Mid` (`meas_mid`) and `Sofar` (`meas_sofar`) are Borel in the curves. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqe
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Rdd2
open IGBlueprint.Lib.N11_4Sdm (Sofar wnd core)
open IGBlueprint.Lib.N11_4Sdj (Geo meas_path meas_cross meas_out meas_arc meas_after)
open IGBlueprint.Lib.N11_3Fin (meas_finish)
open IGBlueprint.Lib.N11_4Sgs (meas_front meas_box₀ meas_box₁ read_prefix wall₀)
open Strand (Based)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

/-! ### A beginning -/

theorem off_iff {a : Curve} {t : ℝ} {Z : Set Sph} (ht : t ∈ I) : Disjoint (a.after (a.part 0 t)).trace Z ↔ ∀ v ∈ Icc t 1, a.run v ∉ Z := by
  have h := N11_4Sdj.rest_miss (F := a.run) (Z := Z) (N17_2Window.continuous_run a).continuousOn ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ (u := t) ht
  rw [← N11_4Sdj.part_run, ← N11_4Sdj.part_run, N1_1.part_zero_one] at h
  exact h

/-- What is asked of the beginning up to the time `r`. -/
def Bg (R : Set Sph) (fl tw : Prop) (C a : Curve) (r : ℝ) : Prop := (fl → (a.part 0 r).trace ⊆ R) ∧ (tw → (a.part 0 r).Prefix C)

theorem Bg.closed {R : Set Sph} (hR : IsClosed R) (fl tw : Prop) (C a : Curve) : IsClosed {r : ℝ | Bg R fl tw C a r} := by
  have h1 : IsClosed {r : ℝ | fl → (a.part 0 r).trace ⊆ R} := by
    by_cases h : fl
    · simp only [h, true_imp_iff]
      exact (N17_2Chart.isClosed_traceIn hR).preimage (N77_3Fin.Sup.cont_cut a)
    · simp [h]
  have h2 : IsClosed {r : ℝ | tw → (a.part 0 r).Prefix C} := by
    by_cases h : tw
    · simp only [h, true_imp_iff]
      exact (N72_2Fin.Leg.isClosed_prefix C).preimage (N77_3Fin.Sup.cont_cut a)
    · simp [h]
  exact h1.inter h2

theorem Bg.down {R : Set Sph} {fl tw : Prop} {C a : Curve} {r t : ℝ} (h : Bg R fl tw C a t) (hr : r ∈ I) (ht : t ∈ I) (hrt : r ≤ t) :
    Bg R fl tw C a r := by
  have hp : (a.part 0 r).Prefix (a.part 0 t) := N63_6Fin.part_part' a ht hr hrt
  exact ⟨fun f => (N11_1Rep.prefix_sub hp).trans (h.1 f), fun f => StrongMarkov.prefix_trans hp (h.2 f)⟩

theorem begin_iff {Z : Region} (hZ : IsOpen Z) {R : Set Sph} (hR : IsClosed R) (fl tw : Prop) (C a : Curve) :
    (∃ d, d.Prefix a ∧ Disjoint (a.after d).trace Z ∧ (fl → d.trace ⊆ R) ∧ (tw → d.Prefix C)) ↔
      a.finish ∉ Z ∧ Bg R fl tw C a 0 ∧ ∀ r : ℚ, (r : ℝ) ∈ I → Disjoint (a.after (a.part 0 r)).trace Z ∨ Bg R fl tw C a r := by
  have I0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, h1, h2⟩
    rw [off_iff ht] at h1
    have h2 : Bg R fl tw C a t := h2
    refine ⟨h1 1 ⟨ht.2, le_rfl⟩, h2.down I0 ht ht.1, fun r hr => ?_⟩
    rcases le_total t r with h | h
    · exact Or.inl ((off_iff hr).2 fun v hv => h1 v ⟨h.trans hv.1, hv.2⟩)
    · exact Or.inr (h2.down hr ht h)
  · rintro ⟨h1, h0, h⟩
    set T : Set ℝ := {t | t ∈ I ∧ ∀ v ∈ Icc t 1, a.run v ∉ Z} with hT
    have T1 : (1 : ℝ) ∈ T := ⟨⟨zero_le_one, le_rfl⟩, fun v hv => by rw [le_antisymm hv.2 hv.1]; exact h1⟩
    have bT : BddBelow T := ⟨0, fun t ht => ht.1.1⟩
    set s := sInf T
    have sI : s ∈ I := ⟨le_csInf ⟨1, T1⟩ fun t ht => ht.1.1, csInf_le bT T1⟩
    have above : ∀ v, s < v → v ≤ 1 → a.run v ∉ Z := fun v hv hv1 => by
      obtain ⟨t, ht, htv⟩ := exists_lt_of_csInf_lt ⟨1, T1⟩ hv
      exact ht.2 v ⟨htv.le, hv1⟩
    have sZ : a.run s ∉ Z := fun hs => by
      rcases sI.2.eq_or_lt with e | hlt
      · exact h1 (by rw [e] at hs; exact hs)
      · have ho : a.run ⁻¹' Z ∈ 𝓝[>] s := mem_nhdsWithin_of_mem_nhds ((hZ.preimage (N17_2Window.continuous_run a)).mem_nhds hs)
        obtain ⟨v, hv, hv'⟩ := Filter.nonempty_of_mem (Filter.inter_mem ho (Ioc_mem_nhdsGT hlt))
        exact above v hv'.1 hv'.2 hv
    have sT : ∀ v ∈ Icc s 1, a.run v ∉ Z := fun v hv => by
      rcases hv.1.eq_or_lt with e | h
      · rw [← e]; exact sZ
      · exact above v h hv.2
    have sB : Bg R fl tw C a s := by
      rcases sI.1.eq_or_lt with e | hlt
      · rw [← e]; exact h0
      · have hc := Bg.closed hR fl tw C a
        refine hc.closure_subset_iff.2 (show {r : ℝ | ∃ q : ℚ, (q : ℝ) = r ∧ 0 < r ∧ r < s} ⊆ _ from ?_) ?_
        · rintro _ ⟨q, rfl, hq0, hqs⟩
          have hq : (q : ℝ) ∈ I := ⟨hq0.le, hqs.le.trans sI.2⟩
          refine (h q hq).resolve_left fun h2 => ?_
          exact absurd (csInf_le bT ⟨hq, (off_iff hq).1 h2⟩) (not_le.2 hqs)
        · refine Metric.mem_closure_iff.2 fun ε hε => ?_
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hlt (sub_lt_self s hε))
          refine ⟨q, ⟨q, rfl, (le_max_left _ _).trans_lt hq1, hq2⟩, ?_⟩
          rw [Real.dist_eq, abs_of_pos (sub_pos.2 hq2)]
          linarith [(le_max_right 0 (s - ε)).trans_lt hq1]
    exact ⟨a.part 0 s, ⟨s, sI, rfl⟩, (off_iff sI).2 sT, sB.1, sB.2⟩

/-- **A beginning on the wall or on a second curve, after which the curve avoids an open set, is a Borel condition.** -/
theorem meas_begin {Z : Region} (hZ : IsOpen Z) {R : Set Sph} (hR : IsClosed R) (fl tw : Prop) :
    MeasurableSet {z : Curve × Curve | ∃ d, d.Prefix z.2 ∧ Disjoint (z.2.after d).trace Z ∧ (fl → d.trace ⊆ R) ∧ (tw → d.Prefix z.1)} := by
  have cut : ∀ r : ℝ, Measurable fun z : Curve × Curve => z.2.part 0 r := fun r => meas_cutAt.comp (measurable_snd.prodMk measurable_const)
  have b : ∀ r : ℝ, MeasurableSet {z : Curve × Curve | Bg R fl tw z.1 z.2 r} := fun r =>
    (measurableSet_imp fl ((cut r) (measurableSet_trace_sub hR))).inter (measurableSet_imp tw (((cut r).prodMk measurable_fst) N11_4Strokes.measurableSet_prefix))
  have o : ∀ r : ℚ, MeasurableSet {z : Curve × Curve | (r : ℝ) ∈ I → Disjoint (z.2.after (z.2.part 0 r)).trace Z ∨ Bg R fl tw z.1 z.2 r} := fun r => by
    by_cases hr : (r : ℝ) ∈ I
    · have h1 : MeasurableSet {z : Curve × Curve | Disjoint (z.2.after (z.2.part 0 r)).trace Z} := by
        refine (congrArg MeasurableSet (Set.ext fun z => ?_)).mp ((measurable_snd.prodMk measurable_const : Measurable fun z : Curve × Curve => (z.2, (r : ℝ))) (meas_off hZ))
        exact mem_off.trans (and_iff_right hr)
      simp only [hr, true_imp_iff]
      exact h1.union (b r)
    · simp [hr]
  have f : MeasurableSet {z : Curve × Curve | z.2.finish ∉ Z} := ((N1_1.measurable_finish.comp measurable_snd) hZ.measurableSet).compl
  refine (congrArg MeasurableSet (Set.ext fun z => ?_)).mp (f.inter ((b 0).inter (MeasurableSet.iInter o)))
  refine Iff.trans ?_ (begin_iff hZ hR fl tw z.1 z.2).symm
  simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]

theorem meas_miss {Z : Set Sph} (hZ : IsOpen Z) : MeasurableSet {c : Curve | Disjoint c.trace Z} :=
  (congrArg MeasurableSet (Set.ext fun c : Curve => subset_compl_iff_disjoint_right (s := c.trace) (t := Z))).mp (measurableSet_trace_sub hZ.isClosed_compl)

/-! ### `Mid` and `Sofar` -/

variable {A : Scheme} {Φ : Strand A}

/-- **The event `Mid` is Borel in the two walks**; the first walk is simple if it is used. -/
theorem meas_mid (G : Geo Φ) (B₀ : Based Φ.p Φ.L A Φ.a Φ.J₀) (B₁ : Based Φ.p Φ.L A Φ.b Φ.J₁) :
    MeasurableSet {z : Curve × Curve | (Φ.i = false → z.1.Simple) ∧ Φ.Mid z.1 z.2} := by
  have mp := meas_path G
  have ma := meas_arc G
  have mo : ∀ e : End, Measurable fun z : Curve × Curve => e.outward z.1 := fun e => (measurable_outward e).comp measurable_fst
  have d1 : MeasurableSet {c | (Φ.path c).finish ∈ Φ.W Φ.a} := mp (meas_finish (G.W_closed _))
  have d3 : MeasurableSet {c | Flat Φ.i Φ.a Φ.u → (Φ.path c).trace ⊆ closure Φ.s.physicalRay} :=
    measurableSet_imp _ (mp (measurableSet_trace_sub isClosed_closure))
  have d4 : MeasurableSet {z : Curve × Curve | Twin Φ.i Φ.a Φ.u → Φ.path z.2 = Φ.path (Φ.a.outward z.1)} :=
    measurableSet_imp _ (measurableSet_curve_eq (mp.comp measurable_snd) (mp.comp (mo _)))
  have d0 : MeasurableSet {z : Curve × Curve | Φ.i = false → z.1.Simple} :=
    measurableSet_imp _ (measurable_fst N4_5I.measurableSet_simple)
  have m1 : MeasurableSet {c | (Φ.arc c).Simple} := ma N4_5I.measurableSet_simple
  have m2 : MeasurableSet {c | (Φ.arc c).finish ∈ Φ.V Φ.b} := ma (meas_finish (G.V_closed _))
  have a0 : MeasurableSet {z : Curve × Curve | ¬N11_4Sde.Boxed Φ.i Φ.a Φ.u → ∃ d, d.Prefix (Φ.arc z.2) ∧
      Disjoint ((Φ.arc z.2).after d).trace (Φ.a.near (Φ.h Φ.a - 40 * Φ.L)) ∧ (Flat Φ.i Φ.a Φ.u → d.trace ⊆ closure Φ.s.physicalRay) ∧
      (Twin Φ.i Φ.a Φ.u → d.Prefix ((Φ.a.outward z.1).after (Φ.path (Φ.a.outward z.1))))} :=
    measurableSet_imp _ ((((meas_after G).comp (mo _)).prodMk (ma.comp measurable_snd)) (meas_begin (N12_2Fin.near_open _ _) isClosed_closure _ _))
  have a1 : MeasurableSet {z : Curve × Curve | ¬N11_4Sde.Boxed Φ.i Φ.b Φ.u → ∃ d, d.Prefix (Φ.arc z.2).rev ∧
      Disjoint ((Φ.arc z.2).rev.after d).trace (Φ.b.near (Φ.h Φ.b - 40 * Φ.L)) ∧ (Flat Φ.i Φ.b Φ.u → d.trace ⊆ closure Φ.s.physicalRay) ∧
      (Twin Φ.i Φ.b Φ.u → d.Prefix (N10_9Fin.aft (Φ.b.outward z.1, N14_1.cutToRead Φ.b (Φ.V Φ.b) z.1)))} :=
    measurableSet_imp _ (((N10_9Fin.measurable_aft.comp ((mo _).prodMk ((N14_1.measurable_cutToRead _ (G.V_closed _)).comp measurable_fst))).prodMk
      (N11_3Fin.meas_rev.comp (ma.comp measurable_snd))) (meas_begin (N12_2Fin.near_open _ _) isClosed_closure _ _))
  have h := (((measurable_snd (d1.inter ((meas_front G B₀).inter (d3.inter (m1.inter (m2.inter
    ((meas_box₀ G B₀).inter (meas_box₁ G B₁)))))))).inter (d4.inter d0))).inter (a0.inter a1)
  refine (congrArg MeasurableSet (Set.ext fun z => ?_)).mp h
  have ha : (Φ.i = false → z.1.Simple) → Twin Φ.i Φ.b Φ.u →
      (Φ.b.outward z.1).after (N14_1.cutToRead Φ.b (Φ.V Φ.b) z.1) = N10_9Fin.aft (Φ.b.outward z.1, N14_1.cutToRead Φ.b (Φ.V Φ.b) z.1) :=
    fun hs ht => N10_9Fin.after_eq (read_prefix _ _ (hs ht.1))
  constructor
  · rintro ⟨⟨⟨h1, h2, h3, h5, h6, h7, h10⟩, h4, h0⟩, h8, h9⟩
    refine ⟨h0, ⟨h1, h2, h3, h4⟩, h5, h6, h7, h8, h10, fun hb => ?_⟩
    obtain ⟨d, k1, k2, k3, k4⟩ := h9 hb
    exact ⟨d, k1, k2, k3, fun ht => (ha h0 ht).symm ▸ k4 ht⟩
  · rintro ⟨h0, h⟩
    refine ⟨⟨⟨h.dep.hit, h.dep.boxed, h.dep.flat, h.simple, h.hit, h.boxed₀, h.boxed₁⟩, h.dep.twin, h0⟩, h.free₀, fun hb => ?_⟩
    obtain ⟨d, k1, k2, k3, k4⟩ := h.free₁ hb
    exact ⟨d, k1, k2, k3, fun ht => ha h0 ht ▸ k4 ht⟩

/-- **The clauses of `Sofar` are Borel** in the first walk, the crossing and the path. -/
theorem meas_sofar (G : Geo Φ) (B₀ : Based Φ.p Φ.L A Φ.a Φ.J₀) :
    MeasurableSet {q : (Curve × (Curve × Curve)) × Curve | Sofar Φ q.1.1 q.1.2 q.2} := by
  have mz := N11_4ProtectedStroke.meas_zoom Φ.a (Φ.h Φ.a)
  have mm : Measurable fun q : (Curve × (Curve × Curve)) × Curve => zoomEnd Φ.a (Φ.h Φ.a) q.2 := mz.comp measurable_snd
  have b1 : MeasurableSet {q : (Curve × (Curve × Curve)) × Curve | N11_4Sde.Boxed Φ.i Φ.a Φ.u →
      startIn {c | ∃ c' ∈ Φ.F₀.K, c.Prefix c'} Φ.a (20 * Φ.L) (15 * Φ.L) ((zoomEnd Φ.a (Φ.h Φ.a) q.1.2.1).join (zoomEnd Φ.a (Φ.h Φ.a) q.2)) ∧
        Disjoint (zoomEnd Φ.a (Φ.h Φ.a) q.2).trace (interior (Φ.F₀.F.box.F '' {z ∈ EndBox.frame | z.re ≤ 3/2 ∧ |z.im| ≤ 2}))} := by
    by_cases h : N11_4Sde.Boxed Φ.i Φ.a Φ.u
    · have kc := N11_4Shw.box_pfx_closed B₀.ok (s := Φ.s) (wall₀ B₀ h)
      refine measurableSet_imp _ (MeasurableSet.inter ?_ ?_)
      · exact (CurveMeas.measurable_join.comp ((mz.comp measurable_fst.snd.fst).prodMk mm)) (measurableSet_startIn kc _ _ _)
      · exact mm (meas_miss isOpen_interior)
    · simp [h]
  have b2 : MeasurableSet {q : (Curve × (Curve × Curve)) × Curve | ¬N11_4Sde.Boxed Φ.i Φ.a Φ.u → ∃ d, d.Prefix q.2 ∧
      Disjoint (q.2.after d).trace (wnd Φ Φ.a) ∧ (Flat Φ.i Φ.a Φ.u → d.trace ⊆ closure Φ.s.physicalRay) ∧
      (Twin Φ.i Φ.a Φ.u → d.Prefix ((Φ.a.outward q.1.1).after (Φ.path (Φ.a.outward q.1.1))))} :=
    measurableSet_imp _ ((((meas_after G).comp ((measurable_outward _).comp measurable_fst.fst)).prodMk measurable_snd)
      (meas_begin (Z := wnd Φ Φ.a) (N12_2Fin.near_open _ _) (R := closure Φ.s.physicalRay) isClosed_closure (Flat Φ.i Φ.a Φ.u) (Twin Φ.i Φ.a Φ.u)))
  refine (congrArg MeasurableSet (Set.ext fun q => ?_)).mp (b1.inter b2)
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.boxed, h.free⟩⟩

end IGBlueprint.Lib.N11_4Sqe
