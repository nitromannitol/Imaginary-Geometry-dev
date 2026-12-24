import IGBlueprint.Labels
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N1_1Pass
import IGBlueprint.Lib.N1_1LiftCut
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N3_2
import IGBlueprint.Lib.N4_1Transfer
import IGBlueprint.Lib.N9_4FinStat
import IGBlueprint.Lib.N11_4CupMass
import IGBlueprint.Lib.N11_4CardMRestore
import IGBlueprint.Lib.N14_1Meas
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N17_2Window

/-!
# Node 11.4, measurability of `card_M`: the test sets are Borel

`uninterrupted` is read through the last visit `lastIn Z a` of an arc to the open set `Z`.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N11_4

open IGBlueprint

local instance : BorelSpace Sph := ⟨rfl⟩

attribute [-instance] IGBlueprint.curveTopology

/-! ### The last visit of an open set -/

def visits (Z : Region) (a : Curve) : Set ℝ := {u | u ∈ unitInterval ∧ a.run u ∈ Z}

def lastIn (Z : Region) (a : Curve) : ℝ := sSup (insert 0 (visits Z a))

lemma visits_bdd (Z : Region) (a : Curve) : BddAbove (insert 0 (visits Z a)) :=
  ⟨1, by
    rintro u (rfl | hu)
    · exact zero_le_one
    · exact hu.1.2⟩

lemma lastIn_mem (Z : Region) (a : Curve) : lastIn Z a ∈ unitInterval :=
  ⟨le_csSup (visits_bdd Z a) (mem_insert _ _), csSup_le (insert_nonempty _ _) (by
    rintro u (rfl | hu)
    · exact zero_le_one
    · exact hu.1.2)⟩

lemma le_lastIn {Z : Region} {a : Curve} {u : ℝ} (hu : u ∈ visits Z a) : u ≤ lastIn Z a :=
  le_csSup (visits_bdd Z a) (mem_insert_of_mem _ hu)

lemma lastIn_le {Z : Region} {a : Curve} {p : ℝ} (hp : 0 ≤ p) (h : ∀ u ∈ visits Z a, u ≤ p) :
    lastIn Z a ≤ p :=
  csSup_le (insert_nonempty _ _) (by
    rintro u (rfl | hu)
    · exact hp
    · exact h u hu)

/-- An arc ending outside an open `Z` does not meet it after the last visit. -/
lemma after_lastIn {Z : Region} {a : Curve} (hZ : IsOpen Z) (h1 : a.run 1 ∉ Z) {u : ℝ}
    (hu : u ∈ Icc (lastIn Z a) 1) : a.run u ∉ Z := by
  intro hZu
  have huI : u ∈ unitInterval := ⟨(lastIn_mem Z a).1.trans hu.1, hu.2⟩
  have e : u = lastIn Z a := le_antisymm (le_lastIn ⟨huI, hZu⟩) hu.1
  have u1 : u < 1 := lt_of_le_of_ne hu.2 fun k => h1 (k ▸ hZu)
  have hn : a.run ⁻¹' Z ∈ 𝓝 u :=
    (hZ.preimage (N17_2Window.continuous_run a)).mem_nhds hZu
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 hn
  set v := min (u + δ / 2) 1 with hv
  have uv : u < v := lt_min (by linarith) u1
  have hvb : v ∈ Metric.ball u δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 uv)]
    linarith [min_le_left (u + δ / 2) 1]
  have : v ≤ lastIn Z a :=
    le_lastIn ⟨⟨huI.1.trans uv.le, min_le_right _ _⟩, hb hvb⟩
  linarith

lemma part_zero_part {a : Curve} {p q : ℝ} (hp : p ∈ unitInterval) (hq : q ∈ unitInterval) :
    (a.part 0 p).part 0 q = a.part 0 (p * q) := N1_1.part_part a hp hq

/-- The last visit of an arc is the last visit of any prefix that contains all of them. -/
lemma part_lastIn {Z : Region} {a : Curve} {p : ℝ} (hp : p ∈ unitInterval)
    (h : ∀ u ∈ visits Z a, u ≤ p) (h' : ∀ u ∈ visits Z a, u = p → p = 0 → False) :
    a.part 0 (lastIn Z a) = (a.part 0 p).part 0 (lastIn Z (a.part 0 p)) := by
  have run : ∀ s ∈ unitInterval, (a.part 0 p).run s = a.run (p * s) := fun s hs =>
    N1_1.part_run a hp hs
  have key : lastIn Z a = p * lastIn Z (a.part 0 p) := by
    apply le_antisymm
    · refine lastIn_le (mul_nonneg hp.1 (lastIn_mem _ _).1) fun u hu => ?_
      have up := h u hu
      have p0 : 0 < p := lt_of_le_of_ne hp.1 fun e =>
        h' u hu (le_antisymm up (e ▸ hu.1.1)) e.symm
      have m : u / p ∈ unitInterval := ⟨div_nonneg hu.1.1 p0.le, (div_le_one p0).2 up⟩
      have : u / p ∈ visits Z (a.part 0 p) :=
        ⟨m, by rw [run _ m, mul_div_cancel₀ _ p0.ne']; exact hu.2⟩
      have := mul_le_mul_of_nonneg_left (le_lastIn this) hp.1
      rwa [mul_div_cancel₀ _ p0.ne'] at this
    · rcases eq_or_lt_of_le hp.1 with e | p0
      · rw [← e, zero_mul]
        exact (lastIn_mem _ _).1
      · have : lastIn Z (a.part 0 p) ≤ lastIn Z a / p := by
          refine lastIn_le (div_nonneg (lastIn_mem _ _).1 p0.le) fun s hs => ?_
          rw [le_div_iff₀ p0, mul_comm]
          refine le_lastIn ⟨unitInterval.mul_mem hp hs.1, ?_⟩
          rw [← run s hs.1]
          exact hs.2
        rwa [le_div_iff₀ p0, mul_comm] at this
  rw [key, part_zero_part hp (lastIn_mem _ _)]

/-- A prefix whose continuation misses `Z` contains all visits. -/
lemma visits_le_of_after {Z : Region} {a : Curve} (ha : a.Simple) {p : ℝ} (hp : p ∈ unitInterval)
    (hd : Disjoint (a.after (a.part 0 p)).trace Z) :
    (∀ u ∈ visits Z a, u < p) ∧ a.run 1 ∉ Z := by
  rw [after_of_simple ha hp] at hd
  refine ⟨fun u hu => ?_, fun h => ?_⟩
  · by_contra k
    exact disjoint_left.1 hd (mem_part_trace ha hp ⟨not_lt.1 k, hu.1.2⟩) hu.2
  · exact disjoint_left.1 hd (mem_part_trace ha hp ⟨hp.2, le_rfl⟩) h

lemma disjoint_after_lastIn {Z : Region} (hZ : IsOpen Z) {a : Curve} (ha : a.Simple)
    (h1 : a.run 1 ∉ Z) : Disjoint (a.after (a.part 0 (lastIn Z a))).trace Z := by
  have hm := lastIn_mem Z a
  rw [after_of_simple ha hm, N15_1.trace_part a hm.1 hm.2 le_rfl]
  rw [disjoint_left]
  rintro _ ⟨u, hu, rfl⟩
  exact after_lastIn hZ h1 hu

lemma prefix_lastIn (Z : Region) (a : Curve) : (a.part 0 (lastIn Z a)).Prefix a :=
  ⟨_, lastIn_mem Z a, rfl⟩

lemma sameEndVisits_iff {Z : Region} (hZ : IsOpen Z) {a b : Curve} (ha : a.Simple)
    (hb : b.Simple) : SameEndVisits Z a b ↔
    a.run 1 ∉ Z ∧ b.run 1 ∉ Z ∧ a.part 0 (lastIn Z a) = b.part 0 (lastIn Z b) := by
  constructor
  · rintro ⟨c, ⟨p, hp, ep⟩, ⟨q, hq, eq⟩, da, db⟩
    obtain ⟨sa, a1⟩ := visits_le_of_after ha hp (ep ▸ da)
    obtain ⟨sb, b1⟩ := visits_le_of_after hb hq (eq ▸ db)
    refine ⟨a1, b1, ?_⟩
    rw [part_lastIn hp (fun u hu => (sa u hu).le)
        (fun u hu e _ => absurd e (sa u hu).ne),
      part_lastIn hq (fun u hu => (sb u hu).le)
        (fun u hu e _ => absurd e (sb u hu).ne), ep, eq]
  · rintro ⟨a1, b1, e⟩
    refine ⟨_, prefix_lastIn Z a, e ▸ prefix_lastIn Z b, disjoint_after_lastIn hZ ha a1, ?_⟩
    rw [e]
    exact disjoint_after_lastIn hZ hb b1

lemma prefix_after_iff {Z : Region} (hZ : IsOpen Z) {a : Curve} (ha : a.Simple)
    (P : Curve → Prop) (mono : ∀ d e : Curve, d.trace ⊆ e.trace → P e → P d) :
    (∃ d, d.Prefix a ∧ P d ∧ Disjoint (a.after d).trace Z) ↔
      a.run 1 ∉ Z ∧ P (a.part 0 (lastIn Z a)) := by
  constructor
  · rintro ⟨d, ⟨p, hp, ep⟩, hP, hd⟩
    obtain ⟨sa, a1⟩ := visits_le_of_after ha hp (ep ▸ hd)
    refine ⟨a1, mono _ _ ?_ hP⟩
    have hm := lastIn_mem Z a
    have le : lastIn Z a ≤ p := lastIn_le hp.1 fun u hu => (sa u hu).le
    rw [← ep, prefix_trace hm, prefix_trace hp]
    exact image_mono (Icc_subset_Icc_right le)
  · rintro ⟨a1, hP⟩
    exact ⟨_, prefix_lastIn Z a, hP, disjoint_after_lastIn hZ ha a1⟩

lemma noRealInterval_mono {s : Side} {d e : Curve} (h : d.trace ⊆ e.trace)
    (he : noRealInterval e s) : noRealInterval d s := by
  unfold noRealInterval at he ⊢
  refine subset_empty_iff.1 (he ▸ interior_mono ?_)
  exact inter_subset_inter_left _ (preimage_mono h)

/-! ### Borel pieces -/

lemma measurableSet_run_mem (u : ℝ) {S : Set Sph} (hS : MeasurableSet S) :
    MeasurableSet {c : Curve | c.run u ∈ S} := N1_1.measurable_run u hS

lemma measurable_lastIn {Z : Region} (hZ : IsOpen Z) : Measurable (lastIn Z) := by
  refine measurable_of_Ioi fun t => ?_
  rcases lt_or_ge t 0 with ht | ht
  · have : lastIn Z ⁻¹' Ioi t = univ :=
      eq_univ_of_forall fun c => ht.trans_le (lastIn_mem Z c).1
    rw [this]
    exact .univ
  have e : lastIn Z ⁻¹' Ioi t = ⋃ r : ℚ, ⋃ _ : (r : ℝ) ∈ unitInterval ∧ t < (r : ℝ),
      {c : Curve | c.run r ∈ Z} := by
    ext c
    simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_setOf_eq, exists_prop]
    constructor
    · intro h
      obtain ⟨u, hu, tu⟩ := exists_lt_of_lt_csSup (insert_nonempty _ _) h
      rcases hu with rfl | hu
      · exact absurd tu (not_lt.2 ht)
      have hn : c.run ⁻¹' Z ∈ 𝓝 u :=
        (hZ.preimage (N17_2Window.continuous_run c)).mem_nhds hu.2
      obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 hn
      have lt : max t (u - δ) < u := max_lt tu (by linarith)
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn lt
      have tr : t < (r : ℝ) := (le_max_left _ _).trans_lt hr1
      refine ⟨r, ⟨⟨ht.trans tr.le, hr2.le.trans hu.1.2⟩, tr⟩, hb ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.2 hr2)]
      linarith [(le_max_right t (u - δ)).trans_lt hr1]
    · rintro ⟨r, ⟨hr, tr⟩, hZr⟩
      exact tr.trans_le (le_lastIn ⟨hr, hZr⟩)
  rw [e]
  exact MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun _ =>
    measurableSet_run_mem _ hZ.measurableSet

lemma measurable_cut {α : Type*} [MeasurableSpace α] {a : α → Curve} (ha : Measurable a)
    {Z : Region} (hZ : IsOpen Z) :
    Measurable fun x => (a x).part 0 (lastIn Z (a x)) := by
  have g : Measurable fun x => ((a x, 0, lastIn Z (a x)) : Curve × ℝ × ℝ) :=
    ha.prodMk (measurable_const.prodMk ((measurable_lastIn hZ).comp ha))
  exact CurveMeas.measurable_part.comp g

lemma measurableSet_trace_sub {F : Set Sph} (hF : IsClosed F) :
    MeasurableSet {c : Curve | c.trace ⊆ F} := by
  have e : {c : Curve | c.trace ⊆ F} =
      ⋂ q : ℚ, ⋂ _ : (q : ℝ) ∈ unitInterval, {c : Curve | c.run q ∈ F} := by
    ext c
    simp only [mem_setOf_eq, mem_iInter]
    constructor
    · exact fun h q hq => h ⟨q, hq, rfl⟩
    · rintro h _ ⟨u, hu, rfl⟩
      have hu' : u ∈ closure (Ioo (0 : ℝ) 1 ∩ range ((↑) : ℚ → ℝ)) := by
        have := Rat.denseRange_cast.open_subset_closure_inter (isOpen_Ioo (a := (0 : ℝ)) (b := 1))
        have h2 := closure_mono this
        rw [closure_closure, closure_Ioo zero_ne_one] at h2
        exact h2 hu
      refine hF.closure_subset ((image_closure_subset_closure_image
        (N17_2Window.continuous_run c)).trans (closure_mono ?_) ⟨u, hu', rfl⟩)
      rintro _ ⟨_, ⟨ht, q, rfl⟩, rfl⟩
      exact h q (Ioo_subset_Icc_self ht)
  rw [e]
  exact MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
    measurableSet_run_mem _ hF.measurableSet

lemma measurableSet_halfChord_c : MeasurableSet {c : Curve | halfChord c} :=
  (measurableSet_run_mem 0 (measurableSet_singleton (pt 0))).inter
    ((measurableSet_run_mem 1 (measurableSet_singleton pole)).inter
      (measurableSet_trace_sub isClosed_closure))

lemma measurableSet_noRealInterval (s : Side) :
    MeasurableSet {c : Curve | noRealInterval c s} := by
  have closedT : ∀ c : Curve, IsClosed c.realTrace := fun c =>
    (isCompact_Icc.image (N17_2Window.continuous_run c)).isClosed.preimage
      (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
  have e : {c : Curve | noRealInterval c s} =
      ⋂ q : ℚ, ⋂ r : ℚ, ⋂ _ : (q : ℝ) < r ∧ Icc (q : ℝ) r ⊆ s.ray,
        ⋃ x : ℚ, ⋃ _ : (x : ℝ) ∈ Ioo (q : ℝ) r, {c : Curve | Disjoint c.trace {realPt x}}ᶜ ᶜ := by
    ext c
    simp only [mem_setOf_eq, mem_iInter, mem_iUnion, compl_compl, exists_prop,
      disjoint_singleton_right]
    constructor
    · rintro h q r ⟨qr, hr⟩
      by_contra k
      push Not at k
      have sub : Ioo (q : ℝ) r ⊆ c.realTrace := by
        intro u hu
        have hu' : u ∈ closure (Ioo (q : ℝ) r ∩ range ((↑) : ℚ → ℝ)) :=
          Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo hu
        refine (closedT c).closure_subset (closure_mono ?_ hu')
        rintro _ ⟨hx, x, rfl⟩
        exact k x hx
      have : Ioo (q : ℝ) r ⊆ interior (c.realTrace ∩ s.ray) :=
        interior_maximal (subset_inter sub (Ioo_subset_Icc_self.trans hr)) isOpen_Ioo
      rw [h] at this
      exact (nonempty_Ioo.2 qr).ne_empty (subset_empty_iff.1 this)
    · intro h
      unfold noRealInterval
      refine eq_empty_of_forall_notMem fun u hu => ?_
      obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 isOpen_interior u hu
      obtain ⟨q, q1, q2⟩ := exists_rat_btwn (show u - δ < u by linarith)
      obtain ⟨r, r1, r2⟩ := exists_rat_btwn (show u < u + δ by linarith)
      have sub : Icc (q : ℝ) r ⊆ c.realTrace ∩ s.ray := fun v hv => by
        refine interior_subset (hb ?_)
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
      obtain ⟨x, hx, hn⟩ := h q r ⟨q2.trans r1, sub.trans inter_subset_right⟩
      exact hn (sub (Ioo_subset_Icc_self hx)).1
  rw [e]
  refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ =>
    MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun _ => ?_
  exact (N4_1.measurableSet_disjoint_trace isCompact_singleton).compl.compl

lemma measurableSet_curve_eq {α : Type*} [MeasurableSpace α] {f g : α → Curve}
    (hf : Measurable f) (hg : Measurable g) : MeasurableSet {x | f x = g x} :=
  (hf.prodMk hg) (isClosed_diagonal (X := Curve)).measurableSet

/-! ### `uninterrupted` -/

lemma measurable_rev_c : Measurable Curve.rev := N17_2Rev.continuous_rev.measurable

lemma measurable_walkArc (s : Side) (first : Bool) : Measurable fun w : Walks => walkArc w s first := by
  have hs : Measurable fun w : Walks => WalkSide s w := by
    cases s
    · exact measurable_fst
    · exact measurable_snd
  cases first
  · exact measurable_rev_c.comp (measurable_snd.comp hs)
  · exact measurable_fst.comp hs

lemma measurable_outward (e : End) : Measurable e.outward := by
  unfold End.outward
  by_cases h : e = .bottom
  · simp only [h, if_true]
    exact measurable_id
  · simp only [h, if_false]
    exact measurable_rev_c

lemma outward_simple (e : End) {c : Curve} (hc : c.Simple) : (e.outward c).Simple := by
  unfold End.outward
  split_ifs
  · exact hc
  · exact N14_1.simple_rev hc

lemma near_open (e : End) (d : ℝ) : IsOpen (e.near d) := by
  have : IsOpen {p : Sph | low (-d) p} := by
    have e' : {p : Sph | low (-d) p} = {pt 0} ∪ pt '' Metric.ball 0 (Real.exp (-d)) := by
      ext p
      constructor
      · rintro (rfl | ⟨hp, hl⟩)
        · exact Or.inl rfl
        · induction p using OnePoint.rec with
          | infty => exact absurd rfl hp
          | coe z =>
            rcases eq_or_ne z 0 with rfl | hz
            · exact Or.inl rfl
            refine Or.inr ⟨z, ?_, rfl⟩
            rw [Metric.mem_ball, dist_zero_right, ← Real.log_lt_iff_lt_exp (norm_pos_iff.2 hz)]
            exact hl
      · rintro (h | ⟨z, hz, rfl⟩)
        · exact Or.inl h
        rcases eq_or_ne z 0 with rfl | hz0
        · exact Or.inl rfl
        refine Or.inr ⟨OnePoint.coe_ne_infty z, ?_⟩
        rw [Metric.mem_ball, dist_zero_right, ← Real.log_lt_iff_lt_exp (norm_pos_iff.2 hz0)] at hz
        exact hz
    rw [e']
    have hball : IsOpen (pt '' Metric.ball (0 : ℂ) (Real.exp (-d))) :=
      OnePoint.isOpenMap_coe _ Metric.isOpen_ball
    have : {pt 0} ∪ pt '' Metric.ball (0 : ℂ) (Real.exp (-d)) =
        pt '' Metric.ball (0 : ℂ) (Real.exp (-d)) :=
      union_eq_right.2 (singleton_subset_iff.2 ⟨0, Metric.mem_ball_self (Real.exp_pos _), rfl⟩)
    rw [this]
    exact hball
  exact this.preimage (turn_cont e)

/-- The Borel reading of `uninterrupted` for one side. -/
def sideOK (p : Profile) (e : End) (R : ℝ) (s : Side) (w : Walks) : Prop :=
  let a := e.outward (walkArc w s true)
  let b := e.outward (walkArc w s false)
  let u := e.wallValue (p.wall s)
  let Z := e.near R
  let same := a.run 1 ∉ Z ∧ b.run 1 ∉ Z ∧ a.part 0 (lastIn Z a) = b.part 0 (lastIn Z b)
  ((0 < u → same) ∧
    (u ≤ 0 → a.run 1 ∉ Z ∧ (a.part 0 (lastIn Z a)).trace ⊆ closure s.physicalRay) ∧
    (u = 0 → same) ∧
    (u ≠ 0 → b.run 1 ∉ Z ∧ noRealInterval (b.part 0 (lastIn Z b)) s))

lemma uninterrupted_iff (p : Profile) (e : End) (R : ℝ) (w : Walks)
    (hw : ∀ s i, (walkArc w s i).Simple) :
    w.uninterrupted p e R ↔ ∀ s, sideOK p e R s w := by
  unfold Walks.uninterrupted sideOK
  refine forall_congr' fun s => ?_
  have hZ := near_open e R
  have ha := outward_simple e (hw s true)
  have hb := outward_simple e (hw s false)
  have h2 : ∀ a : Curve, a.Simple →
      ((a.trace ∩ e.near R ⊆ closure s.physicalRay ∧
        ∃ d, d.Prefix a ∧ d.trace ⊆ closure s.physicalRay ∧
          Disjoint (a.after d).trace (e.near R)) ↔
        a.run 1 ∉ e.near R ∧ (a.part 0 (lastIn (e.near R) a)).trace ⊆ closure s.physicalRay) := by
    intro a ha
    rw [prefix_after_iff hZ ha (fun d => d.trace ⊆ closure s.physicalRay)
      (fun d d' h h' => h.trans h')]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rintro _ ⟨⟨u, hu, rfl⟩, hZu⟩
    refine h.2 ?_
    rw [prefix_trace (lastIn_mem _ _)]
    exact ⟨u, ⟨hu.1, le_lastIn ⟨hu, hZu⟩⟩, rfl⟩
  have h3 : ∀ b : Curve, b.Simple →
      ((∃ d, d.Prefix b ∧ noRealInterval d s ∧ Disjoint (b.after d).trace (e.near R)) ↔
        b.run 1 ∉ e.near R ∧ noRealInterval (b.part 0 (lastIn (e.near R) b)) s) :=
    fun b hb => prefix_after_iff hZ hb (fun d => noRealInterval d s)
      (fun d d' h h' => noRealInterval_mono h h')
  exact and_congr (imp_congr Iff.rfl (sameEndVisits_iff hZ ha hb))
    (and_congr (imp_congr Iff.rfl (h2 _ ha))
      (and_congr (imp_congr Iff.rfl (sameEndVisits_iff hZ ha hb))
        (imp_congr Iff.rfl (h3 _ hb))))

lemma measurableSet_imp {α : Type*} [MeasurableSpace α] (P : Prop) {S : α → Prop}
    (h : MeasurableSet {x | S x}) : MeasurableSet {x | P → S x} := by
  by_cases hP : P
  · simpa [hP] using h
  · simp [hP]

lemma measurableSet_sideOK (p : Profile) (e : End) (R : ℝ) (s : Side) :
    MeasurableSet {w : Walks | sideOK p e R s w} := by
  have hZ := near_open e R
  have ha : Measurable fun w : Walks => e.outward (walkArc w s true) :=
    (measurable_outward e).comp (measurable_walkArc s true)
  have hb : Measurable fun w : Walks => e.outward (walkArc w s false) :=
    (measurable_outward e).comp (measurable_walkArc s false)
  have end1 : ∀ c : Walks → Curve, Measurable c →
      MeasurableSet {w | (c w).run 1 ∉ e.near R} := fun c hc =>
    (hc (measurableSet_run_mem 1 hZ.measurableSet)).compl
  have ca := measurable_cut ha hZ
  have cb := measurable_cut hb hZ
  have same := (end1 _ ha).inter ((end1 _ hb).inter (measurableSet_curve_eq ca cb))
  have ray := (end1 _ ha).inter (ca (measurableSet_trace_sub
    (isClosed_closure (s := s.physicalRay))))
  have nr := (end1 _ hb).inter (cb (measurableSet_noRealInterval s))
  exact (measurableSet_imp _ same).inter ((measurableSet_imp _ ray).inter
    ((measurableSet_imp _ same).inter (measurableSet_imp _ nr)))

/-! ### The label tests -/

lemma measurable_zoom (e : End) (d : ℝ) : Measurable (zoomEnd e d) :=
  (N17_2Chart.continuous_mapCurve
    (N17_2Rev.continuous_dilation (Real.exp_pos (-(e.sign * d))))).measurable

lemma measurableSet_fits {A : ArcLabel} {e : End} {L n d : ℝ} {mid extra : Bool}
    (hA : A.valid e L n mid) (hm : extra = true → mid = true) :
    MeasurableSet {c : Curve | A.fits e d extra c} := by
  have hu : MeasurableSet {c : Curve | A.uses e extra c} := by
    cases extra
    · exact hA.2.2.2.2.1.1
    · exact (hA.2.2.2.2.2.2 (hm rfl)).2.1.1
  exact measurable_zoom e d hu

end IGBlueprint.Lib.N11_4
