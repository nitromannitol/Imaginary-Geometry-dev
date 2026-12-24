import IGBlueprint.Lib.N11_4SdgDefs
import IGBlueprint.Lib.N19_1RepEnum

/-! # Node 11.4, `CodeStep`: conditions on a curve and the dead points of a word are Borel

`dead t w` is a countable union of closed pieces between two rational points, and of the marks at which the word is `≤ -2` (`mem_dead`).
So "the curve misses `dead t w`", "it ends in `dead t w`" and "it meets `dead t w` at its end only" are Borel conditions on curve and word. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sgc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Sdg
open IGBlueprint.Lib.N7_3Fin (realPt_inj cum_list measurable_cum measurable_atSide measurableSet_forall_mem)

attribute [-instance] curveTopology
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-! ### Curves, points and closed sets -/

/-- Countably many closed sets which separate points from closed sets. -/
theorem exists_balls : ∃ B : ℕ → Set Sph, (∀ n, IsClosed (B n)) ∧ ∀ K, IsClosed K → ∀ p ∉ K, ∃ n, p ∈ B n ∧ Disjoint (B n) K := by
  obtain ⟨b, hb, -, hB⟩ := TopologicalSpace.exists_countable_basis Sph
  obtain ⟨u₀, hu₀, -, -⟩ := hB.exists_subset_of_mem_open (mem_univ (pt 0)) isOpen_univ
  obtain ⟨e, he⟩ := hb.exists_eq_range ⟨u₀, hu₀⟩
  refine ⟨fun n => closure (e n), fun n => isClosed_closure, fun K hK p hp => ?_⟩
  obtain ⟨C, hC, hCc, hCK⟩ := exists_mem_nhds_isClosed_subset (hK.isOpen_compl.mem_nhds hp)
  obtain ⟨u, hu, hpu, huC⟩ := hB.mem_nhds_iff.1 hC
  obtain ⟨n, rfl⟩ : u ∈ range e := he ▸ hu
  exact ⟨n, subset_closure hpu, disjoint_left.2 fun x hx hxK => hCK (closure_minimal huC hCc hx) hxK⟩

/-- A point on a curve, both variable. -/
theorem meas_mem : MeasurableSet {x : Curve × Sph | x.2 ∈ x.1.trace} := by
  obtain ⟨B, hB, hs⟩ := exists_balls
  have e : {x : Curve × Sph | x.2 ∈ x.1.trace}ᶜ = ⋃ n, {x | x.2 ∈ B n} ∩ {x | Disjoint x.1.trace (B n)} := by
    ext ⟨c, p⟩
    simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    constructor
    · intro h
      obtain ⟨n, h1, h2⟩ := hs _ (N9_8.isClosed_trace c) p h
      exact ⟨n, h1, h2.symm⟩
    · rintro ⟨n, h1, h2⟩ h; exact disjoint_left.1 h2 h h1
  rw [← MeasurableSet.compl_iff, e]
  exact MeasurableSet.iUnion fun n => (measurable_snd (hB n).measurableSet).inter (measurable_fst (N19_1Rep.meas_miss (hB n)))

/-- The curves which meet a closed set at the end only. -/
theorem meas_only {K : Set Sph} (hK : IsClosed K) : MeasurableSet {c : Curve | c.trace ∩ K ⊆ {c.finish}} := by
  obtain ⟨B, hB, hs⟩ := exists_balls
  have e : {c : Curve | c.trace ∩ K ⊆ {c.finish}} = ⋂ n, {c | c.finish ∈ B n} ∪ {c | Disjoint c.trace (K ∩ B n)} := by
    ext c
    simp only [mem_ofPred_eq, mem_iInter, mem_union]
    constructor
    · intro h n
      by_cases hn : c.finish ∈ B n
      · exact Or.inl hn
      · exact Or.inr (disjoint_left.2 fun x hx hx' => hn (h ⟨hx, hx'.1⟩ ▸ hx'.2))
    · rintro h x ⟨hx, hxK⟩
      by_contra hne
      obtain ⟨n, h1, h2⟩ := hs {c.finish} isClosed_singleton x hne
      rcases h n with h3 | h3
      · exact disjoint_left.1 h2 h3 rfl
      · exact disjoint_left.1 h3 hx ⟨hxK, h1⟩
  rw [e]
  exact MeasurableSet.iInter fun n => (N1_1.measurable_finish (hB n).measurableSet).union (N19_1Rep.meas_miss (hK.inter (hB n)))

/-! ### The dead points -/

/-- A closed piece of the ray. -/
def seg (t : Side) (p q : ℝ) : Set Sph := (fun r : ℝ => realPt (t.sign * r)) '' Icc p q

theorem closed_seg (t : Side) (p q : ℝ) : IsClosed (seg t p q) :=
  (isCompact_Icc.image (N4_5ZE.continuous_realPt.comp (continuous_const.mul continuous_id))).isClosed

/-- Between `p` and `q` there is no mark, and the word is `≤ -2` there. -/
def Low (t : Side) (w : Word) (p q : ℚ) : Prop := (0 : ℝ) < p ∧ w.cum t q ≤ -2 ∧ ∀ m ∈ w.atSide t, |m.1| < p ∨ (q : ℝ) < |m.1|

/-- At the mark `m` the word is `≤ -2`. -/
def LowM (t : Side) (w : Word) (m : ℝ × ℝ) : Prop := 0 < |m.1| ∧ w.cum t |m.1| ≤ -2

theorem cum_low {t : Side} {w : Word} {p q r : ℝ} (h : ∀ m ∈ w.atSide t, |m.1| < p ∨ q < |m.1|) (h1 : p ≤ r) (h2 : r ≤ q) :
    w.cum t r = w.cum t q := by
  rw [cum_list, cum_list]
  refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
  rcases h m hm with h3 | h3
  · rw [ite_eq_left (h3.le.trans h1), ite_eq_left (h3.le.trans (h1.trans h2))]
  · rw [ite_eq_right (not_le.2 (h2.trans_lt h3)), ite_eq_right (not_le.2 h3)]

/-- **The dead points** are countably many closed pieces and marks. -/
theorem mem_dead {t : Side} {w : Word} {x : Sph} : x ∈ dead t w ↔
    (∃ p q : ℚ, Low t w p q ∧ x ∈ seg t p q) ∨ ∃ m ∈ w.atSide t, LowM t w m ∧ x = realPt (t.sign * |m.1|) := by
  constructor
  · rintro ⟨r, hr, hc, rfl⟩
    by_cases hm : ∃ m ∈ w.atSide t, |m.1| = r
    · obtain ⟨m, hm, rfl⟩ := hm
      exact Or.inr ⟨m, hm, ⟨hr, hc⟩, rfl⟩
    · push Not at hm
      have h1 : ∀ᶠ y in 𝓝 r, ∀ m ∈ (w.atSide t).toFinset, |m.1| ≠ y :=
        (Filter.eventually_all_finset _).2 fun m hm' => (isOpen_ne.eventually_mem (hm m (List.mem_toFinset.1 hm')).symm).mono fun _ h => Ne.symm h
      obtain ⟨a, b, hab, hI⟩ := mem_nhds_iff_exists_Ioo_subset.1 (h1.and (Ioi_mem_nhds hr))
      obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn hab.1
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hab.2
      have hL : ∀ m ∈ w.atSide t, |m.1| < p ∨ (q : ℝ) < |m.1| := fun m hm' => by
        by_contra hn
        push Not at hn
        exact (hI ⟨hp1.trans_le hn.1, hn.2.trans_lt hq2⟩).1 m (List.mem_toFinset.2 hm') rfl
      exact Or.inl ⟨p, q, ⟨(hI ⟨hp1, hp2.trans hab.2⟩).2, by rw [← cum_low hL hp2.le hq1.le]; exact hc, hL⟩, r, ⟨hp2.le, hq1.le⟩, rfl⟩
  · rintro (⟨p, q, ⟨h1, h2, h3⟩, r, ⟨h4, h5⟩, rfl⟩ | ⟨m, -, ⟨h1, h2⟩, rfl⟩)
    · exact ⟨r, h1.trans_le h4, by rw [cum_low h3 h4 h5]; exact h2, rfl⟩
    · exact ⟨_, h1, h2, rfl⟩

/-! ### Borel conditions -/

theorem meas_pos : Measurable fun x : Word × (ℝ × ℝ) => |x.2.1| := by fun_prop

theorem meas_low (t : Side) (p q : ℚ) : MeasurableSet {w : Word | Low t w p q} := by
  refine (MeasurableSet.const _).inter (((measurableSet_le ((measurable_cum t).comp (measurable_id.prodMk measurable_const)) measurable_const)).inter ?_)
  exact measurableSet_forall_mem (measurable_atSide t) (P := {x : Word × (ℝ × ℝ) | |x.2.1| < p ∨ (q : ℝ) < |x.2.1|})
    ((measurableSet_lt meas_pos measurable_const).union (measurableSet_lt measurable_const meas_pos))

theorem meas_lowM (t : Side) : MeasurableSet {x : Word × (ℝ × ℝ) | LowM t x.1 x.2} :=
  (measurableSet_lt measurable_const meas_pos).inter (measurableSet_le ((measurable_cum t).comp (measurable_fst.prodMk meas_pos)) measurable_const)

theorem meas_mark (t : Side) : Measurable fun m : ℝ × ℝ => realPt (t.sign * |m.1|) :=
  N4_5ZE.continuous_realPt.measurable.comp (by fun_prop)

/-- A condition on all pieces and all marks. -/
theorem meas_all_dead (t : Side) {P : Set Sph → Set Curve} {Q : Set (Curve × Sph)} (hP : ∀ p q : ℚ, MeasurableSet (P (seg t p q)))
    (hQ : MeasurableSet Q) : MeasurableSet {x : Curve × Word | (∀ p q : ℚ, Low t x.2 p q → x.1 ∈ P (seg t p q)) ∧
      ∀ m ∈ x.2.atSide t, LowM t x.2 m → (x.1, realPt (t.sign * |m.1|)) ∈ Q} := by
  refine MeasurableSet.inter ?_ ?_
  · have e : {x : Curve × Word | ∀ p q : ℚ, Low t x.2 p q → x.1 ∈ P (seg t p q)} = ⋂ (p : ℚ) (q : ℚ), {x | Low t x.2 p q → x.1 ∈ P (seg t p q)} := by
      ext x; simp only [mem_ofPred_eq, mem_iInter]
    refine (congrArg MeasurableSet e).mpr ?_
    exact MeasurableSet.iInter fun p => MeasurableSet.iInter fun q => MeasurableSet.imp (measurable_snd (meas_low t p q)) (measurable_fst (hP p q))
  · exact measurableSet_forall_mem ((measurable_atSide t).comp measurable_snd)
      (P := {y : (Curve × Word) × (ℝ × ℝ) | LowM t y.1.2 y.2 → (y.1.1, realPt (t.sign * |y.2.1|)) ∈ Q})
      (MeasurableSet.imp ((measurable_fst.snd.prodMk measurable_snd) (meas_lowM t)) ((measurable_fst.fst.prodMk ((meas_mark t).comp measurable_snd)) hQ))

/-- The curve misses the dead points. -/
theorem meas_live (t : Side) : MeasurableSet {x : Curve × Word | Disjoint x.1.trace (dead t x.2)} := by
  convert meas_all_dead t (P := fun K => {c | Disjoint c.trace K}) (fun p q => N19_1Rep.meas_miss (closed_seg t p q)) meas_mem.compl using 1
  ext ⟨c, w⟩
  constructor
  · exact fun h => ⟨fun p q hL => disjoint_left.2 fun x hx hs => disjoint_left.1 h hx (mem_dead.2 (Or.inl ⟨p, q, hL, hs⟩)),
      fun m hm hL hx => disjoint_left.1 h hx (mem_dead.2 (Or.inr ⟨m, hm, hL, rfl⟩))⟩
  · rintro ⟨h1, h2⟩
    refine disjoint_left.2 fun x hx hd => ?_
    rcases mem_dead.1 hd with ⟨p, q, hL, hs⟩ | ⟨m, hm, hL, rfl⟩
    · exact disjoint_left.1 (h1 p q hL) hx hs
    · exact h2 m hm hL hx

/-- The curve meets the dead points at its end only. -/
theorem meas_first (t : Side) : MeasurableSet {x : Curve × Word | x.1.trace ∩ dead t x.2 ⊆ {x.1.finish}} := by
  convert meas_all_dead t (P := fun K => {c | c.trace ∩ K ⊆ {c.finish}}) (fun p q => meas_only (closed_seg t p q))
    (MeasurableSet.imp meas_mem (measurableSet_eq_fun measurable_snd (N1_1.measurable_finish.comp measurable_fst))) using 1
  ext ⟨c, w⟩
  constructor
  · exact fun h => ⟨fun p q hL x hx => h ⟨hx.1, mem_dead.2 (Or.inl ⟨p, q, hL, hx.2⟩)⟩, fun m hm hL hx => h ⟨hx, mem_dead.2 (Or.inr ⟨m, hm, hL, rfl⟩)⟩⟩
  · rintro ⟨h1, h2⟩ x ⟨hx, hd⟩
    rcases mem_dead.1 hd with ⟨p, q, hL, hs⟩ | ⟨m, hm, hL, rfl⟩
    · exact h1 p q hL ⟨hx, hs⟩
    · exact h2 m hm hL hx

/-- The curve ends in a dead point. -/
theorem meas_end (t : Side) : MeasurableSet {x : Curve × Word | x.1.finish ∈ dead t x.2} := by
  rw [← MeasurableSet.compl_iff]
  convert meas_all_dead t (P := fun K => {c | c.finish ∉ K}) (fun p q => (N1_1.measurable_finish (closed_seg t p q).measurableSet).compl)
    (measurableSet_eq_fun measurable_snd (N1_1.measurable_finish.comp measurable_fst)).compl using 1
  ext ⟨c, w⟩
  constructor
  · exact fun h => ⟨fun p q hL hx => h (mem_dead.2 (Or.inl ⟨p, q, hL, hx⟩)), fun m hm hL hx => h (mem_dead.2 (Or.inr ⟨m, hm, hL, hx.symm⟩))⟩
  · rintro ⟨h1, h2⟩ hd
    rcases mem_dead.1 hd with ⟨p, q, hL, hs⟩ | ⟨m, hm, hL, hx⟩
    · exact h1 p q hL hs
    · exact h2 m hm hL hx.symm

end IGBlueprint.Lib.N11_4Sgc
