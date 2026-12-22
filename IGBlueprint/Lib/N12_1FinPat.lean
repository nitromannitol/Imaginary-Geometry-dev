import IGBlueprint.Lib.N12_1FinGw
import IGBlueprint.S06

/-!
# Node 12.1: changing the wall far from the path

`Rel01`: two walls whose chords have the same null sets among the curves that avoid a set. By the
first clause of node 6.1 for one small box, the walls `md v y` and `md v y'` are related if `y` and `y'`
are close (`rel_near`); so all are, since the parameter runs over an interval (`rel_all`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_1Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin (valid_iff val_eq)

/-- Chords which avoid `K`. -/
def Rel01 (k : ℝ) (s : Side) (l : Marks) (K : Set Sph) (u u' : Wall) : Prop :=
  ∀ G : Set Curve, MeasurableSet G →
    (chordal k (gw s l u) (G ∩ {c | Disjoint c.trace K}) = 0 ↔
      chordal k (gw s l u') (G ∩ {c | Disjoint c.trace K}) = 0)

theorem rel_symm {k : ℝ} {s : Side} {l : Marks} {K : Set Sph} {u u' : Wall} (h : Rel01 k s l K u u') :
    Rel01 k s l K u' u := fun G hG => (h G hG).symm

theorem rel_trans {k : ℝ} {s : Side} {l : Marks} {K : Set Sph} {u u' u'' : Wall} (h : Rel01 k s l K u u')
    (h' : Rel01 k s l K u' u'') : Rel01 k s l K u u'' := fun G hG => (h G hG).trans (h' G hG)

variable {k : ℝ} {s : Side} {l : Marks}

theorem chordal_val (hk : 0 < k) (hl : Opp k s l) {u u' : Wall} (hu : u.valid) (hu' : u'.valid)
    (h : ∀ x, 0 ≤ x → u.val x = u'.val x) :
    chordal k (gw s l u) = chordal k (gw s l u') := by
  refine N14_1.chordal_eq_of_cum hk (gw_ordered hl hu) (gw_ordered hl hu') fun σ r hr => ?_
  obtain ⟨h1, h2⟩ := gw_cum s l hu hr
  obtain ⟨h3, h4⟩ := gw_cum s l hu' hr
  rcases side_cases s σ with rfl | rfl
  · rw [h1, h3, h r hr]
  · rw [h2, h4]

theorem md_zero {v : Wall} (hv : v.valid) (hb : 0 < v.bottom) {y : ℝ} (hy : 0 < y) :
    (md v y).bottom = v.bottom := by
  obtain ⟨h1, -, h3⟩ := md_spec hv hy
  rw [← N8_1Fin.val_zero h1, h3 0 le_rfl]
  unfold mdv
  rw [ite_eq_left hy, N8_1Fin.val_zero hv, lift2_eq hb]

/-- The bad part of a wall. -/
def bad (v : Wall) : Set ℝ := closure {x | 0 ≤ x ∧ v.val x ≤ 0}

theorem mem_bad {v : Wall} {x : ℝ} (h0 : 0 ≤ x) (h : v.val x ≤ 0) : x ∈ bad v := subset_closure ⟨h0, h⟩

/-- A single box. -/
def box1 (x r : ℝ) : Boxes := ⟨1, fun _ => x, fun _ => r⟩

theorem box1_union (x r : ℝ) : (box1 x r).union = pt '' ({z : ℂ | 0 ≤ z.im} ∩ closedBall (x : ℂ) r) := by
  ext p
  constructor
  · rintro ⟨h1, h2, i, h3⟩
    obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h2
    exact ⟨z, ⟨N1_1.mem_closure_half h1, mem_closedBall_iff_norm.2 h3⟩, rfl⟩
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    exact ⟨N14_1.mem_closure_half_of_im h1, OnePoint.coe_ne_infty _, (0 : Fin 1),
      mem_closedBall_iff_norm.1 h2⟩

theorem box1_closed (x r : ℝ) : IsClosed (box1 x r).union := by
  rw [box1_union]
  exact (((isCompact_closedBall _ _).inter_left (isClosed_le continuous_const
    Complex.continuous_im)).image OnePoint.continuous_coe).isClosed

theorem through_eq_self {c : Curve} {U : Set Sph} (h : Disjoint c.trace U) : c.through U = c := by
  have hall : ∀ t : unitInterval, c.rep t ∉ U := fun t ht =>
    disjoint_left.1 h (N17_2Chart.rep_mem_trace c t) ht
  show c.part 0 (c.firstTime U) = c
  rw [N2_9.firstTime_eq_one hall, N1_1.part_zero_one]

/-- A curve cut at a closed set which it visits still visits it. -/
theorem through_hits {c : Curve} {U : Set Sph} (hU : IsClosed U) (h : ¬ Disjoint c.trace U) :
    ¬ Disjoint (c.through U).trace U := by
  obtain ⟨p, ⟨t, ht, rfl⟩, hp⟩ := not_disjoint_iff.1 h
  have h1 := N15_3G1Cut.firstTime_mem c U
  refine not_disjoint_iff.2 ⟨c.run (c.firstTime U), ?_, ?_⟩
  · rw [N6_3Fin.trace_through]
    exact ⟨_, ⟨h1.1, le_rfl⟩, rfl⟩
  · have h2 := N15_4Fin.rep_ft hU (c := c) ⟨⟨t, ht⟩, by rw [← N1_2.run_eq_rep]; exact hp⟩
    rw [← N1_2.run_eq_rep] at h2
    exact h2

/-- **One small box.** -/
theorem rel_box (hk : ordinary k) (hl : Opp k s l) {u u' : Wall} (hu : u.valid) (hu' : u'.valid) (hb : 0 < u.bottom)
    (hb' : u'.bottom = u.bottom) {y r : ℝ} (hr : 0 < r) (hry : r < y)
    (hm : ∀ m ∈ u.steps, |m.1 - y| ≤ r → |m.1 - y| ≤ 1 / 4 * r)
    (hm' : ∀ m ∈ u'.steps, |m.1 - y| ≤ r → |m.1 - y| ≤ 1 / 4 * r)
    (hv : ∀ x, 0 ≤ x → r < |x - y| → u.val x = u'.val x) {K : Set Sph} (hKc : IsCompact K)
    (hK : (box1 (s.sign * y) r).union ⊆ K) : Rel01 k s l K u u' := by
  have hy : 0 < y := hr.trans hry
  have hsub : ∀ a b : ℝ, |s.sign * a - s.sign * b| = |a - b| := fun a b => by
    rw [← mul_sub, sgn_abs]
  have hconf : ∀ {u : Wall}, u.valid → (∀ m ∈ u.steps, |m.1 - y| ≤ r → |m.1 - y| ≤ 1 / 4 * r) →
      (box1 (s.sign * y) r).confined (gw s l u) (1 / 4) := by
    intro u hu hm x hx i hi
    change |x - s.sign * y| ≤ r at hi
    show |x - s.sign * y| ≤ 1 / 4 * r
    rcases gw_marks hl hx with ⟨m, hm1, rfl⟩ | h0
    · rw [hsub] at hi ⊢
      exact hm m hm1 hi
    · exfalso
      have h1 : s.sign * (x - s.sign * y) = s.sign * x - y := by
        rcases sgn s with h | h <;> rw [h] <;> ring
      rw [← sgn_abs s, h1, abs_of_nonpos (by linarith)] at hi
      linarith
  have hc : (box1 (s.sign * y) r).comparison (gw s l u) (gw s l u') (1 / 4) := by
    refine ⟨⟨fun i => ⟨hr, ?_⟩, fun i j hij => absurd (Subsingleton.elim (α := Fin 1) i j) hij⟩, by norm_num, le_rfl,
      (gw_ready hk hl hu).2 hb, (gw_ready hk hl hu').2 (hb' ▸ hb), hconf hu hm, hconf hu' hm', ?_, ?_⟩
    · show r < |s.sign * y|
      rw [sgn_abs, abs_of_pos hy]; exact hry
    · intro σ
      obtain ⟨h1, h2⟩ := gw_cum s l hu (le_refl (0 : ℝ))
      obtain ⟨h3, h4⟩ := gw_cum s l hu' (le_refl (0 : ℝ))
      rcases side_cases s σ with rfl | rfl
      · rw [h1, h3, N8_1Fin.val_zero hu, N8_1Fin.val_zero hu', hb']
      · rw [h2, h4]
    · intro σ x hx hxU
      obtain ⟨h1, h2⟩ := gw_cum s l hu (abs_nonneg x)
      obtain ⟨h3, h4⟩ := gw_cum s l hu' (abs_nonneg x)
      rcases side_cases s σ with rfl | rfl
      · rw [h1, h3, hv _ (abs_nonneg x)]
        by_contra h5
        rw [not_lt] at h5
        refine hxU ?_
        rw [box1_union]
        refine ⟨x, ⟨by simp, ?_⟩, rfl⟩
        rw [mem_closedBall_iff_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have h6 : x = σ.sign * |x| := by
          rw [N8_1Fin.abs_of_ray hx, ← mul_assoc]
          rcases sgn σ with h | h <;> rw [h] <;> ring
        rw [h6, hsub]
        exact h5
      · rw [h2, h4]
  have hE := (n6_1 k hk.1).1 _ _ _ _ hc
  have hUc := box1_closed (s.sign * y) r
  have hth : Measurable fun c : Curve => c.through (box1 (s.sign * y) r).union :=
    N37_3.measurable_through hUc
  intro G hG
  have hGm : MeasurableSet (G ∩ {c : Curve | Disjoint c.trace K}) :=
    hG.inter (N4_1.measurableSet_disjoint_trace hKc)
  have hpre : (fun c : Curve => c.through (box1 (s.sign * y) r).union) ⁻¹'
      (G ∩ {c : Curve | Disjoint c.trace K}) = G ∩ {c : Curve | Disjoint c.trace K} := by
    ext c
    constructor
    · intro hc
      obtain ⟨h1, h2⟩ : c.through (box1 (s.sign * y) r).union ∈ G ∧
        Disjoint (c.through (box1 (s.sign * y) r).union).trace K := hc
      have h3 : Disjoint c.trace (box1 (s.sign * y) r).union := by
        by_contra h4
        exact through_hits hUc h4 (Disjoint.mono_right hK h2)
      rw [through_eq_self h3] at h1 h2
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      have h3 : Disjoint c.trace (box1 (s.sign * y) r).union := Disjoint.mono_right hK h2
      show c.through (box1 (s.sign * y) r).union ∈ G ∩ {c : Curve | Disjoint c.trace K}
      rw [through_eq_self h3]
      exact ⟨h1, h2⟩
  have e : ∀ w : Word, (box1 (s.sign * y) r).stopped k w (G ∩ {c : Curve | Disjoint c.trace K}) =
      chordal k w (G ∩ {c : Curve | Disjoint c.trace K}) := fun w => by
    show (chordal k w).map _ _ = _
    rw [Measure.map_apply hth hGm, hpre]
  rw [← e, ← e]
  exact ⟨fun h => hE.2 h, fun h => hE.1 h⟩

/-- The closed neighbourhood of the bad part, on the shore `s`. -/
def Kb (s : Side) (v : Wall) (ε : ℝ) : Set Sph :=
  pt '' ({z : ℂ | 0 ≤ z.im} ∩ cthickening ε ((fun x : ℝ => ((s.sign * x : ℝ) : ℂ)) '' bad v))

theorem Kb_compact {v : Wall} (h : IsCompact (bad v)) (ε : ℝ) : IsCompact (Kb s v ε) := by
  have h1 : IsCompact ((fun x : ℝ => ((s.sign * x : ℝ) : ℂ)) '' bad v) :=
    h.image (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))
  exact (h1.cthickening.inter_left (isClosed_le continuous_const Complex.continuous_im)).image
    OnePoint.continuous_coe

/-- **Close parameters are related.** -/
theorem rel_near (hk : ordinary k) (hl : Opp k s l) {v : Wall} (hv : v.valid) (hb : 0 < v.bottom) (hD : IsCompact (bad v))
    {ε : ℝ} (hε : 0 < ε) {y : ℝ} (hy : 0 < y) :
    ∀ᶠ y' in 𝓝 y, Rel01 k s l (Kb s v ε) (md v y) (md v y') := by
  obtain ⟨a1, a2, a3⟩ := md_spec hv hy
  by_cases hyD : y ∈ bad v
  · -- the finitely many other marks
    have hfin : {m | m ∈ v.steps ∧ m.1 ≠ y}.Finite := (List.finite_toSet v.steps).subset fun m hm => hm.1
    obtain ⟨r, hr, hr1, hr2, hr3⟩ : ∃ r, 0 < r ∧ r ≤ ε ∧ r < y ∧ ∀ m ∈ v.steps, m.1 ≠ y → r < |m.1 - y| := by
      have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ m ∈ {m | m ∈ v.steps ∧ m.1 ≠ y}, r < |m.1 - y| := by
        rw [hfin.eventually_all]
        intro m hm
        exact nhdsWithin_le_nhds (gt_mem_nhds (abs_pos.2 (sub_ne_zero.2 hm.2)))
      have hlt : ∀ {a : ℝ}, 0 < a → ∀ᶠ r in 𝓝[>] (0 : ℝ), r < a := fun ha =>
        nhdsWithin_le_nhds (gt_mem_nhds ha)
      obtain ⟨r, h2, h3, h4, h5⟩ := (h1.and ((hlt hε).and
        ((hlt hy).and self_mem_nhdsWithin))).exists
      exact ⟨r, h5, le_of_lt h3, h4, fun m hm hne => h2 m ⟨hm, hne⟩⟩
    have h4 : 0 < min (r / 4) y := by positivity
    filter_upwards [Metric.ball_mem_nhds y h4] with y' hy'
    rw [Metric.mem_ball, Real.dist_eq, lt_min_iff] at hy'
    have hy0 : 0 < y' := by linarith [(abs_lt.1 hy'.2).1]
    obtain ⟨b1, b2, b3⟩ := md_spec hv hy0
    have hold : ∀ m ∈ v.steps, |m.1 - y| ≤ r → |m.1 - y| ≤ 1 / 4 * r := fun m hm h5 => by
      by_cases h6 : m.1 = y
      · rw [h6, sub_self, abs_zero]; positivity
      · linarith [hr3 m hm h6]
    refine rel_box (y := y) (r := r) hk hl a1 b1 (by rw [md_zero hv hb hy]; exact hb)
      (by rw [md_zero hv hb hy, md_zero hv hb hy0]) hr hr2 ?_ ?_ ?_ (Kb_compact hD ε) ?_
    · intro m hm h5
      rcases a2 m hm with h | ⟨m', hm', h⟩
      · rw [h, sub_self, abs_zero]; positivity
      · rw [← h] at h5 ⊢; exact hold m' hm' h5
    · intro m hm h5
      rcases b2 m hm with h | ⟨m', hm', h⟩
      · rw [h]; linarith [hy'.1]
      · rw [← h] at h5 ⊢; exact hold m' hm' h5
    · intro x hx h5
      rw [a3 x hx, b3 x hx]
      unfold mdv
      refine if_congr ?_ rfl rfl
      have h6 := abs_lt.1 hy'.1
      rcases lt_abs.1 h5 with h7 | h7
      · exact iff_of_false (by linarith) (by linarith [h6.1, h6.2])
      · exact iff_of_true (by linarith) (by linarith [h6.1, h6.2])
    · rw [box1_union]
      refine image_mono (inter_subset_inter_right _ fun z hz => ?_)
      refine mem_cthickening_of_dist_le z _ ε _ ⟨y, hyD, rfl⟩ ?_
      exact (mem_closedBall.1 hz).trans hr1
  · have h1 : (bad v)ᶜ ∈ 𝓝 y := isClosed_closure.isOpen_compl.mem_nhds hyD
    obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhds_iff.1 h1
    filter_upwards [Metric.ball_mem_nhds y hδ, lt_mem_nhds hy] with y' hy' hy0
    obtain ⟨b1, b2, b3⟩ := md_spec hv hy0
    have h3 : chordal k (gw s l (md v y)) = chordal k (gw s l (md v y')) := by
      refine chordal_val hk.1 hl a1 b1 fun x hx => ?_
      rw [a3 x hx, b3 x hx]
      unfold mdv
      have h4 : ∀ x, 0 ≤ x → x ∈ ball y δ → lift2 (v.val x) = v.val x := fun x hx h4 =>
        lift2_eq (not_le.1 fun h5 => h2 h4 (mem_bad hx h5))
      rw [Metric.mem_ball, Real.dist_eq] at hy'
      have h5 := abs_lt.1 hy'
      split_ifs with h6 h7 h7
      · rfl
      · refine h4 x hx ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [not_lt.1 h7]
      · refine (h4 x hx ?_).symm
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [not_lt.1 h6]
      · rfl
    intro G _
    rw [h3]

theorem rel_all (hk : ordinary k) (hl : Opp k s l) {v : Wall} (hv : v.valid) (hb : 0 < v.bottom) (hD : IsCompact (bad v))
    {ε : ℝ} (hε : 0 < ε) {y y' : ℝ} (hy : 0 < y) (hy' : 0 < y') :
    Rel01 k s l (Kb s v ε) (md v y) (md v y') := by
  refine (isPreconnected_Ioi (a := (0 : ℝ))).induction₂ (fun a b => Rel01 k s l (Kb s v ε) (md v a) (md v b))
    (fun x hx => (rel_near hk hl hv hb hD hε hx).filter_mono nhdsWithin_le_nhds) ?_ ?_ hy hy'
  · intro x y z _ _ _ h1 h2; exact rel_trans h1 h2
  · intro x y _ _ h; exact rel_symm h

end IGBlueprint.Lib.N12_1Fin
