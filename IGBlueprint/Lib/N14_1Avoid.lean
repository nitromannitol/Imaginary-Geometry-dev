import IGBlueprint.Lib.N5_1Full
import IGBlueprint.Lib.N14_1Pair
import IGBlueprint.Lib.N5_2S

/-!
# Node 14.1: each marginal path misses the opposite ray away from the marks

IG.tex 6737-6740: the right reading of the left path is `r + 2 > 0 ≥ κ/2 - 2`, so the left path
does not touch the right ray, and symmetrically. Node 5.1 gives avoidance on each open interval of
constant reading; a countable family of rational intervals covers the ray minus the marks.

* `atom_ne`, `eventually_cum_abs`: off the marks the reading is locally constant;
* `ae_avoid`: if a ready word reads at least `avoid k` along a whole side, its chord a.s. misses that
  side away from the marks;
* `ae_avoid_left_path`, `ae_avoid_right_path`: the two marginal words of 14.1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N14_1

open IGBlueprint

theorem mem_marks_left (w : Word) (i : Fin w.left.length) : w.xL i ∈ w.marks :=
  Set.mem_insert_of_mem _ (Or.inl ⟨i, rfl⟩)

theorem mem_marks_right (w : Word) (i : Fin w.right.length) : w.xR i ∈ w.marks :=
  Set.mem_insert_of_mem _ (Or.inr ⟨i, rfl⟩)

/-- Off the marks, no atom of the side has the same distance to `0` as `x`. -/
theorem atom_ne {w : Word} (hw : w.ordered) (s : Side) {x : ℝ} (hx : x ∈ s.ray)
    (hxm : x ∉ w.marks) (i : Fin (w.atSide s).length) : |((w.atSide s).get i).1| ≠ |x| := by
  cases s
  · have h1 : w.xL i ≤ 0 := hw.2.1 i
    have hx' : x < 0 := by
      have : 0 < -1 * x := hx
      linarith
    intro h
    apply hxm
    have e : w.xL i = x := by
      change |w.xL i| = |x| at h
      rw [abs_of_nonpos h1, abs_of_neg hx'] at h
      linarith
    rw [← e]
    exact mem_marks_left w i
  · have h1 : 0 ≤ w.xR i := hw.2.2.2 i
    have hx' : 0 < x := by
      have : 0 < 1 * x := hx
      linarith
    intro h
    apply hxm
    have e : w.xR i = x := by
      change |w.xR i| = |x| at h
      rw [abs_of_nonneg h1, abs_of_pos hx'] at h
      exact h
    rw [← e]
    exact mem_marks_right w i

/-- Off the marks the reading is locally constant. -/
theorem eventually_cum_abs {w : Word} (hw : w.ordered) (s : Side) {x : ℝ} (hx : x ∈ s.ray)
    (hxm : x ∉ w.marks) : ∀ᶠ y in 𝓝 x, w.cum s |y| = w.cum s |x| := by
  have h : ∀ i : Fin (w.atSide s).length, ∀ᶠ y in 𝓝 x,
      (|((w.atSide s).get i).1| ≤ |y| ↔ |((w.atSide s).get i).1| ≤ |x|) := by
    intro i
    rcases lt_or_gt_of_ne (atom_ne hw s hx hxm i) with hl | hl
    · have : ∀ᶠ y in 𝓝 x, |((w.atSide s).get i).1| < |y| :=
        (continuous_abs.tendsto x).eventually (lt_mem_nhds hl)
      filter_upwards [this] with y hy
      exact ⟨fun _ => hl.le, fun _ => hy.le⟩
    · have : ∀ᶠ y in 𝓝 x, |y| < |((w.atSide s).get i).1| :=
        (continuous_abs.tendsto x).eventually (gt_mem_nhds hl)
      filter_upwards [this] with y hy
      exact ⟨fun h => absurd h (not_le.2 hy), fun h => absurd h (not_le.2 hl)⟩
  filter_upwards [Filter.eventually_all.2 h] with y hy
  simp only [Word.cum]
  exact Finset.sum_congr rfl fun i _ => if_congr (hy i) rfl rfl

theorem isOpen_ray (s : Side) : IsOpen s.ray :=
  isOpen_lt continuous_const (continuous_const.mul continuous_id)

/-- **Avoidance of a side away from the marks** (node 5.1 on rational intervals). -/
theorem ae_avoid {k : ℝ} (hk : ordinary k) {v : Word} (hv : v.ready) (s : Side)
    (hpos : ∀ r, 0 ≤ r → avoid k ≤ v.cum s r) :
    ∀ᵐ c ∂chordal k v, Disjoint c.realTrace (s.ray \ v.marks) := by
  have hq : ∀ pq : ℚ × ℚ, ∀ᵐ c ∂chordal k v,
      (∃ r, OpenReading v s (Ioo (pq.1 : ℝ) pq.2) r) →
        Disjoint c.realTrace (Ioo (pq.1 : ℝ) pq.2) := by
    intro pq
    by_cases h : ∃ r, OpenReading v s (Ioo (pq.1 : ℝ) pq.2) r
    · obtain ⟨r, hr⟩ := h
      have hr' : avoid k ≤ r := by
        obtain ⟨y, hy⟩ := hr.2.1.nonempty
        rw [← hr.2.2.2 y hy]
        exact hpos _ (abs_nonneg _)
      filter_upwards [IGBlueprint.Lib.N5_1Full.n5_1_full k v s _ r hk hv hr hr'] with c hc _ using hc
    · exact Filter.Eventually.of_forall fun c hc => absurd hc h
  filter_upwards [ae_all_iff.2 hq] with c hc
  rw [Set.disjoint_left]
  rintro x hxc ⟨hxs, hxm⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    ((eventually_cum_abs hv.1 s hxs hxm).and ((isOpen_ray s).mem_nhds hxs))
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show x - ε < x by linarith)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < x + ε by linarith)
  have hsub : ∀ y ∈ Ioo (p : ℝ) q, dist y x < ε := fun y hy => by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2]
  have hOR : OpenReading v s (Ioo ((p, q).1 : ℝ) (p, q).2) (v.cum s |x|) :=
    ⟨isOpen_Ioo, isConnected_Ioo (show (p : ℝ) < q by linarith),
      fun y hy => (hball (hsub y hy)).2, fun y hy => (hball (hsub y hy)).1⟩
  exact Set.disjoint_left.1 (hc (p, q) ⟨_, hOR⟩) hxc ⟨hp2, hq1⟩

theorem avoid_nonpos {k : ℝ} (hk : ordinary k) : avoid k ≤ 0 := by
  unfold avoid
  linarith [hk.2]

/-- **The left path misses the right ray away from the marks.** -/
theorem ae_avoid_left_path {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) :
    ∀ᵐ c ∂chordal k (w.more 0 2), Disjoint c.realTrace (Side.right.ray \ (w.more 0 2).marks) := by
  refine ae_avoid hk (N5_2.ready_of_legal (legal_more' hw le_rfl zero_le_two)) .right
    fun r hr => ?_
  rw [cum_more' w 0 2 .right hr]
  have := hw.2 .right r hr
  show avoid k ≤ 2 + w.cum .right r
  linarith [avoid_nonpos hk]

/-- **The right path misses the left ray away from the marks.** -/
theorem ae_avoid_right_path {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) :
    ∀ᵐ c ∂chordal k (w.more 2 0), Disjoint c.realTrace (Side.left.ray \ (w.more 2 0).marks) := by
  refine ae_avoid hk (N5_2.ready_of_legal (legal_more' hw zero_le_two le_rfl)) .left
    fun r hr => ?_
  rw [cum_more' w 2 0 .left hr]
  have := hw.2 .left r hr
  show avoid k ≤ 2 + w.cum .left r
  linarith [avoid_nonpos hk]

end IGBlueprint.Lib.N14_1
