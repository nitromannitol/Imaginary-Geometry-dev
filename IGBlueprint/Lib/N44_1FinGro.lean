import IGBlueprint.Lib.N44_1FinDefs
import IGBlueprint.Lib.N33_1FinDetFair
import IGBlueprint.Lib.N5_3FinDisk
import IGBlueprint.Lib.N17_2Far

/-!
# Node 44.1: every interval of time covers a positive area

`Visit`: the visits of a dense list of seeds are single and dense in time. `growStep`: **the step `GrowStep`**. A double point in the
half-plane is visited before and after some seed `i`, so it is in the frontier of the past at `i`, that is on an arm. An interval of
time contains the visits of two seeds `i`, `j` in this order, and it covers the open set `opening j \ past i`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N44_1Fin

open IGBlueprint
open IGBlueprint.Lib.N33_1Fin (Grows)
open IGBlueprint.Lib.N33_1FinDet (mem_multiple)

local notation "I" => unitInterval

/-! ### The times of the visits -/

/-- The time of the visit of the seed `i`. -/
def vis (c : Curve) (z : SeedList) (i : ℕ) : ℝ := c.firstTime {pt (z i)}

section Visit

variable {c : Curve} {z : SeedList} (h : c.denseVisits z)
include h

theorem vis_spec (i : ℕ) : vis c z i ∈ I ∧ c.run (vis c z i) = pt (z i) ∧ ∀ t ∈ I, c.run t = pt (z i) → t = vis c z i := by
  obtain ⟨t, ht, hu⟩ := h.1 i
  have e : vis c z i = t := le_antisymm (N16_1Fin.firstTime_le ht.1 ht.2)
    (N16_1Fin.le_firstTime ht.1 fun s hs hs' => (hu s ⟨hs, hs'⟩).ge)
  rw [e]
  exact ⟨ht.1, ht.2, fun s hs hs' => hu s ⟨hs, hs'⟩⟩

theorem vis_dense {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) : Ioo a b ⊆ closure (Ioo a b ∩ range (vis c z)) := fun _ ht =>
  isOpen_Ioo.inter_closure ⟨ht, h.2 ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩⟩

theorem vis_between {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) : ∃ i, vis c z i ∈ Ioo a b := by
  obtain ⟨m, hm⟩ := exists_between hab
  obtain ⟨_, h1, i, rfl⟩ := closure_nonempty_iff.1 ⟨m, vis_dense h ha hb hm⟩
  exact ⟨i, h1⟩

end Visit

/-! ### The side of the opening is open -/

theorem isClosed_ext {c : Curve} (hc : c.trace ⊆ closure half) : IsClosed (ext c) := by
  have h1 : IsCompact (cayley '' c.trace) :=
    (N19_2.isCompact_trace c).image_of_continuousOn (N5_3Fin.continuousOn_toRound.mono hc)
  have h2 : IsCompact ((fun r : ℝ => r * cayley c.finish) '' Icc 1 2) :=
    isCompact_Icc.image (Complex.continuous_ofReal.mul continuous_const)
  exact (h1.union h2).isClosed

theorem isOpen_opening {l r : Curve} (hl : l.trace ⊆ closure half) (hr : r.trace ⊆ closure half) : IsOpen (opening l r) := by
  have h1 : IsOpen (early l r) :=
    (Metric.isOpen_ball.sdiff ((isClosed_ext hl).union (isClosed_ext hr))).connectedComponentIn
  exact (N5_3Fin.continuousOn_toRound.mono subset_closure).isOpen_inter_preimage N17_2Far.isOpen_half h1

theorem ray_closure (s : Side) : s.physicalRay ⊆ closure half := by
  rintro _ ⟨x, -, rfl⟩
  exact N9_8.realPt_mem_closure_half x

/-- The arms are in the closed half-plane. -/
theorem Legs.closed {z : SeedList} {a : Side → ℕ → Curve} (h : Legs z a) (s : Side) (i : ℕ) : (a s i).trace ⊆ closure half := by
  rintro _ ⟨t, ht, rfl⟩
  rcases ht.1.eq_or_lt with h0 | h0
  · rw [← h0]
    have h1 : (a s i).run 0 = pt (z i) := h.start s i
    rw [h1]
    exact subset_closure ⟨z i, h.seeds.1.1 ⟨i, rfl⟩, rfl⟩
  rcases ht.2.eq_or_lt with h1 | h1
  · rw [h1]
    exact ray_closure s (h.finish s i)
  · exact (union_subset subset_closure (ray_closure s.opp)) (h.inside s i ⟨t, ⟨h0, h1⟩, rfl⟩)

/-! ### Growth -/

section Fill

variable {z : SeedList} {a : Side → ℕ → Curve} {c : Curve}

/-- The past at the seed `i`. -/
theorem Fills.past_eq (h : Fills z a c) (i : ℕ) :
    c.run '' Icc 0 (vis c z i) = closure (opening (a .left i) (a .right i)) := by
  have h1 := (vis_spec h.visits i).1
  rw [← N15_1.trace_part c le_rfl h1.1 h1.2]
  exact (h.past i).2.1

theorem Fills.past_front (h : Fills z a c) (i : ℕ) : half ∩ frontier (c.run '' Icc 0 (vis c z i)) =
    half ∩ ((a .left i).trace ∪ (a .right i).trace) := by
  have h1 := (vis_spec h.visits i).1
  rw [← N15_1.trace_part c le_rfl h1.1 h1.2]
  exact (h.past i).2.2

/-- **A double point is on an arm.** -/
theorem Fills.double (h : Fills z a c) {p : ℂ} (hp : p ∈ H) (hm : pt p ∈ c.multiple) : ∃ s i, pt p ∈ (a s i).trace := by
  have key : ∀ s ∈ I, ∀ t ∈ I, s < t → c.run s = pt p → c.run t = pt p → ∃ s i, pt p ∈ (a s i).trace := by
    intro s hs t ht hst h1 h2
    obtain ⟨i, hi⟩ := vis_between h.visits hs.1 hst ht.2
    set P := c.run '' Icc 0 (vis c z i) with hP
    have h3 : pt p ∈ P := ⟨s, ⟨hs.1, hi.1.le⟩, h1⟩
    have h4 : pt p ∉ interior P := by
      intro h4
      have h5 : c.run ⁻¹' interior P ∈ 𝓝 t :=
        (N17_2Window.continuous_run c).continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (by rw [h2]; exact h4))
      obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 h5
      obtain ⟨j, hj⟩ := vis_between h.visits (hs.1.trans (hi.1.le.trans (le_max_left (vis c z i) (t - ε))))
        (max_lt hi.2 (sub_lt_self t hε)) ht.2
      have h6 : c.run (vis c z j) ∈ P := interior_subset (hsub (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hj.2, (le_max_right (vis c z i) (t - ε)).trans_lt hj.1]))
      obtain ⟨u, hu, he⟩ := h6
      have h7 := (vis_spec h.visits j).2.2 u ⟨hu.1, hu.2.trans (vis_spec h.visits i).1.2⟩
        (he.trans (vis_spec h.visits j).2.1)
      linarith [hu.2, (le_max_left (vis c z i) (t - ε)).trans_lt hj.1]
    have h5 : pt p ∈ half ∩ frontier P := ⟨⟨p, hp, rfl⟩, subset_closure h3, h4⟩
    rw [hP, h.past_front i] at h5
    rcases h5.2 with h6 | h6
    · exact ⟨_, _, h6⟩
    · exact ⟨_, _, h6⟩
  obtain ⟨s, hs, t, ht, hst, h1, h2⟩ := mem_multiple.1 hm
  rcases hst.lt_or_gt with h3 | h3
  · exact key s hs t ht h3 h1 h2
  · exact key t ht s hs h3 h2 h1

/-- **An interval of time covers an open set.** -/
theorem Fills.cover (hL : Legs z a) (h : Fills z a c) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) :
    ∃ O ⊆ half, IsOpen O ∧ O.Nonempty ∧ O ⊆ c.run '' Icc s t := by
  obtain ⟨i, hi⟩ := vis_between h.visits hs hst ht
  obtain ⟨j, hj⟩ := vis_between h.visits (hs.trans hi.1.le) hi.2 ht
  have hP : IsClosed (c.run '' Icc 0 (vis c z i)) := (isCompact_Icc.image (N17_2Window.continuous_run c)).isClosed
  have h1 : c.run (vis c z j) ∉ c.run '' Icc 0 (vis c z i) := by
    rintro ⟨u, hu, he⟩
    have := (vis_spec h.visits j).2.2 u ⟨hu.1, hu.2.trans (vis_spec h.visits i).1.2⟩ (he.trans (vis_spec h.visits j).2.1)
    linarith [hu.2, hj.1]
  have h2 : c.run (vis c z j) ∈ closure (opening (a .left j) (a .right j)) := by
    rw [← h.past_eq j]; exact ⟨_, ⟨(vis_spec h.visits j).1.1, le_rfl⟩, rfl⟩
  refine ⟨opening (a .left j) (a .right j) ∩ (c.run '' Icc 0 (vis c z i))ᶜ, fun x hx => hx.1.1,
    (isOpen_opening (hL.closed _ _) (hL.closed _ _)).inter hP.isOpen_compl, ?_, ?_⟩
  · obtain ⟨x, hx, hx'⟩ := mem_closure_iff.1 h2 _ hP.isOpen_compl h1
    exact ⟨x, hx', hx⟩
  · rintro x ⟨hx, hx'⟩
    have h3 : x ∈ c.run '' Icc 0 (vis c z j) := by rw [h.past_eq j]; exact subset_closure hx
    obtain ⟨u, hu, rfl⟩ := h3
    have h4 : vis c z i < u := not_le.1 fun h4 => hx' ⟨u, ⟨hu.1, h4⟩, rfl⟩
    exact ⟨u, ⟨hi.1.le.trans h4.le, hu.2.trans hj.2.le⟩, rfl⟩

end Fill

/-- **Every interval of time covers a positive area.** -/
theorem growStep : GrowStep := by
  intro z a c hL h h0
  constructor
  · refine measure_mono_null (t := ⋃ s : Side, ⋃ i, H ∩ pt ⁻¹' (a s i).trace) ?_ ?_
    · rintro p ⟨hp, hm⟩
      obtain ⟨s, i, hi⟩ := h.double hp hm
      exact mem_iUnion₂.2 ⟨s, i, hp, hi⟩
    · have : (univ : Set Side).Countable := by
        have e : (univ : Set Side) = {.left, .right} := by ext s; cases s <;> simp
        rw [e]; exact (countable_singleton _).insert _
      have : Countable Side := countable_univ_iff.1 this
      exact measure_iUnion_null fun s => measure_iUnion_null fun i => h0 s i
  · intro s t hs hst ht
    obtain ⟨O, h1, h2, ⟨x, hx⟩, h3⟩ := Fills.cover hL h hs hst ht
    have h4 : IsOpen (pt ⁻¹' O) := h2.preimage OnePoint.continuous_coe
    obtain ⟨p, hp, rfl⟩ := h1 hx
    refine (h4.measure_pos volume ⟨p, hx⟩).trans_le (measure_mono fun q hq => ⟨?_, h3 hq⟩)
    obtain ⟨q', hq', e⟩ := h1 hq
    rw [← OnePoint.coe_injective e]
    exact hq'

end IGBlueprint.Lib.N44_1Fin
