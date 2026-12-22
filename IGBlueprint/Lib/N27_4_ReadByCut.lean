import IGBlueprint.Lib.N27_4_ReturnChart
import IGBlueprint.Lib.N27_4_HistRead
import IGBlueprint.Lib.N2_8Transfer
import IGBlueprint.Lib.N2_5Stage

/-! The reads of a random point by a random stage up to a fixed time are measurable events
(Node 27.4, card 98). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-- A continuous random path passes through a random point up to a fixed time on a measurable event. -/
theorem measurableSet_hit_moving {Ξ : Type} [MeasurableSpace Ξ] {f : Ξ → ℝ≥0 → ℂ}
    (hc : ∀ x, Continuous (f x)) (hm : ∀ t, Measurable fun x => f x t) {y : Ξ → ℂ}
    (hy : Measurable y) (s : ℝ≥0) : MeasurableSet {x | ∃ t ≤ s, y x = f x t} := by
  have h := measurableSet_path_hits (η := fun x t => f x t - y x) (T := fun _ => s)
    (fun x => (hc x).sub continuous_const) (fun t => (hm t).sub hy) measurable_const
    (L := {0}) isCompact_singleton
  refine (congrArg MeasurableSet (Set.ext fun x => ?_)).mp h
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, h0⟩
    have h1 : f x t - y x = 0 := h0
    exact ⟨t, ht.2, (sub_eq_zero.1 h1).symm⟩
  · rintro ⟨t, ht, he⟩
    have h1 : f x t - y x = 0 := sub_eq_zero.2 he.symm
    exact ⟨_, ⟨t, ⟨by simp, ht⟩, rfl⟩, h1⟩

theorem measurable_read_by_cut {Ξ : Type} [MeasurableSpace Ξ]
    {G : Set Ξ} (hG : MeasurableSet G) {Q : Ξ → Stage} (hQ : Measurable Q)
    (hgQ : ∀ x ∈ G, (Q x).generated ∧ (Q x).life = ⊤)
    {g : SphereMap} (hg : IsReadChart g) {y : Ξ → ℂ} (hy : Measurable y) (sq : ℝ≥0) :
    MeasurableSet {x | x ∈ G ∧ ∃ t ≤ sq, y x = chartRead g (Q x) t} := by
  obtain ⟨L, hL, hLe⟩ := measurable_chart_coordinate hg
  have hc : ∀ x, Continuous fun t => if x ∈ G then chartRead g (Q x) t else 0 := fun x => by
    by_cases hx : x ∈ G
    · simp only [if_pos hx]
      exact continuous_chartRead hg (hgQ x hx).1 (hgQ x hx).2
        (N2_5.continuous_eta_of_generated (hgQ x hx).1)
    · simp only [if_neg hx]
      exact continuous_const
  have hm : ∀ t, Measurable fun x => if x ∈ G then chartRead g (Q x) t else 0 := fun t => by
    have h1 : (fun x => if x ∈ G then chartRead g (Q x) t else 0) =
        fun x => if x ∈ G then L ((Q x).η t) else 0 := by
      funext x
      by_cases hx : x ∈ G
      · rw [if_pos hx, if_pos hx]
        exact (hLe _ ((hgQ x hx).1.2.1 t ((hgQ x hx).2 ▸ le_top))).symm
      · rw [if_neg hx, if_neg hx]
    rw [h1]
    exact Measurable.ite hG (hL.comp ((N2_8Transfer.measurable_eta_at t).comp hQ)) measurable_const
  refine (congrArg MeasurableSet (Set.ext fun x => ?_)).mp
    (hG.inter (measurableSet_hit_moving hc hm hy sq))
  constructor
  · rintro ⟨hx, t, ht, he⟩
    exact ⟨hx, t, ht, he.trans (if_pos hx)⟩
  · rintro ⟨hx, t, ht, he⟩
    exact ⟨hx, t, ht, he.trans (if_pos hx).symm⟩

theorem measurable_mem_track_on {Ξ : Type} [MeasurableSpace Ξ]
    {G : Set Ξ} (hG : MeasurableSet G) {B : Ξ → Stage} (hB : Measurable B)
    (hc : ∀ x ∈ G, Continuous (B x).η) {y : Ξ → ℂ} (hy : Measurable y) (s : ℝ≥0) :
    MeasurableSet {x | x ∈ G ∧ y x ∈ (B x).track s} := by
  have hc' : ∀ x, Continuous fun t => if x ∈ G then (B x).η t else 0 := fun x => by
    by_cases hx : x ∈ G
    · simp only [if_pos hx]
      exact hc x hx
    · simp only [if_neg hx]
      exact continuous_const
  have hm : ∀ t, Measurable fun x => if x ∈ G then (B x).η t else 0 := fun t =>
    Measurable.ite hG ((N2_8Transfer.measurable_eta_at t).comp hB) measurable_const
  refine (congrArg MeasurableSet (Set.ext fun x => ?_)).mp
    (hG.inter (measurableSet_hit_moving hc' hm hy s))
  constructor
  · rintro ⟨hx, t, ht, he⟩
    exact ⟨hx, t, ⟨by simp, ht⟩, (he.trans (if_pos hx)).symm⟩
  · rintro ⟨hx, t, ht, he⟩
    exact ⟨hx, t, ht.2, he.symm.trans (if_pos hx).symm⟩

end IGBlueprint.Lib.N27_4
