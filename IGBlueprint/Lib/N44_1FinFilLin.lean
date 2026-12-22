import IGBlueprint.Lib.N44_1FinFilMsh
import IGBlueprint.Lib.N32_2FinLine

/-!
# Node 44.1, FillStep: the curve through the seeds

`line`: a continuous curve on the line which passes through the seeds in their order at a dense set of times (`N32_2Fin.lineStep`).
`bot`, `top`: its limits are `-1` and `1`. `walk`: the same on the unit interval.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N44_1Fin

open IGBlueprint

variable {z : SeedList} {a : Side → ℕ → Curve}

/-- The curve `η` on the line passes through the seed `i` at the time `τ i`. -/
structure Line (z : SeedList) (a : Side → ℕ → Curve) (τ : ℕ → ℝ) (η : ℝ → ℂ) : Prop where
  cont : Continuous η
  dense : DenseRange τ
  lt : ∀ i j, before z a i j ↔ τ i < τ j
  val : ∀ i, η (τ i) = seed z i

namespace Legs

variable (L : Legs z a)
include L

theorem seed_inj : Function.Injective (seed z) := fun i j h => by
  by_contra hij
  exact L.seed_off hij (h ▸ L.seed_mem j)

theorem line : ∃ τ η, Line z a τ η := by
  obtain ⟨d1, d2, d3, d4, d5⟩ := L.strictDense_before
  have inj := L.seed_inj
  let r : ℂ → ℂ → Prop := fun u v => ∃ i j, seed z i = u ∧ seed z j = v ∧ before z a i j
  have hr : ∀ i j, r (seed z i) (seed z j) ↔ before z a i j := fun i j =>
    ⟨fun ⟨p, q, h1, h2, h3⟩ => inj h1 ▸ inj h2 ▸ h3, fun h => ⟨i, j, rfl, rfl, h⟩⟩
  obtain ⟨T, η, h⟩ := N32_2Fin.lineStep (range (seed z)) r (countable_range _) (range_nonempty _) (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
      rw [hr, hr]
      have hij : i ≠ j := fun e => hij (by rw [e])
      exact ⟨fun h1 h2 => d1 i (d2 _ _ _ h1 h2), fun h1 => (d3 i j hij).resolve_right h1⟩) (by
      rintro _ ⟨i, rfl⟩; rw [hr]; exact d1 i) (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩; rw [hr, hr, hr]; exact d2 i j k) (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h1
      obtain ⟨l, h2, h3⟩ := d4 i j ((hr i j).1 h1)
      exact ⟨_, ⟨l, rfl⟩, (hr _ _).2 h2, (hr _ _).2 h3⟩) (by
      rintro _ ⟨i, rfl⟩
      obtain ⟨j, l, h2, h3⟩ := d5 i
      exact ⟨_, ⟨j, rfl⟩, _, ⟨l, rfl⟩, (hr _ _).2 h2, (hr _ _).2 h3⟩) (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ -
      refine isBounded_closedBall.subset (t := closedBall (0 : ℂ) 1) ?_
      rintro _ ⟨⟨k, rfl⟩, -⟩
      exact mem_closedBall_zero_iff.2 (L.seed_le k)) (by
      intro R ε hε
      obtain ⟨M, hM⟩ := L.mesh hε
      refine ⟨seed z '' M, image_subset_range _ _, M.finite_toSet.image _, ?_⟩
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ - - hd h1
      by_contra h2
      refine absurd (hM i j ((hr i j).1 h1) fun k hk h3 => h2 ⟨_, ⟨k, hk, rfl⟩, (hr _ _).2 h3.1, (hr _ _).2 h3.2⟩) (not_lt.2 hd))
  refine ⟨fun i => T (seed z i), η, h.cont, ?_, fun i j => ?_, fun i => h.val _ ⟨i, rfl⟩⟩
  · have h1 := h.dense
    rw [← range_comp] at h1
    exact h1
  · rw [← hr]; exact h.lt _ ⟨i, rfl⟩ _ ⟨j, rfl⟩

variable {τ : ℕ → ℝ} {η : ℝ → ℂ} (E : Line z a τ η)
include E

theorem line_ball (t : ℝ) : ‖η t‖ ≤ 1 := by
  have h1 : IsClosed {t | ‖η t‖ ≤ 1} := isClosed_le E.cont.norm continuous_const
  exact h1.closure_subset_iff.2 (by rintro _ ⟨i, rfl⟩; show ‖η (τ i)‖ ≤ 1; rw [E.val]; exact L.seed_le i) (E.dense t)

omit L in
/-- A closed condition for the seeds with times in an open set holds for the curve at these times. -/
theorem line_close {U : Set ℝ} (hU : IsOpen U) {F : Set ℂ} (hF : IsClosed F) (h : ∀ i, τ i ∈ U → seed z i ∈ F) : ∀ t ∈ U, η t ∈ F := by
  intro t ht
  have h1 := E.dense.open_subset_closure_inter hU ht
  refine closure_minimal ?_ (hF.preimage E.cont) h1
  rintro _ ⟨hi, i, rfl⟩
  show η (τ i) ∈ F
  rw [E.val]; exact h i hi

theorem bot : Tendsto η atBot (𝓝 (-1)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨M, hM⟩ := L.mesh (by positivity : 0 < ε / 4)
  have hO : IsOpen (ball (-1 : ℂ) (ε / 4) ∩ ⋂ k ∈ M, bef a k) := isOpen_ball.inter (isOpen_biInter_finset fun k _ => (L.split k).openB)
  obtain ⟨l, hl, hl'⟩ := L.exists_seed hO (x := -1) ⟨mem_ball_self (by positivity), mem_iInter₂.2 fun k _ => (L.split_all k).2.1⟩
    (by simp)
  have hl' : ∀ k ∈ M, before z a l k := fun k hk => L.before_iff.2 (mem_iInter₂.1 hl' k hk)
  have key := line_close E (U := Iio (τ l)) isOpen_Iio (F := closedBall (-1) (ε / 2)) isClosed_closedBall fun i hi => by
    have h1 : before z a i l := (E.lt i l).2 hi
    have h2 := hM i l h1 fun k hk h3 => L.strictDense_before.1 l (L.strictDense_before.2.1 _ _ _ (hl' k hk) h3.2)
    have h3 := dist_triangle (seed z i) (seed z l) (-1)
    have h4 : dist (seed z l) (-1) < ε / 4 := hl
    exact mem_closedBall.2 (by linarith)
  filter_upwards [Iio_mem_atBot (τ l)] with t ht
  have := mem_closedBall.1 (key t ht)
  linarith

theorem top : Tendsto η atTop (𝓝 1) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨M, hM⟩ := L.mesh (by positivity : 0 < ε / 4)
  have hO : IsOpen (ball (1 : ℂ) (ε / 4) ∩ ⋂ k ∈ M, aft a k) := isOpen_ball.inter (isOpen_biInter_finset fun k _ => (L.split k).openC)
  obtain ⟨l, hl, hl'⟩ := L.exists_seed hO (x := 1) ⟨mem_ball_self (by positivity), mem_iInter₂.2 fun k _ => (L.split_all k).2.2⟩
    (by simp)
  have hl' : ∀ k ∈ M, before z a k l := fun k hk => L.before_aft.2 (mem_iInter₂.1 hl' k hk)
  have key := line_close E (U := Ioi (τ l)) isOpen_Ioi (F := closedBall 1 (ε / 2)) isClosed_closedBall fun i hi => by
    have h1 : before z a l i := (E.lt l i).2 hi
    have h2 := hM l i h1 fun k hk h3 => L.strictDense_before.1 l (L.strictDense_before.2.1 _ _ _ h3.1 (hl' k hk))
    have h3 := dist_triangle_left (seed z i) 1 (seed z l)
    have h4 : dist (seed z l) 1 < ε / 4 := hl
    exact mem_closedBall.2 (by linarith)
  filter_upwards [Ioi_mem_atTop (τ l)] with t ht
  have := mem_closedBall.1 (key t ht)
  linarith

end Legs

end IGBlueprint.Lib.N44_1Fin
