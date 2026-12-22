# 7.4/10 · RootMarks

File `IGBlueprint/Lib/N7_4RootMarks.lean` (407 lines). Requires: 7.4/09.

**State.** About 30 errors in the old census.

## Statements (exact, copied from the file)

```lean
theorem cum_same_atNewRoot {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) {s : Side}
    {y x : ℝ} (hy : y ∈ s.ray) (hx : x ∈ s.ray) :
    (w.atNewRoot k y).cum s |x| = w.cum s |x + y| := by

theorem cum_same_zero_atNewRoot {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) {s : Side}
    {y : ℝ} (hy : y ∈ s.ray) :
    (w.atNewRoot k y).cum s 0 = w.cum s |y| := by

theorem cum_opp_zero_atNewRoot_of_noMarks {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered)
    {s : Side} {y : ℝ} (hy : y ∈ s.ray) (hnm : ∀ z ∈ s.ray, |z| < |y| → z ∉ w.marks) :
    (w.atNewRoot k y).cum s.opp 0 = -2 - w.cum s 0 := by

theorem mem_marks_atNewRoot_iff_jump {k : ℝ} (w : Word) (y x : ℝ) (hx : x ≠ 0) :
    x ∈ (w.atNewRoot k y).marks ↔
      x + y ∈ InteractingSLE.PiecewiseConstantBoundaryData.jumpSet (w.heights k) (N7_1H.marksF w) := by

theorem through_part_eq_of_hits (c : Curve) {E : Set Sph} (hEc : IsClosed E)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hhits : ∃ u ∈ unitInterval, (c.part 0 t).run u ∈ E) :
    (c.part 0 t).through E = c.through E := by

theorem const_of_continuous_int_mul {U : Set ℂ} (hU : IsPreconnected U) {g : ℂ → ℝ}
    (hg : ContinuousOn g U) {c : ℝ} (hc : c ≠ 0) (hint : ∀ z ∈ U, ∃ n : ℤ, g z = (n : ℝ) * c) :
    ∃ C : ℝ, ∀ z ∈ U, g z = C := by

```

## Route

n2's proof is kept; it was drafted without a compiler, so the errors are elaboration errors, not gaps in the mathematics, unless noted here.
`atNewRoot` moves the root of a word to a real point y; its marks are the jumps of the heights. The `cum` lemmas compare weights through jumps of `heights`: rewrite `heights` by `N5_3.heights_left/right` on each side of the point and cancel `lam k ≠ 0`.

## Useful lemmas

- `N42_1HeightInvariant.exists_side_ray hx`, `N42_1ConnectorRead.mem_sites_of_mem_marks hw hs hx`, `heights_side hw k hs hx`.
- `N4_1.marks_finite w`, `N6_4.cum_const_of_noMarks`.
- `const_of_continuous_int_mul`: `IsPreconnected.eqOn_const_of_mapsTo` with the discrete range.

## Traps

- General traps are in PLAN.md, section "Recurring errors". Read them once before the first repair.

## Done when

`errs.py RootMarks` shows 0 errors after `dev.sh RootMarks`, no `sorry`, then the acceptance steps of PLAN.md.
