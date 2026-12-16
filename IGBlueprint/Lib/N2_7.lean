import IGBlueprint.Lib.N2_6Core

/-!
# Node 2.7: reduction to the separated case

The frozen statement of node 2.7 asks: at a positive-time swallowing of a right mark `x` that is
the farthest mark swallowed then, with nearer cumulatives above `-2`, the cumulative through `x`
is below `q/2 - 2`. Deterministic cases:
* `x = 0` is never swallowed, since the driver starts at `0` (`not_swallows_zero`);
* a cumulative at most `q/2 - 4` or at most `-2` is already below `q/2 - 2`.

What remains (`Core`) is the separated case `x > 0` with cumulative in `(q/2 - 4, ∞) ∩ (-2, ∞)`,
which is the first part of the swallowing calculation in the proof of 2.5 (IG.tex 955-990).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N2_7

open IGBlueprint IGBlueprint.Lib.N2_6

theorem crit_lt_avoid (q : ℝ) : crit q < avoid q := by
  unfold crit avoid
  linarith

theorem neg_two_lt_avoid {q : ℝ} (hq : 0 < q) : -2 < avoid q := by
  unfold avoid
  linarith

/-- The point `0` is never exposed when the driver starts at `0`. -/
theorem not_exposed_zero (a : Drive) (h0 : a.W 0 = 0) (t : ℝ≥0) : ¬ a.exposed 0 t := by
  rintro ⟨u, hu⟩
  have h := hu.2 0 ⟨le_refl 0, t.coe_nonneg⟩
  apply h.1
  rw [h.2]
  simp [Drive.realDriver, h0]

/-- The point `0` is never swallowed when the driver starts at `0`. -/
theorem not_swallows_zero (a : Drive) (h0 : a.W 0 = 0) (t : ℝ≥0) : ¬ a.swallows 0 t := by
  rintro ⟨ht, -, -, hv⟩
  exact not_exposed_zero a h0 0 (hv 0 (pos_iff_ne_zero.2 ht))

/-- The body of `IGBlueprint.lastSwallowed` (S02Path), restated here so that this file does not
import the frozen file that will use it. -/
def LastSw (a : Drive) (w : Word) (s : Side) (x : ℝ) (t : ℝ≥0) : Prop :=
  x ∈ w.sites s ∧ a.swallows x t ∧
  ∀ y ∈ w.sites s, a.swallows y t → |y| ≤ |x|

/-- The remaining case of node 2.7: a separated last-swallowed right mark whose cumulative
exceeds both `q/2 - 4` and `-2`. -/
def Core (q : ℝ) (w : Word) : Prop :=
  ∀ᵐ a ∂stageLaw q w, ∀ (x : ℝ) (t : ℝ≥0), LastSw a.toDrive w .right x t →
    w.nearerLegal .right x → 0 < x → crit q < w.cum .right x → -2 < w.cum .right x →
    w.cum .right x < avoid q

/-- **Node 2.7 from its separated case** (`LastSw` is `lastSwallowed` unfolded). -/
theorem n2_7_of_core (q : ℝ) (w : Word) (hq : 0 < q) (hw : w.ordered) (hcore : Core q w) :
    ∀ᵐ a ∂stageLaw q w, ∀ (x : ℝ) (t : ℝ≥0), LastSw a.toDrive w .right x t →
      w.nearerLegal .right x → w.cum .right x < avoid q := by
  filter_upwards [ae_good (isStageLaw_stageLaw hq hw), hcore] with a ha hc
  intro x t hl hn
  have hx0 : 0 ≤ x := sites_right_nonneg hw hl.1
  rcases hx0.lt_or_eq with hx | hx
  · by_cases h1 : crit q < w.cum .right x
    · by_cases h2 : -2 < w.cum .right x
      · exact hc x t hl hn hx h1 h2
      · linarith [not_lt.1 h2, neg_two_lt_avoid hq]
    · exact lt_of_le_of_lt (not_lt.1 h1) (crit_lt_avoid q)
  · subst hx
    exact absurd hl.2.1 (not_swallows_zero a.toDrive ha.2 t)

end IGBlueprint.Lib.N2_7
