import IGBlueprint.Lib.N8_2TV
import IGBlueprint.Lib.N15_3Mirror
import IGBlueprint.Lib.N5_4Mirror
import IGBlueprint.Lib.N5_2PocketDeath
import IGBlueprint.Lib.N5_2PocketTotals
import IGBlueprint.Lib.N2_3Stage
import IGBlueprint.Lib.N2_6Core

/-!
# 8.2: finite threshold of the original left launches (row 11, discharged)

IG 8.2 applies Lemma outercluster (2.6) with the sides exchanged: "each original upward launch
has final totals `-2-w, t`, so Lemma outercluster forces finite threshold".

Lib already contains the reflection symmetry this needs:

* `N15_3.isStageLaw_swap`: the mirror `N1_1.reflStage` of a stage law of `w` is a stage law of
  `w.swap`, and `reflStage` keeps the lifetime;
* `N2_3.isStageLaw_unique`: stage laws of ordered words are unique.

So `stageLaw q w.swap = (stageLaw q w).map reflStage` (`stageLaw_swap`). The right-sided
`N5_2.ae_finite_life_of_right_total`, applied to `w.swap`, gives `N8_2TV.LeftFiniteLife q` for
every `q > 0` (`leftFiniteLife`). This answers C1-Q82-MIRROR with route R1, using existing Lib
only.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Mirror
open IGBlueprint IGBlueprint.Lib

/-- The totals of the swapped word are the opposite totals. -/
theorem total_swap (w : Word) (s : Side) : w.swap.total s = w.total s.opp := by
  obtain ⟨r, hr, he⟩ :=
    ((N5_2.eventually_cum_total w.swap s).and (N5_2.eventually_cum_total w s.opp)).exists
  rw [← hr, ← he, N5_4.cum_swap]

/-- **Reflection symmetry of stage laws.** -/
theorem stageLaw_swap {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.ordered) :
    stageLaw q w.swap = (stageLaw q w).map N1_1.reflStage :=
  N2_3.isStageLaw_unique hq (N15_3.ordered_swap hw)
    (N2_6.isStageLaw_stageLaw hq (N15_3.ordered_swap hw))
    (N15_3.isStageLaw_swap (N2_6.isStageLaw_stageLaw hq hw))

/-- **Row 11: the left mirror of `N5_2.ae_finite_life_of_right_total`.** -/
theorem leftFiniteLife {q : ℝ} (hq : 0 < q) : N8_2TV.LeftFiniteLife q := by
  intro w hw i hi hmax hL hR
  have hw' : w.swap.ready := N5_4.swap_ready w hw
  let i' : Fin w.swap.right.length := Fin.cast (N15_3.len_swap_right w).symm i
  have hc : Fin.cast (N15_3.len_swap_right w) i' = i := Fin.ext rfl
  have hi' : 0 < w.swap.xR i' := by
    rw [N15_3.xR_swap, hc]
    linarith
  have hmax' : ∀ j : Fin w.swap.right.length, j ≤ i' := by
    intro j
    have h1 := hmax (Fin.cast (N15_3.len_swap_right w) j)
    rw [Fin.le_def] at h1 ⊢
    exact h1
  have hR' : w.swap.total .right ≤ -2 := by
    rw [total_swap]
    exact hL
  have hL' : -2 < w.swap.total .left := by
    rw [total_swap]
    exact hR
  have h := N5_2.ae_finite_life_of_right_total hq hw' hi' hmax' hR' hL'
  rw [stageLaw_swap hq hw.1] at h
  filter_upwards [ae_of_ae_map N1_1.measurable_reflStage.aemeasurable h] with a ha
  exact ha

end IGBlueprint.Lib.N8_2Mirror
