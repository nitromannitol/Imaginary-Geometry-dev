import IGBlueprint.Lib.N6_3Altered
import IGBlueprint.Lib.N6_3Keep
import IGBlueprint.Lib.N3_2Orders
import IGBlueprint.Lib.N6_3StripMiss
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.PathMeasurable

/-!
# Node 6.3: the second line reaches infinity off the changed interval

IG.tex 2401-2403: "IG I, Theorem 1.5(ii) gives merger to infinity since the common suffix misses
`I` and all later landings are legal for `B`."

On curves missing a strip around the changed interval `I`, the law of the line `B` from `y` is
equivalent to the adjacent chord (`N6_3Altered.equiv_altered`). The adjacent word is legal, so its
chord reaches infinity almost surely (`N6_3.ae_finish_legal`). Hence:

* `legal_adjacent`: the adjacent word of two totals above `-2` is legal.
* **`ae_finish_of_missS`**: almost surely, if the recentred line `B` misses a strip around `I`,
  it reaches infinity.

This replaces a separate analysis of killed lines in the merger clause: on the coupling event of
node 6.3 the line `B` misses such a strip, so it is not killed.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter

namespace IGBlueprint.Lib.N6_3FinishMiss
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N6_3Interval IGBlueprint.Lib.N6_3Pair

attribute [local instance] PathMeasurable.sph_borel

/-- The adjacent word of two totals above `-2` is legal. -/
theorem legal_adjacent {l r : ℝ} (hl : -2 < l) (hr : -2 < r) : (Word.adjacent l r).legal := by
  refine ⟨N3_2.ordered_adj _ _, fun s t ht => ?_⟩
  rw [N3_2.cum_adjacent_side _ _ _ ht]
  cases s
  · exact hl
  · exact hr

/-- **The second line reaches infinity off the changed interval.** Almost surely, if the line `B`
from `y`, recentred at `y`, misses a strip around the changed interval, it reaches infinity. -/
theorem ae_finish_of_missS {k : ℝ} (hk : 0 < k)
    (hcomp : ∀ (L : Boxes) (w v : Word) (δ : ℝ), L.comparison w v δ →
      Equivalent (L.stopped k w) (L.stopped k v))
    {w : Word} {M y e ε : ℝ} (hM : ∀ x ∈ w.marks, |x| < M) (hy : M + 1 < y) (he : 0 < e)
    (he1 : e < 1) (hε : 0 < ε) (hL : -2 < w.total .left) (hR : -2 < w.total .right)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Bm : Ω → Curve}
    (hBm : AEMeasurable Bm P)
    (hBlaw : P.map Bm = chordal k ((N7_1H.stepsOf k (pairWord w (y - e) y
        (-2 - w.total .left - w.total .right))).word k y 0)) :
    ∀ᵐ ω ∂P, Bm ω ∈ MissS (Strip (-M - y) (-e) ε) → (Bm ω).finish = pole := by
  have hF : Measurable fun c : Curve => c.finish := N1_1.measurable_run 1
  set T : Set Curve := MissS (Strip (-M - y) (-e) ε) ∩ {c | c.finish ≠ pole} with hT
  have hTm : MeasurableSet T :=
    (N6_3StripMiss.measurableSet_missS_strip _ _ _).inter
      (N1_1.measurable_run 1 (measurableSet_singleton pole)).compl
  have hequiv := N6_3Altered.equiv_altered hk hcomp hM hy he he1 hε hL hR
  have hadj : ((chordal k (Word.adjacent (w.total .left) (w.total .right))).restrict
      (MissS (Strip (-M - y) (-e) ε))) T = 0 := by
    rw [Measure.restrict_apply hTm]
    refine measure_mono_null (inter_subset_left.trans inter_subset_right) ?_
    have h := N6_3.ae_finish_legal hk (legal_adjacent hL hR)
    rw [ae_iff] at h
    exact h
  have h1 := hequiv.1 hadj
  rw [Measure.restrict_apply hTm, inter_eq_left.2 inter_subset_left] at h1
  have h2 : P (Bm ⁻¹' T) = 0 := by
    rw [← Measure.map_apply_of_aemeasurable hBm hTm, hBlaw]
    exact h1
  rw [ae_iff]
  refine measure_mono_null (fun ω hω => ?_) h2
  simp only [mem_setOf_eq, not_imp] at hω
  exact ⟨hω.1, hω.2⟩

end IGBlueprint.Lib.N6_3FinishMiss
