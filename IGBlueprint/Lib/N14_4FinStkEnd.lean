import IGBlueprint.Lib.N14_4FinStkRd
import IGBlueprint.Lib.N14_1Right
import IGBlueprint.Lib.N14_4FiberMarginal

/-!
# Node 14.4, step 5: the first and the last line given their neighbours

`holder_congr`: the law of the redraw uses only the cumulatives of the word on the side of the redraw. `endL`, `endR`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N14_4FinStk
open IGBlueprint

theorem holder_congr {k b : ℝ} {w w' : Word} {s : Side} {c : Curve} {Q : Measure Curve} (e : ∀ r, 0 ≤ r → w.cum s r = w'.cum s r)
    (h : HolderLaw k w s b c Q) : HolderLaw k w' s b c Q := by
  refine ⟨h.1, h.2.1, fun p hp hs => ?_, h.2.2.2⟩
  obtain ⟨v, ⟨h1, h2, h3⟩, h4⟩ := h.2.2.1 p hp hs
  refine ⟨v, ⟨h1, h2, fun x hx => (h3 x hx).trans ?_⟩, h4⟩
  unfold Pocket.read
  rw [hs]; exact e _ (abs_nonneg _)

theorem endL {k : ℝ} (hk : ordinary k) (h4 : k < 4) : EndL k := by
  intro w hw n i j hi hj
  have hij : i < j := by rw [Fin.lt_def]; omega
  refine N14_4.given_of_ae_fiber_marginal (stk_meas hk.1 hw.1 n j) (stk_meas hk.1 hw.1 n i) ?_
  filter_upwards [reads_left hk h4 hw hij, line_facts hk hw j] with c h1 h2
  have e : 2 * ((j.val : ℝ) - i.val) - 2 = 0 := by rw [hi, hj]; norm_num
  rw [e] at h1
  refine N14_1.holder_eq_shoreLaw hk.1 hw.1 h2.1 (h2.2.1 (by omega)) (holder_congr (fun r hr => ?_) h1.1)
  unfold Word.stack
  rw [N14_1.cum_more' _ _ _ _ hr, N14_1.cum_more' _ _ _ _ hr, hi]
  simp [Side.select]

theorem endR {k : ℝ} (hk : ordinary k) (h4 : k < 4) : EndR k := by
  intro w hw n i j hi hj
  have hij : i < j := by rw [Fin.lt_def]; omega
  refine N14_4.given_of_ae_fiber_marginal (stk_meas hk.1 hw.1 n i) (stk_meas hk.1 hw.1 n j) ?_
  filter_upwards [reads_right hk h4 hw hij, line_facts hk hw i] with c h1 h2
  have e : 2 * ((j.val : ℝ) - i.val) - 2 = 0 := by rw [← hi]; push_cast; ring
  rw [e] at h1
  refine N14_1.holder_eq_shoreLaw_right hk.1 hw.1 h2.1 (h2.2.2 (by omega)) (holder_congr (fun r hr => ?_) h1.1)
  unfold Word.stack
  rw [N14_1.cum_more' _ _ _ _ hr, N14_1.cum_more' _ _ _ _ hr, show n - 1 - j.val = 0 by omega]
  simp [Side.select]

end IGBlueprint.Lib.N14_4FinStk
