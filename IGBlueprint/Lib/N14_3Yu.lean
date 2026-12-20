import IGBlueprint.Lib.N14_3Bichord
import IGBlueprint.Lib.N5_3YuRectangle

/-!
# Node 14.3: below-four bichord closure via the sole reviewed Yu rectangle carrier

This wrapper discharges the two `κ = 2` holder rectangle identities in `N14_3Bichord` using only
`N5_3.all_word_rectangle`, which calls the reviewed external carrier
`IGBlueprint.External.Yu.prop_2_1` (P. Yu, arXiv 2211.04581v2, Prop. 2.1, p. 6, and Sec. 2.1,
pp. 4–6; reviewed `MATCHES` in `tools/external-reviewed.tsv`). It avoids the `κ = 4` branch and
carries no `WangWuLevel` dependency.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace IGBlueprint.Lib.N14_3

open IGBlueprint

/-- For any legal word and `κ ∈ (0, 4)`, the common-field pair law is a `Bichord`, using only
the reviewed below-four Yu rectangle (`External.Yu.prop_2_1`). -/
theorem pairLaw_bichord_flowing {k : ℝ} (hk : flowing k) {w : Word} (hw : w.legal) :
    Bichord k w (N14_1.pairLaw k w) := by
  have hd : 0 < 2 * lam k := by
    have := N14_1.lam_pos' hk.1
    linarith
  have hw0 : 2 * lam k / lam k - 2 = 0 := by
    have := N14_1.lam_pos' hk.1
    field_simp
    ring
  refine pairLaw_bichord_of_rectangle ⟨hk.1, hk.2.le⟩ hw (fun {A B} hA hB => ?_)
  have hr := N5_3.all_word_rectangle hk hd
    (N14_1.legal_more' hw (le_refl 0) zero_le_two)
    (N14_1.legal_more' hw zero_le_two (le_refl 0))
    (N14_1.diffBy_more k w) hA hB
  rwa [hw0] at hr

/-- Node 14.3, modulo the sole reviewed below-four external carrier `External.Yu.prop_2_1`. -/
theorem n14_3_of_yu :
    ∃ μ ν, Bichord 2 (.one .right 1 1) μ ∧ Bichord 2 (.one .right 2 1) ν ∧
      μ.map Prod.snd ≠ ν.map Prod.snd :=
  n14_3_of_pairLaws
    (pairLaw_bichord_flowing ⟨by norm_num, by norm_num⟩
      (legal_one_right zero_le_one (by norm_num)))
    (pairLaw_bichord_flowing ⟨by norm_num, by norm_num⟩
      (legal_one_right zero_le_two (by norm_num)))

end IGBlueprint.Lib.N14_3
