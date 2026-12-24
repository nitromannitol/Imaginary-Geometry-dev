import IGBlueprint.Lib.N14_1Kernel
import IGBlueprint.Lib.N5_3Closed

/-!
# Node 14.1: the existence below four, from the proved node 5.3

`pairLaw_bichord` of `N14_1Kernel.lean` uses the frozen statement of node 5.3. Here the same proofs are run with the proved theorem
`N5_3Fin.n5_3`, so there is no open input: `pair_reads`, `pair_given_left`, `pair_given_right`, `pairLaw_bichord`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N14_1FinTop
open IGBlueprint
open IGBlueprint.Lib.N14_1 hiding pair_reads pair_given_left pair_given_right pairLaw_bichord

/-- **Node 5.3 for the two flow lines** (separating height `2λ`, weight `0`). -/
theorem pair_reads {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal)
    (h4 : k = 4 → Raywise (w.more 0 2) ∧ Raywise (w.more 2 0)) :
    let P := (w.more 0 2).field k
    Conditional P (pathL k w) (fun g => (pathR k w g, shift g (-(2 * lam k))))
        (ReadsSecond k .right (w.more 2 0) 0) ∧
      Conditional P (pathR k w) (fun g => (pathL k w g, g))
        (ReadsSecond k .left (w.more 0 2) 0) := by
  intro P
  have hd : 0 < 2 * lam k := by have := lam_pos' hk.1; linarith
  have hw0 : 2 * lam k / lam k - 2 = 0 := by
    have := lam_pos' hk.1
    field_simp
    ring
  have h := N5_3Fin.n5_3 P (isProb_field w) k (2 * lam k) hk hd (w.more 0 2) (w.more 2 0)
    (legal_more' hw (le_refl 0) zero_le_two) (legal_more' hw zero_le_two (le_refl 0))
    (diffBy_more k w) h4 id (pathL k w) (pathR k w) (pathOf_left hk.1 hw.1) (pathOf_right hk.1 hw.1)
  rw [hw0] at h
  exact h

/-- **The left clause of `Bichord` for the pair of flow lines.** -/
theorem pair_given_left {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal)
    (h4 : k = 4 → Raywise (w.more 0 2) ∧ Raywise (w.more 2 0)) :
    Given (pairLaw k w) Prod.snd Prod.fst
      (fun y => shoreLaw k w (alongRay .left) y true false) := by
  obtain ⟨K2, hK2, hR2⟩ := (pair_reads hk hw h4).2
  have hL := measurable_pathL hk.1 hw.1
  have hR := measurable_pathR hk.1 hw.1
  have hlawR : ((w.more 0 2).field k).map (pathR k w) = chordal k (w.more 2 0) := by
    rw [← (pair_marginals hk.1 hw.1).2, pairLaw, Measure.map_map measurable_snd (hL.prodMk hR)]
    rfl
  have h1 := given_fst hK2
  have h2 := given_kernel_congr h1
    (K' := fun y => shoreLaw k w (alongRay .left) y true false) (by
      rw [hlawR] at hR2 ⊢
      filter_upwards [hR2, ae_right_path hk hw] with R hRR hgood
      exact holder_eq_shoreLaw hk.1 hw.1 hgood.1 hgood.2.1 hRR.1)
  exact given_map (hL.prodMk hR) measurable_snd measurable_fst h2

/-- **The right clause of `Bichord` for the pair of flow lines.** -/
theorem pair_given_right {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal)
    (h4 : k = 4 → Raywise (w.more 0 2) ∧ Raywise (w.more 2 0)) :
    Given (pairLaw k w) Prod.fst Prod.snd
      (fun x => shoreLaw k w x (alongRay .right) false true) := by
  obtain ⟨K1, hK1, hR1⟩ := (pair_reads hk hw h4).1
  have hL := measurable_pathL hk.1 hw.1
  have hR := measurable_pathR hk.1 hw.1
  have hlawL : ((w.more 0 2).field k).map (pathL k w) = chordal k (w.more 0 2) := by
    rw [← (pair_marginals hk.1 hw.1).1, pairLaw, Measure.map_map measurable_fst (hL.prodMk hR)]
    rfl
  have h1 := given_fst hK1
  have h2 := given_kernel_congr h1
    (K' := fun x => shoreLaw k w x (alongRay .right) false true) (by
      rw [hlawL] at hR1 ⊢
      filter_upwards [hR1, ae_left_path hk hw] with L hLL hgood
      exact holder_eq_shoreLaw_right hk.1 hw.1 hgood.1 hgood.2.1 hLL.1)
  exact given_map (hL.prodMk hR) measurable_fst measurable_snd h2

/-- **The law of the two flow lines is a bichordal law** (at `k = 4` for the words with constant readings). -/
theorem pairLaw_bichord {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal)
    (h4 : k = 4 → Raywise (w.more 0 2) ∧ Raywise (w.more 2 0)) : Bichord k w (pairLaw k w) :=
  pairLaw_bichord_of_conditionals hk hw (pair_given_left hk hw h4) (pair_given_right hk hw h4)

end IGBlueprint.Lib.N14_1FinTop
