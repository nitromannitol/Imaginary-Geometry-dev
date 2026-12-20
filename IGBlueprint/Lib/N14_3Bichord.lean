import IGBlueprint.Lib.N14_3Recovery
import IGBlueprint.Lib.N14_1Kernel
import IGBlueprint.Lib.N5_3PairPatchKernel

/-!
# Node 14.3: strict reduction of bichord existence to the pair-law rectangle

This module keeps the entire conditional-law and bichord assembly strictly standard-only
(`propext`, `Classical.choice`, `Quot.sound`), isolating any external rectangle input:

* `two_angle_reads_of_rectangle`: given the holder rectangle identity for two legal words
  differing by `d > 0`, the two actual paths have the prescribed `ReadsSecond` conditional laws.
* `pair_reads_of_rectangle`: specialization to the common-field pair `(pathL k w, pathR k w)`
  at separation `d = 2λ`.
* `pairLaw_bichord_of_rectangle`: the common-field pair law `N14_1.pairLaw k w` is a `Bichord`
  given only its rectangle identity (avoiding the `κ = 4` branch).
* `n14_3_of_rectangles`: the frozen `14.3` conclusion from the two `κ = 2` rectangle identities.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N14_3

open IGBlueprint IGBlueprint.Lib.YuWays

/-- The two actual angle experiments have the prescribed conditional reads in either order,
from the holder rectangle identity alone. -/
theorem two_angle_reads_of_rectangle {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (hP : IsProbabilityMeasure P) (k d : ℝ) (hk : ordinary k) (hd : 0 < d) (w v : Word)
    (hw : w.legal) (hv : v.legal) (h : DiffBy k d w v)
    (hrect : ∀ {A B : Set Curve}, MeasurableSet A → MeasurableSet B →
      (∫⁻ c in A, holderDraw k v .right (d / lam k - 2) c B ∂chordal k w) =
        ∫⁻ y in B, holderDraw k w .left (d / lam k - 2) y A ∂chordal k v)
    (H : Ω → HField) (L R : Ω → Curve) (hL : PathOf k w P H L)
    (hR : PathOf k v P (fun ω => shift (H ω) (-d)) R) :
    Conditional P L (fun ω => (R ω, shift (H ω) (-d))) (ReadsSecond k .right v (d / lam k - 2)) ∧
      Conditional P R (fun ω => (L ω, H ω)) (ReadsSecond k .left w (d / lam k - 2)) := by
  let _ := hP
  obtain ⟨F, G, hF, hG, hFc, hFg, hGc, hGg, hFb, hGb⟩ :=
    N5_3.sampled_both_explicit hk hd hw hv h
  have hpair : (paired k w).map (fun z => (z.1, F z)) =
      (paired k v).map (fun z => (G z, z.1)) :=
    N5_3.sampled_pair_eq_of hk hw hv hFg hGg (fun hA hB => hrect hA hB)
  have hfull := N5_3.sampled_full_law hk hd hw hv h hF hG hFg hGg hFb hGb hpair
  exact N5_3.actual_reads_of_full_law hk hw hv hL hR hF hG hFc hGc hfull

/-- The common-field pair `(pathL k w, pathR k w)` satisfies both `ReadsSecond` conditional
laws at separating height `2λ` (weight `0`) given its rectangle identity. -/
theorem pair_reads_of_rectangle {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal)
    (hrect : ∀ {A B : Set Curve}, MeasurableSet A → MeasurableSet B →
      (∫⁻ c in A, holderDraw k (w.more 2 0) .right 0 c B ∂chordal k (w.more 0 2)) =
        ∫⁻ y in B, holderDraw k (w.more 0 2) .left 0 y A ∂chordal k (w.more 2 0)) :
    let P := (w.more 0 2).field k
    Conditional P (N14_1.pathL k w) (fun g => (N14_1.pathR k w g, shift g (-(2 * lam k))))
        (ReadsSecond k .right (w.more 2 0) 0) ∧
      Conditional P (N14_1.pathR k w) (fun g => (N14_1.pathL k w g, g))
        (ReadsSecond k .left (w.more 0 2) 0) := by
  intro P
  have hd : 0 < 2 * lam k := by
    have := N14_1.lam_pos' hk.1
    linarith
  have hw0 : 2 * lam k / lam k - 2 = 0 := by
    have := N14_1.lam_pos' hk.1
    field_simp
    ring
  have hrect' : ∀ {A B : Set Curve}, MeasurableSet A → MeasurableSet B →
      (∫⁻ c in A, holderDraw k (w.more 2 0) .right (2 * lam k / lam k - 2) c B
        ∂chordal k (w.more 0 2)) =
        ∫⁻ y in B, holderDraw k (w.more 0 2) .left (2 * lam k / lam k - 2) y A
          ∂chordal k (w.more 2 0) := by
    rw [hw0]
    exact hrect
  have h := two_angle_reads_of_rectangle P (N14_1.isProb_field w) k (2 * lam k) hk hd
    (w.more 0 2) (w.more 2 0)
    (N14_1.legal_more' hw (le_refl 0) zero_le_two)
    (N14_1.legal_more' hw zero_le_two (le_refl 0))
    (N14_1.diffBy_more k w) hrect' id (N14_1.pathL k w) (N14_1.pathR k w)
    (N14_1.pathOf_left hk.1 hw.1) (N14_1.pathOf_right hk.1 hw.1)
  rw [hw0] at h
  exact h

/-- The left `Bichord` conditional clause for `N14_1.pairLaw k w` from the left `ReadsSecond`
conditional law. -/
theorem pair_given_left_of_reads {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal)
    (hreads : Conditional ((w.more 0 2).field k) (N14_1.pathR k w)
      (fun g => (N14_1.pathL k w g, g)) (ReadsSecond k .left (w.more 0 2) 0)) :
    Given (N14_1.pairLaw k w) Prod.snd Prod.fst
      (fun y => shoreLaw k w (alongRay .left) y true false) := by
  obtain ⟨K2, hK2, hR2⟩ := hreads
  have hL := N14_1.measurable_pathL hk.1 hw.1
  have hR := N14_1.measurable_pathR hk.1 hw.1
  have hlawR : ((w.more 0 2).field k).map (N14_1.pathR k w) = chordal k (w.more 2 0) := by
    rw [← (N14_1.pair_marginals hk.1 hw.1).2, N14_1.pairLaw,
      Measure.map_map measurable_snd (hL.prodMk hR)]
    rfl
  have h1 := N14_1.given_fst hK2
  have h2 := N14_1.given_kernel_congr h1
    (K' := fun y => shoreLaw k w (alongRay .left) y true false) (by
      rw [hlawR] at hR2 ⊢
      filter_upwards [hR2, N14_1.ae_right_path hk hw] with R hRR hgood
      exact N14_1.holder_eq_shoreLaw hk.1 hw.1 hgood.1 hgood.2.1 hRR.1)
  exact N14_1.given_map (hL.prodMk hR) measurable_snd measurable_fst h2

/-- The right `Bichord` conditional clause for `N14_1.pairLaw k w` from the right `ReadsSecond`
conditional law. -/
theorem pair_given_right_of_reads {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal)
    (hreads : Conditional ((w.more 0 2).field k) (N14_1.pathL k w)
      (fun g => (N14_1.pathR k w g, shift g (-(2 * lam k))))
      (ReadsSecond k .right (w.more 2 0) 0)) :
    Given (N14_1.pairLaw k w) Prod.fst Prod.snd
      (fun x => shoreLaw k w x (alongRay .right) false true) := by
  obtain ⟨K1, hK1, hR1⟩ := hreads
  have hL := N14_1.measurable_pathL hk.1 hw.1
  have hR := N14_1.measurable_pathR hk.1 hw.1
  have hlawL : ((w.more 0 2).field k).map (N14_1.pathL k w) = chordal k (w.more 0 2) := by
    rw [← (N14_1.pair_marginals hk.1 hw.1).1, N14_1.pairLaw,
      Measure.map_map measurable_fst (hL.prodMk hR)]
    rfl
  have h1 := N14_1.given_fst hK1
  have h2 := N14_1.given_kernel_congr h1
    (K' := fun x => shoreLaw k w x (alongRay .right) false true) (by
      rw [hlawL] at hR1 ⊢
      filter_upwards [hR1, N14_1.ae_left_path hk hw] with L hLL hgood
      exact N14_1.holder_eq_shoreLaw_right hk.1 hw.1 hgood.1 hgood.2.1 hLL.1)
  exact N14_1.given_map (hL.prodMk hR) measurable_fst measurable_snd h2

/-- The common-field pair law is a `Bichord` given its holder rectangle identity. -/
theorem pairLaw_bichord_of_rectangle {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal)
    (hrect : ∀ {A B : Set Curve}, MeasurableSet A → MeasurableSet B →
      (∫⁻ c in A, holderDraw k (w.more 2 0) .right 0 c B ∂chordal k (w.more 0 2)) =
        ∫⁻ y in B, holderDraw k (w.more 0 2) .left 0 y A ∂chordal k (w.more 2 0)) :
    Bichord k w (N14_1.pairLaw k w) := by
  have h := pair_reads_of_rectangle hk hw hrect
  exact N14_1.pairLaw_bichord_of_conditionals hk hw
    (pair_given_left_of_reads hk hw h.2) (pair_given_right_of_reads hk hw h.1)

/-- Strict reduction of node 14.3 to the two `κ = 2` holder rectangle identities. -/
theorem n14_3_of_rectangles
    (hrect₁ : ∀ {A B : Set Curve}, MeasurableSet A → MeasurableSet B →
      (∫⁻ c in A, holderDraw 2 ((Word.one .right 1 1).more 2 0) .right 0 c B
        ∂chordal 2 ((Word.one .right 1 1).more 0 2)) =
        ∫⁻ y in B, holderDraw 2 ((Word.one .right 1 1).more 0 2) .left 0 y A
          ∂chordal 2 ((Word.one .right 1 1).more 2 0))
    (hrect₂ : ∀ {A B : Set Curve}, MeasurableSet A → MeasurableSet B →
      (∫⁻ c in A, holderDraw 2 ((Word.one .right 2 1).more 2 0) .right 0 c B
        ∂chordal 2 ((Word.one .right 2 1).more 0 2)) =
        ∫⁻ y in B, holderDraw 2 ((Word.one .right 2 1).more 0 2) .left 0 y A
          ∂chordal 2 ((Word.one .right 2 1).more 2 0)) :
    ∃ μ ν, Bichord 2 (.one .right 1 1) μ ∧ Bichord 2 (.one .right 2 1) ν ∧
      μ.map Prod.snd ≠ ν.map Prod.snd :=
  n14_3_of_pairLaws
    (pairLaw_bichord_of_rectangle ⟨by norm_num, by norm_num⟩
      (legal_one_right zero_le_one (by norm_num)) hrect₁)
    (pairLaw_bichord_of_rectangle ⟨by norm_num, by norm_num⟩
      (legal_one_right zero_le_two (by norm_num)) hrect₂)

end IGBlueprint.Lib.N14_3
