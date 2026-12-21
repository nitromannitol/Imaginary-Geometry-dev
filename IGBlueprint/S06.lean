import IGBlueprint.Ends
import IGBlueprint.Lib.N6_2Germ
import IGBlueprint.Lib.N6_1Final
import IGBlueprint.Lib.Koebe
import IGBlueprint.Lib.N6_3Hid
import IGBlueprint.Lib.N6_6Compose
import IGBlueprint.Lib.N6_4Hloc
import IGBlueprint.Lib.N6_3Root
import IGBlueprint.Lib.N4_5Completed
import IGBlueprint.Lib.N6_5Complete
import IGBlueprint.Lib.N3_2Orders

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 6.1. The constant depends only on variance and the two indicated bounds.
The same cut is used even if it is the killing point. -/
theorem n6_1 (q : ℝ) (hq : 0 < q) :
    (∀ (L : Boxes) (w v : Word) (δ : ℝ), L.comparison w v δ →
      Equivalent (L.stopped q w) (L.stopped q v)) ∧
    ∀ (n : ℕ) (B : ℝ), 0 < B → ∃ C : ℝ, 0 < C ∧
      ∀ (L : Boxes) (w v : Word) (δ : ℝ), L.comparison w v δ → w.limited n B → v.limited n B →
        tv (L.stopped q w) (L.stopped q v) ≤ C*δ := by
  obtain ⟨K, -, hK⟩ := IGBlueprint.Lib.Koebe.norm_ratio_sub_one_le
  exact IGBlueprint.Lib.N6_1.n6_1_of_distortion q hq hK

/-- 6.2. Arbitrarily early on the specified shore. -/
theorem n6_2 (k : ℝ) (w : Word) (s : Side) (hk : ordinary k) (hw : w.ready)
    (h : w.cum s 0 < avoid k) :
    ∀ᵐ c ∂chordal k w, ∀ ε : ℝ, 0 < ε →
      ∃ t ∈ Ioo (0 : ℝ) (min 1 ε), c.run t ∈ s.physicalRay := by
  exact IGBlueprint.Lib.N6_2Germ.n6_2_full k w s hk hw h

/-- 6.3. Completion under the sum is the same as under the average. -/
theorem n6_3 (k : ℝ) (w : Word) (hk : flowing k) (hw : w.legal) :
    EndTrivial (chordal k w) ∧ CommonGerm (twoEnds (chordal k w)) (endReference k w) := by
  exact Lib.N6_3Root.n6_3_of_completed
    (fun _ _ hk hw => Lib.N4_5Completed.conditional_completed_pocket hk hw)
    (fun q hq => (n6_1 q hq).1) (fun k a b hk ha hb => n3_2 k a b hk ha hb) k w hk hw

/-- 6.4. Change only a closed middle away from the genuine shore. -/
theorem n6_4 (k : ℝ) (s : Side) (w : Word) (b : ℝ) (hk : flowing k)
    (hw : w.ordered) (hl : ∀ r, 0 ≤ r → -2 < w.cum s r) (hb : -2 < b)
    (c d : Curve) (hc : Holder c s w) (hd : Holder d s w) (hm : SameEndsOff s c d) :
    HolderLaw k w s b c (holderDraw k w s b c) ∧
    HolderLaw k w s b d (holderDraw k w s b d) ∧
    CommonPart (holderDraw k w s b c) (holderDraw k w s b d) := by
  exact ⟨Lib.N6_4.holderLaw_holderDraw hk hw hl hb hc, Lib.N6_4.holderLaw_holderDraw hk hw hl hb hd,
    Lib.N6_4.commonPart_of_sameEnds hk hw hl hb hc hd hm
      fun E C D h1 h2 h3 h4 => Lib.N6_4.hloc_of hk hw hl hb hc hd E C D h1 h2 h3 h4⟩

/-- 6.5. J after reversal. Powers are computed with the *new* jumps. -/
theorem n6_5 (k : ℝ) (w : Word) (hk : flowing k) (hw : w.legal) (h : w.atMostOne) :
    ReversalByPowers k w := by
  exact Lib.N6_5.n6_5_of_inputs k w hk hw h
    n3_2 n6_3 n6_4
    (fun ρ w hw hl hr hρ ht {A B} hA hB =>
      Lib.N3_2.rectangle hk hw hl hr hρ ht hA hB)
    (fun r hpos hsort hcum =>
      External.Yu.one_sided_reversal k hk.1 hk.2.le r hpos hsort hcum)

/-- 6.6. Geometric chain rule applied to the reversed concatenation.
Each factor on the left is taken inside the holder component. -/
theorem n6_6 (k : ℝ) (w : Word) (hk : flowing k) (hw : w.ordered)
    (C Y : Curve) (hc : Holder C .right w) (hp : Pasted C Y .right)
    (hy : Holder Y .right w) :
    componentProduct k (changeEnds C) (changeEnds Y) w.right =
      sideTilt k w.right (changeEnds Y) / sideTilt k w.right (changeEnds C) := by
  exact Lib.N6_6.componentProduct_eq_of_witnesses k _ _ w.right
    (Lib.N6_6Compose.witnesses hw hc hp hy)

end IGBlueprint
