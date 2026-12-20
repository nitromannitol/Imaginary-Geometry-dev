import IGBlueprint.Lib.N14_1Cum

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N5_3
open IGBlueprint IGBlueprint.Lib

/-- Normalize a word without changing any cumulative, with strict order
of all retained force positions on each physical side. -/
theorem strict_word {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.legal) :
    ∃ v : Word, v.legal ∧ (∀ s r, v.cum s r = w.cum s r) ∧
      v.left.Pairwise (fun a b => b.1 < a.1) ∧ v.right.Pairwise (fun a b => a.1 < b.1) := by
  obtain ⟨ho,hc,_⟩ := N7_1N.norm_word hk hw.1
  refine ⟨N7_1N.fw k w,⟨ho,fun s r hr => by rw [hc]; exact hw.2 s r hr⟩,hc,?_,?_⟩
  · rw [List.pairwise_iff_get]
    intro i j hij
    change (N7_1N.fw k w).xL j < (N7_1N.fw k w).xL i
    rw [N5_2.word_xL]
    exact InteractingSLE.Theorem14.GW0.flowLineXL_lt _ _ _ hij
  · rw [List.pairwise_iff_get]
    intro i j hij
    change (N7_1N.fw k w).xR i < (N7_1N.fw k w).xR j
    rw [N5_2.word_xR]
    exact InteractingSLE.Theorem14.GW0.flowLineXR_lt _ _ _ hij

theorem readsWord_congr {w v : Word} (h : ∀ s r, 0 ≤ r → w.cum s r = v.cum s r)
    (p : Pocket) (u : Word) (b : ℝ) : p.readsWord w u b ↔ p.readsWord v u b := by
  have he : p.read w = p.read v := funext fun x => h _ _ (abs_nonneg _)
  unfold Pocket.readsWord
  rw [he]

theorem holderLaw_congr {w v : Word} (h : ∀ s r, 0 ≤ r → w.cum s r = v.cum s r)
    (k : ℝ) (s : Side) (b : ℝ) (c : Curve) (P : Measure Curve) :
    HolderLaw k w s b c P ↔ HolderLaw k v s b c P := by
  unfold HolderLaw
  simp only [readsWord_congr h]

theorem holderDraw_congr {w v : Word} (h : ∀ s r, 0 ≤ r → w.cum s r = v.cum s r)
    (k : ℝ) (s : Side) (b : ℝ) (c : Curve) : holderDraw k w s b c = holderDraw k v s b c := by
  unfold holderDraw
  congr 1
  funext P
  exact propext (holderLaw_congr h k s b c P)

end IGBlueprint.Lib.N5_3
