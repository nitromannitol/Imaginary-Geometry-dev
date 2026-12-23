import IGBlueprint.Lib.N51_2FinTip
import IGBlueprint.Lib.N51_2FinLcl
import IGBlueprint.Lib.N8_3FinRet
import IGBlueprint.Lib.N14_1Cum
import IGBlueprint.Lib.N6_5FinSame

/-!
# Node 51.2: the word at the first visit

At the first visit of `-x`, after a visit of `y ≥ 0`, a word with its marks in `[-x, y]` gives the chord of `gapW`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N51_2Fin

open IGBlueprint IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.LiftedFuture
open IGBlueprint.Lib.N16_1Fin (First ell)
open InteractingSLE.MartChar.RealFlow

variable {a : Stage} {t : ℝ≥0} {x y : ℝ}

theorem reword_chord {K : ℝ} (hK : 0 < K) {v : Word} (hf : N6_4Fin.Fine v a) (h : First a t x) (hy : Seen a t y)
    (hv : v.ordered) (hL : ∀ i, -x ≤ v.xL i) (hR : ∀ j, v.xR j ≤ y) :
    chordal K (a.reword v t) = chordal K (gapW (v.total .left) (ell a t) (v.total .right)) := by
  have hWt : a.toDrive.realDriver t = a.W t := by
    show a.W ((t : ℝ).toNNReal) = _
    rw [Real.toNNReal_coe]
  have hl : ∀ i, a.toDrive.left v i t - a.W t = 0 := fun i => by
    rw [hf.left i t, show (fun s => -a.toDrive.realDriver s) = -a.toDrive.realDriver from rfl,
      (h.img _).2 (by linarith [hL i]), hWt]
    ring
  have hr : ∀ i, a.toDrive.right v i t - a.W t = ell a t := fun i => by
    rw [hf.right i t, hy.img_eq h.good ⟨hv.2.2.2 i, hR i⟩, ell, hWt]
  have hE := h.ell_pos
  refine N14_1.chordal_eq_of_cum hK (N6_4Fin.reword_ordered hv hf t) (gap_ordered hE) ?_
  intro s r hr0
  cases s
  · rw [gap_left _ _ _ hr0]
    refine (N8_3Fin.cum_wd_left (w := v) (fun i => a.toDrive.left v i t - a.W t, fun i => a.toDrive.right v i t - a.W t) r).trans ?_
    simp only [hl, abs_zero, ite_eq_left hr0]
    rfl
  · rw [gap_right _ hE]
    refine (N8_3Fin.cum_wd_right (w := v) (fun i => a.toDrive.left v i t - a.W t, fun i => a.toDrive.right v i t - a.W t) r).trans ?_
    simp only [hr, abs_of_pos hE]
    split_ifs
    · rfl
    · exact Finset.sum_const_zero

/-- **The restart of a legal word.** -/
theorem restart_legal {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.legal) {S : PrefixStop} (hS : S.Valid) (hc0 : c0 ∉ S.hits)
    {R : Curve → SphereMap → Measure Curve → Prop}
    (hR : ∀ᵐ a ∂stageLaw K w, a.path ∈ S.live →
      R (S.cut a.path) (segChart (S.cut a.path)) (chordal K (segWord w (S.cut a.path)))) :
    IGBlueprint.Conditional ((chordal K w).restrict S.live) S.cut S.tail
      (fun c ν => ∃ U f ν', IsComp (half \ c.trace) U ∧ ChordChart f U c.finish pole ∧
        R c f ν' ∧ HasLawOn ν' (fun d => d.map f) ν) := by
  have hgood := N6_5Fin.ae_goodSt_legal hK hw
  refine restart_live hK hw.1 hS hgood hc0 (Λ := fun y => chordal K (segWord w y)) ?_ hR
  filter_upwards [hgood, N6_5Fin.ae_wordM_legal hK hw] with a ha hm hp
  have hpos : 0 < (hitE S a).toNNReal := ENNReal.toNNReal_pos (hitE_ne_zero hS hc0 ha) (hitE_lt_top hS ha hp).ne
  show chordal K (a.reword w (hitE S a).toNNReal) = chordal K (segWord w (S.cut a.path))
  rw [reword_eq_segWord w ha hm hpos, segment_hitE hS ha hp]

end IGBlueprint.Lib.N51_2Fin
