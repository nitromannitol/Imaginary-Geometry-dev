import IGBlueprint.Lib.N42_1FinWalkP
import IGBlueprint.Lib.StrongMarkovPrefix

/-!
# Node 42.1: an active piece stopped at time zero

`Reg.piece`, `Reg.piece0`, `Reg.pieceAll`: the piece of a regular stage up to any finite time.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin
open InteractingSLE.Certify2426 in
theorem reword_zero {v : Word} {a : Stage} (h : Reg v a) (hl : 0 < a.life) : a.reword v 0 = v := by
  have h1 := h.tr 0 (by simpa using hl)
  have hL : ∀ i, a.toDrive.left v i 0 - a.W 0 = v.xL i := fun i => by
    obtain ⟨x, hx, he⟩ := h1.1 i
    rw [h.zero, sub_zero, he ⟨le_rfl, le_rfl⟩]
    exact IsLeftForceImage.apply_zero hx
  have hR : ∀ i, a.toDrive.right v i 0 - a.W 0 = v.xR i := fun i => by
    obtain ⟨x, hx, he⟩ := h1.2 i
    rw [h.zero, sub_zero, he ⟨le_rfl, le_rfl⟩]
    exact IsRightForceImage.apply_zero hx
  unfold Stage.reword
  simp only [hL, hR]
  cases v with
  | mk l r =>
    show Word.mk (List.ofFn fun i => ((l.get i).1, (l.get i).2)) (List.ofFn fun i => ((r.get i).1, (r.get i).2)) = _
    simp only [Prod.mk.eta]
    exact congrArg₂ Word.mk (List.ofFn_get l) (List.ofFn_get r)

theorem zipChart_zero {v : Word} {a : Stage} (h : Reg v a) :
    EqOn (a.zipChart 0) id (closure half) := by
  have hW : Continuous a.toDrive.realDriver := h.fr.1.comp continuous_real_toNNReal
  have h0 : a.toDrive.realDriver 0 = 0 := by
    show a.W (Real.toNNReal 0) = 0
    rw [Real.toNNReal_zero, h.zero]
  have hu : ∀ z ∈ H, a.unzip 0 z = z := fun z hz =>
    InteractingSLE.fwdMapInv_zero_time hW h0 hz
  have hs := Classical.epsilon_spec (p := fun f : SphereMap => ContinuousOn f (closure half) ∧
    ∀ z ∈ H, f (pt z) = pt (a.unzip 0 z)) ⟨id, continuousOn_id, fun z hz => by rw [hu z hz]; rfl⟩
  have hh : EqOn (a.zipChart 0) id half := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hs.2 z hz).trans (by rw [hu z hz]; rfl)
  exact hh.of_subset_closure hs.1 continuousOn_id subset_closure le_rfl

theorem piece_id (k : ℝ) {v : Word} (hv : v.ordered) : Piece k v id (Curve.const (pt 0)) v := by
  refine ⟨geo_id, hv, ⟨∅, finite_empty, fun s x _ _ y he _ => ?_⟩,
    ⟨∅, finite_empty, fun s x hx _ he => ?_⟩, fun s x _ hm y he _ => ?_⟩
  · rw [realPt_inj he]
  · exact absurd (mem_const.1 he) (ray_ne hx)
  · rw [← realPt_inj he]
    exact hm

theorem Reg.piece0 (k : ℝ) {v : Word} (hv : v.ordered) {a : Stage} (h : Reg v a) (hl : 0 < a.life) :
    Piece k v (a.zipChart 0) (a.segment 0) (a.reword v 0) := by
  rw [reword_zero h hl, StrongMarkov.segment_zero h.gen]
  exact (piece_id k hv).congr (zipChart_zero h)

/-- **One active piece up to any finite time.** -/
theorem Reg.pieceAll {k : ℝ} (hk : flowing k) {v : Word} (hv : v.ordered) {a : Stage} (h : Reg v a)
    (hl : 0 < a.life) {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ a.life) :
    Piece k v (a.zipChart t) (a.segment t) (a.reword v t) := by
  rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ t) with h0 | h0
  · rw [← h0]
    exact h.piece0 k hv hl
  · exact h.piece hk hv h0 ht

end IGBlueprint.Lib.N42_1Fin
