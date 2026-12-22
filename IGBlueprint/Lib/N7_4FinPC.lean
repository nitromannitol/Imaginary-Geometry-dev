import IGBlueprint.Lib.N7_4FinO

/-!
# Node 7.4: constant words

`cum_const`: the cumulatives of a word read from heights which are constant on a ray. `cum_oword`: the
word of the second line launched at `0`, for a word with constant cumulatives. `cum_pocket`: the word
read in a pocket from heights with an added constant.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N7_3Fin (sign_opp sign_ne)

variable {k : ℝ} {s : Side} {w : Word}

/-- The heights of a word with constant cumulatives. -/
theorem ray_heights (hw : w.ordered) (hr : Raywise w) {d : Side} {x : ℝ} (hx : 0 < d.sign * x)
    (hm : x ∉ w.marks) : w.heights k x = d.sign * lam k * (1 + w.cum d 0) := by
  rw [N14_1.heights_of_unmarked_cum hw k hm]
  cases d
  · rw [ite_eq_left (by simp only [Side.sign] at hx; linarith), hr .left _ (abs_nonneg _)]
    simp only [Side.sign, neg_mul, one_mul]
  · rw [ite_eq_right (by simp only [Side.sign] at hx; linarith), hr .right _ (abs_nonneg _)]
    simp only [Side.sign, one_mul]

/-- Heights which are constant on a ray give constant cumulatives. -/
theorem cum_const (hk : 0 < k) {b : ℝ → ℝ} (hb : Stp b) {d : Side} {A : ℝ} {S : Set ℝ} (hS : S.Finite)
    (h : ∀ y ∉ S, 0 < d.sign * y → b y = d.sign * lam k * (1 + A)) {r : ℝ} (hr : 0 ≤ r) :
    (wdOf k b 0).cum d r = A := by
  obtain ⟨z, h1, h2, h3⟩ := ((near_word hk hb 0 d hr).and
    ((sgn_fin d 0 r hS).and self_mem_nhdsWithin)).exists
  have hz : 0 < z := lt_of_le_of_lt hr h3
  have h4 : 0 < d.sign * (d.sign * z + 0) := by
    rw [add_zero, ← mul_assoc, N7_3Fin.sign_sq, one_mul]; exact hz
  rw [h _ h2 h4] at h1
  have := mul_left_cancel₀ (mul_ne_zero (sign_ne d) (lam_pos hk).ne') h1
  linarith

theorem hh_div (hk : 0 < k) (s : Side) : hh k s / lam k = -(s.sign * (k / 2)) := by
  unfold hh
  rw [lp_eq hk, div_eq_iff (lam_pos hk).ne']
  ring

/-- **The word of the second line launched at `0`.** -/
theorem cum_oword (hk : 0 < k) (hw : w.ordered) (hr : Raywise w) (s d : Side) {r : ℝ} (h0 : 0 ≤ r) :
    (oword k s w 0).cum d r = w.cum d 0 - d.sign * s.sign * (k / 2) := by
  rw [oword_eq]
  refine cum_const hk (stp_up w) (N5_2Fin.finite_marks w) (fun y hy hd => ?_) h0
  rw [ray_heights hw hr hd hy, show hh k s = hh k s / lam k * lam k from
    (div_mul_cancel₀ _ (lam_pos hk).ne').symm, hh_div hk]
  linear_combination (s.sign * (k / 2) * lam k) * (N7_3Fin.sign_sq d)

theorem raywise_oword (hk : 0 < k) (hw : w.ordered) (hr : Raywise w) (s : Side) :
    Raywise (oword k s w 0) := fun d r h0 => by
  rw [cum_oword hk hw hr s d h0, cum_oword hk hw hr s d le_rfl]

/-- The heights of the two lines differ by a constant. -/
theorem heights_oword (hk : 0 < k) (hw : w.ordered) (hr : Raywise w) (s : Side) {x : ℝ}
    (h1 : x ∉ w.marks) (h2 : x ∉ (oword k s w 0).marks) :
    (oword k s w 0).heights k x = w.heights k x + hh k s := by
  have ho : (oword k s w 0).ordered := N5_2.word_ordered _ _ _ _
  rw [N14_1.heights_of_unmarked_cum hw k h1, N14_1.heights_of_unmarked_cum ho k h2,
    cum_oword hk hw hr s _ (abs_nonneg _), cum_oword hk hw hr s _ (abs_nonneg _),
    hr .left _ (abs_nonneg _), hr .right _ (abs_nonneg _),
    show hh k s = hh k s / lam k * lam k from (div_mul_cancel₀ _ (lam_pos hk).ne').symm, hh_div hk]
  split_ifs <;> simp only [Side.sign] <;> ring

/-- **The word read in a pocket**, on the side of the pocket and on the other side. -/
theorem cum_pocket (hk : 0 < k) (hw : w.ordered) (hr : Raywise w) {c : Curve} {q : Pocket} (h : q.ofChord c)
    (t : ℝ) {r : ℝ} (h0 : 0 ≤ r) :
    (wdOf k (fun y => q.pocketHeights w k y + t) 0).cum q.side r = w.cum q.side 0 + q.side.sign * (t / lam k) ∧
      (wdOf k (fun y => q.pocketHeights w k y + t) 0).cum q.side.opp r = -2 - q.side.sign * (t / lam k) := by
  have hl := (lam_pos hk).ne'
  have hst := (stp_pocket h w k).add t
  have ht : t = t / lam k * lam k := (div_mul_cancel₀ _ hl).symm
  have hsq := N7_3Fin.sign_sq q.side
  constructor
  · refine cum_const hk hst (N5_3Fin.preimage_finite h w) (fun y hy hd => ?_) h0
    have hray : y ∈ q.side.ray := hd
    have h1 : q.atReal y ∉ w.marks := fun hm => hy (.inr ⟨hray, hm⟩)
    have h2 : 0 < q.side.sign * q.atReal y := (N5_3Fin.coord_base h hray).2.2
    unfold Pocket.pocketHeights
    rw [ite_eq_left hray, ray_heights hw hr h2 h1]
    conv_lhs => rw [ht]
    linear_combination (-(t / lam k) * lam k) * hsq
  · refine cum_const hk hst finite_empty (fun y _ hd => ?_) h0
    have hray : y ∉ q.side.ray := fun hm => by
      have : 0 < q.side.sign * y := hm
      rw [sign_opp] at hd
      linarith
    unfold Pocket.pocketHeights
    rw [ite_eq_right hray, sign_opp]
    conv_lhs => rw [ht]
    linear_combination (-(t / lam k) * lam k) * hsq

end IGBlueprint.Lib.N7_4Fin
