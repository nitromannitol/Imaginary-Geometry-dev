import IGBlueprint.Lib.N69_4FinSeeFst
import IGBlueprint.Lib.N43_1FinPce
import IGBlueprint.Lib.N65_4FinVis
import IGBlueprint.Lib.N47_4FinVChd
import IGBlueprint.Lib.N69_1FinFld

/-!
# Node 69.4, `SeedStep`: the data near the seam

`Flat k b ρ`: near `0` the data are the two constants of a seam. `flat_ready`: every angle in `(-π/2, π/2]` can be launched there.
**`loc_world`**: near `0` the field and the lines with the angles `π/2` and `α` are those of a field with two constant heights, for which the
description of the second line in the pockets of the first one holds at every rational scale.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N65_1Fin (Agr side_legal sideWord)
open IGBlueprint.Lib.N62_6Fin (Together ball_world)
open InteractingSLE.Sec7.Lemma725RefFull (dilField)

variable {k ρ α : ℝ} {b : Steps}

/-- The height on the right of a seam. -/
def cR (k : ℝ) : ℝ := -lam k + π / 2 * chi k

/-- The height on the left of a seam. -/
def cL (k : ℝ) : ℝ := lam k - period k + π / 2 * chi k

/-- The two weights of the extreme line. -/
def wt (k : ℝ) : ℝ := π * chi k / lam k - 2

/-- The weight between the extreme line and the line with the angle `α`. -/
def dl (k α : ℝ) : ℝ := (π / 2 - α) * chi k / lam k

/-- Near `0` the data are the two constants of a seam. -/
def Flat (k : ℝ) (b : Steps) (ρ : ℝ) : Prop := ∀ y, |y| < ρ → y ≠ 0 → b.value y = if y < 0 then cL k else cR k

theorem flat_ready (hk : flowing k) (hb : b.valid) (hρ : 0 < ρ) (hf : Flat k b ρ) {φ : ℝ} (h1 : -(π / 2) < φ) (h2 : φ ≤ π / 2) :
    (turnW k (b.word k 0 0) φ).ready ∧ (b.word k 0 φ).ready := by
  have hl := lam_pos hk.1
  have hc := N65_1Fin.chi_pos hk
  have hw : (turnW k (b.word k 0 0) φ).ready := by
    refine ready_iff.2 ⟨turnW_ordered (N5_2.word_ordered b k 0 0) φ, fun s => ?_⟩
    rw [N65_4Fin.turnW_cum k _ φ s le_rfl]
    cases s
    · have h3 := N5_2Fin.cum_left_lim hk.1 hb 0 0 (le_refl (0:ℝ))
      have h4 : N5_2Fin.limL b.value (-0 + 0) = cL k := by
        rw [neg_zero, add_zero]
        refine N5_2Fin.limL_eq ?_
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.2 hρ) hρ)] with z h5 h6
        have h5' : z < 0 := h5
        rw [hf z (abs_lt.2 h6) h5'.ne, ite_eq_left h5']
      rw [h4, zero_mul, add_zero] at h3
      have h5 : (b.word k 0 0).cum .left 0 = -(cL k / lam k) - 1 := by field_simp; linarith
      rw [h5]
      show -2 < -(cL k / lam k) - 1 + -1 * (φ * chi k / lam k)
      have h6 : -(cL k / lam k) - 1 + -1 * (φ * chi k / lam k) = -2 + (3 * π / 2 - φ) * chi k / lam k := by
        unfold cL period; field_simp; ring
      rw [h6]
      have : 0 < (3 * π / 2 - φ) * chi k / lam k := div_pos (mul_pos (by linarith [Real.pi_pos]) hc) hl
      linarith
    · have h3 := N5_2Fin.cum_right_lim hk.1 hb 0 0 (le_refl (0:ℝ))
      have h4 : N5_2Fin.limR b.value (0 + 0) = cR k := by
        rw [add_zero]
        refine N5_2Fin.limR_eq ?_
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.2 hρ) hρ)] with z h5 h6
        have h5' : 0 < z := h5
        rw [hf z (abs_lt.2 h6) h5'.ne', ite_eq_right (not_lt.2 h5'.le)]
      rw [h4, zero_mul, add_zero] at h3
      have h5 : (b.word k 0 0).cum .right 0 = cR k / lam k - 1 := by field_simp; linarith
      rw [h5]
      show -2 < cR k / lam k - 1 + 1 * (φ * chi k / lam k)
      have h6 : cR k / lam k - 1 + 1 * (φ * chi k / lam k) = -2 + (π / 2 + φ) * chi k / lam k := by
        unfold cR; field_simp; ring
      rw [h6]
      have : 0 < (π / 2 + φ) * chi k / lam k := div_pos (mul_pos (by linarith) hc) hl
      linarith
  exact ⟨hw, N47_4Fin.ready_word hk.1 hb hw⟩

/-- Two constant heights, with a free value at `0`. -/
def twoS (l m r : ℝ) : Steps := ⟨fun y => if y < 0 then l else if y = 0 then m else r, {0}⟩

theorem twoS_valid (l m r : ℝ) : (twoS l m r).valid := by
  intro y hy
  have h0 : y ≠ 0 := by simpa [twoS] using hy
  rcases h0.lt_or_gt with h | h
  · filter_upwards [Iio_mem_nhds h] with z hz
    show (if z < 0 then l else _) = if y < 0 then l else _
    rw [ite_eq_left (show z < 0 from hz), ite_eq_left h]
  · filter_upwards [Ioi_mem_nhds h] with z hz
    have hz' : 0 < z := hz
    show (if z < 0 then l else if z = 0 then m else r) = if y < 0 then l else if y = 0 then m else r
    rw [ite_eq_right hz'.not_gt, ite_eq_right hz'.ne', ite_eq_right h.not_gt, ite_eq_right h.ne']

theorem twoS_flat (k m ρ : ℝ) : Flat k (twoS (cL k) m (cR k)) ρ := fun y _ h0 => by
  show (if y < 0 then cL k else if y = 0 then m else cR k) = _
  rw [ite_eq_right (c := y = 0) h0]

theorem wt_gt (hk : flowing k) : -2 < wt k := by
  have : 0 < π * chi k / lam k := div_pos (mul_pos Real.pi_pos (N65_1Fin.chi_pos hk)) (lam_pos hk.1)
  unfold wt; linarith

theorem dl_pos (hk : flowing k) (h : α < π / 2) : 0 < dl k α := div_pos (mul_pos (by linarith) (N65_1Fin.chi_pos hk)) (lam_pos hk.1)

theorem wt_dl (hk : flowing k) (h : -(π / 2) < α) : -2 < wt k - dl k α := by
  have hl := lam_pos hk.1
  have h1 : wt k - dl k α = -2 + (π / 2 + α) * chi k / lam k := by unfold wt dl; field_simp; ring
  have : 0 < (π / 2 + α) * chi k / lam k := div_pos (mul_pos (by linarith) (N65_1Fin.chi_pos hk)) hl
  rw [h1]; linarith

/-- The heights of the two constant data for the angle `φ`. -/
theorem twoS_heights (hk : flowing k) (m : ℝ) {φ : ℝ} (h1 : -(π / 2) < φ) (h2 : φ ≤ π / 2) : ∀ y ∉ ({0} : Set ℝ),
    (twoS (cL k) m (cR k)).value y + φ * chi k = (sideWord .right (wt k - dl k φ) (wt k + dl k φ)).heights k y := fun y hy => by
  have h0 : y ≠ 0 := hy
  have hl := lam_pos hk.1
  have hd : 0 ≤ dl k φ := div_nonneg (mul_nonneg (by linarith) (N65_1Fin.chi_pos hk).le) hl.le
  rw [side_heights h0 (wt_dl hk h1) (by linarith [wt_gt hk]), twoS_flat k m (|y| + 1) y (by linarith) h0]
  split_ifs
  · unfold cL wt dl period; field_simp; ring
  · unfold cR wt dl; field_simp; ring

/-- **The description of the two lines for the constant data.** -/
theorem two_world (hk : flowing k) (m : ℝ) (hα : α ∈ Ioo (-(π / 2)) (π / 2)) {G : HField → Curve} {E : Set HField}
    (hG : Eqv k (sideWord .right (wt k - dl k α) (dl k α - 2)) G E) : ∀ᵐ h ∂(twoS (cL k) m (cR k)).law, ∀ c : ℚ, ∀ hc : (0:ℝ) < c,
      Wo k G E (((twoS (cL k) m (cR k)).line k 0 (π / 2) h).map (dilation c)) (((twoS (cL k) m (cR k)).line k 0 α h).map (dilation c))
        (dilField hc (shift h (α * chi k))) := by
  set e := twoS (cL k) m (cR k) with he
  have hev : e.valid := twoS_valid _ _ _
  have hl := lam_pos hk.1
  have hπ := Real.pi_pos
  have h0 : dl k (π / 2) = 0 := by unfold dl; simp
  have f1 := first_line hk hev (π / 2) (flat_ready hk hev one_pos (twoS_flat k m 1) (by linarith) le_rfl).1
    (side_legal (s := .right) (wt_dl hk (by linarith)) (by rw [h0, add_zero]; exact wt_gt hk)).1 (finite_singleton 0) (twoS_heights hk m (by linarith) le_rfl)
  have f2 := first_line hk hev α (flat_ready hk hev one_pos (twoS_flat k m 1) hα.1 hα.2.le).1
    (side_legal (s := .right) (wt_dl hk hα.1) (by linarith [wt_gt hk, dl_pos hk hα.2])).1 (finite_singleton 0) (twoS_heights hk m hα.1 hα.2.le)
  rw [h0, sub_zero, add_zero] at f1
  have hw := flat_world hk (wt_gt hk) (wt_dl hk hα.1) (dl_pos hk hα.2) hG
  have hlaw : e.law.map (fun h => shift h (π / 2 * chi k)) = (sideWord .right (wt k) (wt k)).field k := by
    have ho := (side_legal (s := .right) (wt_gt hk) (wt_gt hk)).1
    have hp : paired k (e.word k 0 (π / 2)) = paired k (sideWord .right (wt k) (wt k)) := by
      refine N33_1FinBd.paired_eq_of_heights hk.1 (N5_2.word_ordered _ _ _ _) ho (finite_singleton 0) fun y hy => ?_
      have h1 := twoS_heights hk m (φ := π / 2) (by linarith) le_rfl y hy
      rw [h0, sub_zero, add_zero] at h1
      rw [← h1, N5_2Fin.heights_value hk.1 hev 0 _ hy (by rw [add_zero]; simpa [he, twoS] using hy), add_zero]
    rw [N43_1Fin.boundary_law hk.1 hev, ← N37_3.paired_snd hk.1 (N5_2.word_ordered _ _ _ _), hp, N37_3.paired_snd hk.1 ho]
  rw [← hlaw] at hw
  filter_upwards [f1, f2, ae_of_ae_map (f := fun h : HField => shift h (π / 2 * chi k)) (N42_1Fin.measurable_shift _).aemeasurable hw] with h a1 a2 a3 c hc
  have e1 : shift (shift h (π / 2 * chi k)) (-(dl k α * lam k)) = shift h (α * chi k) := by
    rw [N69_1Fin.sh_sh]; congr 1; unfold dl; field_simp; ring
  have := a3 c hc
  rw [e1] at this
  rw [a1.2, a2.2]; exact this

/-- **The data, the field and the two lines near a seam.** -/
theorem loc_world (hk : flowing k) (hb : b.valid) (hρ : 0 < ρ) (hf : Flat k b ρ) (hα : α ∈ Ioo (-(π / 2)) (π / 2)) {G : HField → Curve} {E : Set HField}
    (hG : Eqv k (sideWord .right (wt k - dl k α) (dl k α - 2)) G E) : ∀ᵐ h ∂b.law, ∃ (h' : HField) (L' E' : Curve), Agr (ball 0 (ρ / 2)) h h' ∧
      Together (ball 0 (ρ / 2)) (fst k b (π / 2) h).path L' ∧ Together (ball 0 (ρ / 2)) (fst k b α h).path E' ∧
        ∀ c : ℚ, ∀ hc : (0:ℝ) < c, Wo k G E (L'.map (dilation c)) (E'.map (dilation c)) (dilField hc (shift h' (α * chi k))) := by
  set e := twoS (cL k) (b.value 0) (cR k) with he
  have hev : e.valid := twoS_valid _ _ _
  have hπ := Real.pi_pos
  obtain ⟨T, h1, h2, h3, h4⟩ := ball_world hk hb hev (O := Ioo (-ρ) ρ) isOpen_Ioo (y₀ := 0) ⟨neg_lt_zero.2 hρ, hρ⟩ (fun y hy => by
      by_cases h0 : y = 0
      · rw [h0]; show _ = if (0:ℝ) < 0 then cL k else if (0:ℝ) = 0 then b.value 0 else cR k
        simp
      · rw [hf y (abs_lt.2 hy) h0, twoS_flat k (b.value 0) ρ y (abs_lt.2 hy) h0])
    (B := ball 0 (ρ / 2)) isOpen_ball isBounded_ball (fun z hz _ => by
      have h5 := closure_ball_subset_closedBall hz
      rw [mem_closedBall_zero_iff] at h5
      exact abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt (by linarith)))
  obtain ⟨r1, r1'⟩ := flat_ready hk hb hρ hf (φ := π / 2) (by linarith) le_rfl
  obtain ⟨r2, r2'⟩ := flat_ready hk hb hρ hf hα.1 hα.2.le
  have q1 := (flat_ready hk hev hρ (twoS_flat k (b.value 0) ρ) (φ := π / 2) (by linarith) le_rfl).2
  have q2 := (flat_ready hk hev hρ (twoS_flat k (b.value 0) ρ) hα.1 hα.2.le).2
  have g : ∀ φ, (turnW k (b.word k 0 0) φ).ready → ∀ᵐ h ∂b.law, (fst k b φ h).path = b.line k 0 φ h := fun φ hr => by
    refine (first_line hk hb φ hr (N5_2.word_ordered b k 0 φ) ((b.changes.finite_toSet).insert 0) fun y hy => ?_).mono fun h h5 => h5.1.trans h5.2.symm
    rw [mem_insert_iff, not_or] at hy
    rw [N5_2Fin.heights_value hk.1 hb 0 φ hy.1 (by rw [add_zero]; exact hy.2), add_zero]
  have hw := ae_of_ae_map h2.aemeasurable (h3.ae_le (two_world hk (b.value 0) hα hG))
  filter_upwards [g _ r1, g _ r2, h4 0 _ r1' q1, h4 0 _ r2' q2, hw] with h a1 a2 a3 a4 a5
  rw [a1, a2]
  exact ⟨_, _, _, h1 h, a3, a4, a5⟩

end IGBlueprint.Lib.N69_4Fin
