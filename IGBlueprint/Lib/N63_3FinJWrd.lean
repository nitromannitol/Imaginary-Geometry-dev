import IGBlueprint.Lib.N63_3FinJLin
import IGBlueprint.Lib.N63_1FinPth

/-!
# Node 63.3: the word of a boundary line near the landing

`lhv`: the height of the outward data of the bare word on the side `e`, with the angle `s.θ + n * (2 * π)`. `lnw_cum`: the weight of the line near a point of
the side `e`. **`lnw_legal`**: a line which starts on the side `e` and whose height there is between the two critical heights has a legal word.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib

/-- The height of the line data on the side `e`. -/
def lhv (K : ℝ) (s e : Side) (n : ℤ) : ℝ :=
  e.sign * (lam (dual K) - 3 * period (dual K) / 4) - s.sign * (period (dual K) / 4) + n * period (dual K)

theorem lhv_val {K : ℝ} (hK : narrow K) (s e : Side) (n : ℤ) {z : ℝ} (hz : 0 < e.sign * z) :
    (Word.bare.outerSteps K).value z + (s.θ + n * (2 * π)) * chi (dual K) = lhv K s e n := by
  rw [out_val hK e hz]
  have h3 : π * chi (dual K) = period (dual K) / 2 := by unfold period; ring
  unfold lhv Side.θ
  linear_combination (-s.sign / 2 + 2 * n) * h3

/-- The weight of step data at a point where they are constant. -/
theorem cum_line {b : Steps} {k : ℝ} (hk : flowing k) (hv : b.valid) (q : Side) {y φ t V : ℝ} (ht : 0 < q.sign * t) (h : ∀ᶠ z in 𝓝 (t + y), b.value z = V) :
    (b.word k y φ).cum q |t| = q.sign * (V + φ * chi k) / lam k - 1 := by
  have hl : 0 < lam k := N62_7Fin.lam_pos hk
  have h1 := N5_2Fin.cum_out (k := k) hk.1 hv y φ q (abs_nonneg t)
  have h2 : q.sign * |t| = t := by
    cases q
    · simp only [Side.sign] at ht ⊢; rw [abs_of_neg (by linarith)]; ring
    · simp only [Side.sign] at ht ⊢; rw [abs_of_pos (by linarith)]; ring
  have h3 : N5_2Fin.outL b.value q (t + y) = V := by
    cases q
    · exact N5_2Fin.limL_eq (nhdsWithin_le_nhds h)
    · exact N5_2Fin.limR_eq (nhdsWithin_le_nhds h)
  rw [h2, h3] at h1
  have hs := sgn_mul q
  rw [← h1, eq_sub_iff_add_eq, eq_div_iff hl.ne']
  linear_combination (-(lam k * (1 + (b.word k y φ).cum q |t|))) * hs

/-- **The weight of the line** at the points of the side `e`. -/
theorem lnw_cum {K : ℝ} (hK : narrow K) (s e q : Side) (n : ℤ) {x y : ℝ} (hx : 0 < e.sign * x) (hq : 0 < q.sign * (x - y)) :
    ∀ᶠ t in 𝓝 (x - y), 0 < q.sign * t ∧ (lnw K y (s.θ + n * (2 * π))).cum q |t| = q.sign * lhv K s e n / lam (dual K) - 1 := by
  have h1 : ∀ᶠ t in 𝓝 (x - y), 0 < q.sign * t := (isOpen_lt continuous_const (by fun_prop : Continuous fun t : ℝ => q.sign * t)).mem_nhds hq
  have h2 : ∀ᶠ t in 𝓝 (x - y), 0 < e.sign * (t + y) :=
    (isOpen_lt continuous_const (by fun_prop : Continuous fun t : ℝ => e.sign * (t + y))).mem_nhds (by show 0 < e.sign * (x - y + y); rwa [sub_add_cancel])
  filter_upwards [h1, h2] with t a b
  refine ⟨a, ?_⟩
  have h3 : ∀ᶠ z in 𝓝 (t + y), (Word.bare.outerSteps K).value z = (Word.bare.outerSteps K).value (t + y) := by
    filter_upwards [(isOpen_lt continuous_const (by fun_prop : Continuous fun z : ℝ => e.sign * z)).mem_nhds b] with z hz
    rw [out_val hK e hz, out_val hK e b]
  rw [← lhv_val hK s e n b]
  exact cum_line (N56_9Fin.flowing_dual hK.1) (N47_2Fin.outerSteps_valid K .bare) q a h3

/-- **The word of the line is legal.** -/
theorem lnw_legal {K : ℝ} (hK : narrow K) (s e : Side) (n : ℤ) {y : ℝ} (hy : 0 < e.sign * y) (h1 : -lam (dual K) < e.opp.sign * lhv K s e n)
    (h2 : e.opp.sign * lhv K s e n < lam (dual K)) : (lnw K y (s.θ + n * (2 * π))).legal := by
  have hk := N56_9Fin.flowing_dual hK.1
  have hP := per_pos hK
  have hP2 := per_lt hK
  refine N63_1Fin.legal_of hk.1 (N47_2Fin.outerSteps_valid K .bare) (F := {-y}) (finite_singleton _) fun q t ht hF => ?_
  have h0 : t + y ≠ 0 := fun h => hF (by rw [mem_singleton_iff]; linarith)
  have hs : e.opp.sign = -e.sign := by cases e <;> simp [Side.opp, Side.sign]
  have he := sgn_mul e
  by_cases h3 : 0 < e.sign * (t + y)
  · rw [lhv_val hK s e n h3]
    rw [hs] at h1 h2
    cases e <;> cases q <;> simp only [Side.sign] at h1 h2 ⊢ <;> linarith
  · have h4 : 0 < e.opp.sign * (t + y) := by
      rw [hs]
      rcases lt_or_gt_of_ne (mul_ne_zero (sign_ne e) h0) with h | h
      · linarith
      · exact absurd h h3
    rw [lhv_val hK s e.opp n h4]
    -- the point is beyond the origin, seen from the root
    have h5 : q = e.opp := by
      cases e <;> cases q <;> simp only [Side.sign, Side.opp] at * <;> first | rfl | (exfalso; linarith)
    subst h5
    unfold lhv at h1 ⊢
    generalize lam (dual K) = l at *
    generalize period (dual K) = P at *
    cases e <;> cases s <;> simp only [Side.sign, Side.opp] at h1 ⊢
    all_goals
      rcases lt_trichotomy n 0 with h | h | h
      · have h' : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
        nlinarith
      · subst h; push_cast at *; linarith
      · have h' : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        nlinarith

end IGBlueprint.Lib.N63_3Fin
