import IGBlueprint.Lib.N7_2FinLife
import MoT.Sk07Def

/-!
# 7.4, part A: the gap of the chord is a Bessel process

`Fwd`: the equations of the driver and of the force point of a chord with one force of weight `w - 2` at `0^±` (`runs_fwd`). From them the
normalized gap `|O - W|/γ` is the Bessel path of coefficient `w/k` from zero (`Fwd.bessel`), driven by `∓ B`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S07N4

/-- The driver `W` and the force point `O` on the side `s` of a chord with weight `ρ`, for all times. -/
structure Fwd (γ ρ : ℝ) (s : Side) (b W O : ℝ≥0 → ℝ) : Prop where
  contW : Continuous W
  contO : Continuous O
  zero : W 0 = 0 ∧ O 0 = 0
  side : ∀ t, 0 ≤ s.sign * (O t - W t)
  int : ∀ t : ℝ≥0, IntervalIntegrable (fun r : ℝ => (W r.toNNReal - O r.toNNReal)⁻¹) volume 0 t
  drive : ∀ t : ℝ≥0, W t = γ * b t + ∫ r in (0 : ℝ)..t, ρ / (W r.toNNReal - O r.toNNReal)
  force : ∀ t : ℝ≥0, O t = ∫ r in (0 : ℝ)..t, 2 / (O r.toNNReal - W r.toNNReal)
  null : volume {r : ℝ | 0 ≤ r ∧ W r.toNNReal = O r.toNNReal} = 0

theorem sign_mul_self (s : Side) : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]

theorem abs_eq_sign {s : Side} {x : ℝ} (h : 0 ≤ s.sign * x) : |x| = s.sign * x := by
  cases s
  · simp only [Side.sign] at h ⊢; rw [abs_of_nonpos (by linarith)]; ring
  · simp only [Side.sign] at h ⊢; rw [abs_of_nonneg (by linarith)]; ring

theorem legal_oneForce {s : Side} {ρ : ℝ} (hρ : -2 < ρ) {word : Word} (h : Sk07.OneForce s ρ word) : word.legal := by
  cases h with
  | one => exact Lib.N23_1.legal_one_of_side (mem_insert _ _) hρ
  | adjacent => cases s <;> simp only [Side.select, ite_true, reduceCtorEq, ite_false] <;> exact Lib.N7_1.legal_adj (by linarith) (by linarith)

/-- A path of the library with infinite lifetime solves the equations. -/
theorem fwd_of_path {γ : ℝ} (hγ : 0 < γ) {s : Side} {ρ : ℝ} {word : Word} (hword : Sk07.OneForce s ρ word) {a : Stage} {b : ℝ≥0 → ℝ}
    (hl : a.life = ⊤) (hf : a.toDrive.frozen word)
    (h : InteractingSLE.IsIntegratedSLEPath (γ ^ 2) word.xL word.xR word.ρL word.ρR a.W (fun i t => a.toDrive.left word i t)
      (fun i t => a.toDrive.right word i t) b a.life) : Fwd γ ρ s b a.W (a.V s 0) := by
  rw [hl] at h
  obtain ⟨h0, hL0, hR0, -, -, -, -, hLW, hWR, -, hiL, hiR, hW, hL, hR, hnL, hnR, -⟩ := h
  simp only [ENNReal.coe_lt_top, forall_true_left, true_and, Real.sqrt_sq hγ.le] at hLW hWR hiL hiR hW hL hR hnL hnR
  cases hword with
  | one =>
    cases s
    · let i : Fin (Word.one .left 0 ρ).left.length := ⟨0, by simp [Word.one, Side.select]⟩
      refine ⟨hf.1, hf.2.1 _ _, ⟨h0, hL0 i⟩, fun t => ?_, fun t => hiL t i, fun t => ?_, fun t => ?_, hnL i⟩
      · have := hLW t i
        change a.V .left 0 t ≤ a.W t at this
        simp only [Side.sign]; linarith
      · refine (hW t).trans ?_
        have e1 : (∑ j : Fin (Word.one .left 0 ρ).left.length, ∫ r in (0 : ℝ)..t,
            (Word.one .left 0 ρ).ρL j / (a.W r.toNNReal - a.toDrive.left (Word.one .left 0 ρ) j r.toNNReal)) =
            ∫ r in (0 : ℝ)..t, ρ / (a.W r.toNNReal - a.V .left 0 r.toNNReal) := Fin.sum_univ_one _
        have e2 : (∑ j : Fin (Word.one .left 0 ρ).right.length, ∫ r in (0 : ℝ)..t,
            (Word.one .left 0 ρ).ρR j / (a.W r.toNNReal - a.toDrive.right (Word.one .left 0 ρ) j r.toNNReal)) = 0 := Fin.sum_univ_zero _
        rw [e1, e2, add_zero]
      · refine (hL t i).trans ?_
        change (0 : ℝ) + _ = _
        rw [zero_add]; rfl
    · let i : Fin (Word.one .right 0 ρ).right.length := ⟨0, by simp [Word.one, Side.select]⟩
      refine ⟨hf.1, hf.2.1 _ _, ⟨h0, hR0 i⟩, fun t => ?_, fun t => hiR t i, fun t => ?_, fun t => ?_, hnR i⟩
      · have := hWR t i
        change a.W t ≤ a.V .right 0 t at this
        simp only [Side.sign]; linarith
      · refine (hW t).trans ?_
        have e1 : (∑ j : Fin (Word.one .right 0 ρ).right.length, ∫ r in (0 : ℝ)..t,
            (Word.one .right 0 ρ).ρR j / (a.W r.toNNReal - a.toDrive.right (Word.one .right 0 ρ) j r.toNNReal)) =
            ∫ r in (0 : ℝ)..t, ρ / (a.W r.toNNReal - a.V .right 0 r.toNNReal) := Fin.sum_univ_one _
        have e2 : (∑ j : Fin (Word.one .right 0 ρ).left.length, ∫ r in (0 : ℝ)..t,
            (Word.one .right 0 ρ).ρL j / (a.W r.toNNReal - a.toDrive.left (Word.one .right 0 ρ) j r.toNNReal)) = 0 := Fin.sum_univ_zero _
        rw [e1, e2, add_zero]
      · refine (hR t i).trans ?_
        change (0 : ℝ) + _ = _
        rw [zero_add]; rfl
  | adjacent =>
    have key : ∀ l r : ℝ, ∀ t : ℝ≥0, (∑ j : Fin (Word.adjacent l r).left.length, ∫ u in (0 : ℝ)..t,
            (Word.adjacent l r).ρL j / (a.W u.toNNReal - a.toDrive.left (Word.adjacent l r) j u.toNNReal)) =
            ∫ u in (0 : ℝ)..t, l / (a.W u.toNNReal - a.V .left 0 u.toNNReal) := fun l r t => Fin.sum_univ_one _
    have key' : ∀ l r : ℝ, ∀ t : ℝ≥0, (∑ j : Fin (Word.adjacent l r).right.length, ∫ u in (0 : ℝ)..t,
            (Word.adjacent l r).ρR j / (a.W u.toNNReal - a.toDrive.right (Word.adjacent l r) j u.toNNReal)) =
            ∫ u in (0 : ℝ)..t, r / (a.W u.toNNReal - a.V .right 0 u.toNNReal) := fun l r t => Fin.sum_univ_one _
    simp only [key, key'] at hW
    cases s
    · let i : Fin (Word.adjacent (Side.left.select ρ 0) (Side.left.select 0 ρ)).left.length := ⟨0, by simp [Word.adjacent]⟩
      refine ⟨hf.1, hf.2.1 _ _, ⟨h0, hL0 i⟩, fun t => ?_, fun t => hiL t i, fun t => ?_, fun t => ?_, hnL i⟩
      · have := hLW t i
        change a.V .left 0 t ≤ a.W t at this
        simp only [Side.sign]; linarith
      · simpa [Side.select] using hW t
      · refine (hL t i).trans ?_
        change (0 : ℝ) + _ = _
        rw [zero_add]; rfl
    · let i : Fin (Word.adjacent (Side.right.select ρ 0) (Side.right.select 0 ρ)).right.length := ⟨0, by simp [Word.adjacent]⟩
      refine ⟨hf.1, hf.2.1 _ _, ⟨h0, hR0 i⟩, fun t => ?_, fun t => hiR t i, fun t => ?_, fun t => ?_, hnR i⟩
      · have := hWR t i
        change a.W t ≤ a.V .right 0 t at this
        simp only [Side.sign]; linarith
      · simpa [Side.select] using hW t
      · refine (hR t i).trans ?_
        change (0 : ℝ) + _ = _
        rw [zero_add]; rfl

/-- The normalized gap. -/
def gap (γ : ℝ) (s : Side) (W O : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := s.sign * (O t - W t) / γ

theorem Fwd.bessel {γ w : ℝ} (hγ : 0 < γ) {s : Side} {b W O : ℝ≥0 → ℝ} (h : Fwd γ (w - 2) s b W O) :
    InteractingSLE.Bessel.IsBesselPath (w / γ ^ 2) 0 (fun t => -s.sign * b t) (gap γ s W O) := by
  have hg := hγ.ne'
  have hss := sign_mul_self s
  have hs0 : s.sign ≠ 0 := fun e => by simp [e] at hss
  have hinv : ∀ t, (gap γ s W O t)⁻¹ = -(s.sign * γ) * (W t - O t)⁻¹ := fun t => by
    rcases eq_or_ne (W t - O t) 0 with h0 | h0
    · have h1 : O t - W t = 0 := by linarith
      simp [gap, h0, h1]
    · have h1 : O t - W t ≠ 0 := fun e => h0 (by linarith)
      have : W t - O t = -(O t - W t) := by ring
      rw [gap, this]; field_simp; linear_combination (-1 : ℝ) * hss
  refine ⟨?_, fun t => div_nonneg (h.side t) hγ.le, ?_, fun t => ?_, fun t => ?_⟩
  · have := h.contW; have := h.contO; unfold gap; fun_prop
  · convert h.null using 5 with r
    simp only [gap, div_eq_zero_iff, mul_eq_zero, hs0, hg, false_or, or_false, sub_eq_zero]
    exact eq_comm
  · simp only [hinv]; exact (h.int t).const_mul _
  · have e1 := h.drive t
    have e2 := h.force t
    have i1 : ∫ r in (0 : ℝ)..t, (w - 2) / (W r.toNNReal - O r.toNNReal) =
        (w - 2) * ∫ r in (0 : ℝ)..t, (W r.toNNReal - O r.toNNReal)⁻¹ := by
      rw [← intervalIntegral.integral_const_mul]; simp only [div_eq_mul_inv]
    have i2 : ∫ r in (0 : ℝ)..t, 2 / (O r.toNNReal - W r.toNNReal) =
        -2 * ∫ r in (0 : ℝ)..t, (W r.toNNReal - O r.toNNReal)⁻¹ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ => ?_
      show _ = _
      rw [← neg_sub (W r.toNNReal), div_neg, div_eq_mul_inv]; ring
    have i3 : ∫ r in (0 : ℝ)..t, w / γ ^ 2 / gap γ s W O r.toNNReal =
        w / γ ^ 2 * (-(s.sign * γ)) * ∫ r in (0 : ℝ)..t, (W r.toNNReal - O r.toNNReal)⁻¹ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ => ?_
      show _ = _
      rw [div_eq_mul_inv, hinv]; ring
    rw [i1] at e1; rw [i2] at e2
    rw [i3, gap]
    rw [e1, e2]; field_simp; ring

/-- `O = 2 ∫ 1/(O - W)` in terms of the gap. -/
theorem Fwd.force_gap {γ ρ : ℝ} (hγ : 0 < γ) {s : Side} {b W O : ℝ≥0 → ℝ} (h : Fwd γ ρ s b W O) (t : ℝ≥0) :
    O t = 2 * s.sign / γ * ∫ r in (0 : ℝ)..t, (gap γ s W O r.toNNReal)⁻¹ := by
  rw [h.force t, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun r _ => ?_
  have hss := sign_mul_self s
  have hs0 : s.sign ≠ 0 := fun e => by simp [e] at hss
  show 2 / (O r.toNNReal - W r.toNNReal) = _
  rcases eq_or_ne (O r.toNNReal - W r.toNNReal) 0 with h0 | h0
  · simp [gap, h0]
  · have := hγ.ne'
    rw [gap]; field_simp

theorem gap_mul {γ : ℝ} (hγ : 0 < γ) (s : Side) (W O : ℝ≥0 → ℝ) (t : ℝ≥0) : O t - W t = s.sign * γ * gap γ s W O t := by
  have := hγ.ne'
  rw [gap]; field_simp; linear_combination (-(O t - W t)) * sign_mul_self s

end MoT.S07N4
