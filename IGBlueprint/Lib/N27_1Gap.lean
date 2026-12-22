import IGBlueprint.Lib.N27_1Hyp

/-! Node 27.1 (board draft, igc-c2), step A6 bookkeeping: for the angle-zero ray the passage
offset is zero. Then a zero gap against the constant wall `e.sign * λ` means exactly a
terminal index of 1 for a right landing and 0 for a left one. These are the "+λ wall, −λ wall"
of the frozen docstring. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

theorem period_pos' {k : ℝ} (hk : flowing k) : 0 < period k := by
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.2 hk.1
  have hsk := Real.sq_sqrt hk.1.le
  have hc : 0 < chi k := by
    change 0 < 2 / Real.sqrt k - Real.sqrt k / 2
    apply sub_pos.2
    apply (lt_div_iff₀ hs).2
    nlinarith [hk.2]
  exact mul_pos (by positivity : 0 < 2 * Real.pi) hc

theorem ray_offset (U : Window) (z : ℂ) (γ : Ray) (k : ℝ) :
    (Passage.ray U z γ k 0).offset = 0 := by
  simp [Passage.ray, Passage.fromRay, Passage.logLine, Passage.project]

/-- The zero-gap condition of `WallTrial` as a terminal index. -/
theorem wallGap_ray_iff {k : ℝ} (hk : flowing k) (U : Window) (z : ℂ) (γ : Ray) (x : ℝ)
    (e : Side) :
    (Passage.ray U z γ k 0).wallGap k x (e.sign * lam k) e 0 ↔
      (Passage.ray U z γ k 0).terminalIndex x (e.select 0 1) := by
  have hP := (period_pos' hk).ne'
  unfold Passage.wallGap
  rw [ray_offset]
  have hlS : Side.left.select (-lam k) (lam k - period k) = -lam k := rfl
  have hrS : Side.right.select (-lam k) (lam k - period k) = lam k - period k := rfl
  have hlI : Side.left.select (0 : ℤ) 1 = 0 := rfl
  have hrI : Side.right.select (0 : ℤ) 1 = 1 := rfl
  have hl1 : Side.left.sign = -1 := rfl
  have hr1 : Side.right.sign = 1 := rfl
  constructor
  · rintro ⟨j, hj, hd⟩
    cases e with
    | left =>
      rw [hlS, hl1] at hd
      rw [hlI]
      have h2 : (j : ℝ) * period k = 0 := by linear_combination -hd
      have h3 : (j : ℝ) = 0 := (mul_eq_zero.1 h2).resolve_right hP
      have hj0 : j = 0 := by exact_mod_cast h3
      rw [← hj0]
      exact hj
    | right =>
      rw [hrS, hr1] at hd
      rw [hrI]
      have h2 : ((j : ℝ) - 1) * period k = 0 := by linear_combination -hd
      have h3 : (j : ℝ) = 1 := by linarith [(mul_eq_zero.1 h2).resolve_right hP]
      have hj1 : j = 1 := by exact_mod_cast h3
      rw [← hj1]
      exact hj
  · intro h
    refine ⟨e.select 0 1, h, ?_⟩
    cases e with
    | left => rw [hlS, hl1, hlI]; push_cast; ring
    | right => rw [hrS, hr1, hrI]; push_cast; ring

end IGBlueprint.Lib.N27_1
