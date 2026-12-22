import IGBlueprint.Arrivals

/-! Node 27.1 (board draft, igc-c2), I-e step (e4), arithmetic half. For the ray passage
`Passage.ray U z γ k 0` the offset is `0`. With wall reading `m = e.sign * lam k` and target gap
`0`, the gap equation `0 = offset + j·period k + e.select (-λ) (λ - period k) - m` forces
`j = e.select 0 1`, since `period k ≠ 0` for flowing `k`. So the wall clause of `WallTrial` is
exactly `terminalIndex x (e.select 0 1)`: the passage lands at `x` with the carried argument tending
to `arg (x - pos) + j₀ · fullTurn`, where `j₀ = 0` on the left and `j₀ = 1` on the right. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N27_1

open IGBlueprint

theorem period_pos_flowing {k : ℝ} (hk : flowing k) : 0 < period k := by
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.2 hk.1
  have hsk := Real.sq_sqrt hk.1.le
  have hc : 0 < chi k := by
    change 0 < 2 / Real.sqrt k - Real.sqrt k / 2
    apply sub_pos.2
    apply (lt_div_iff₀ hs).2
    nlinarith [hk.2]
  exact mul_pos (by positivity : 0 < 2 * Real.pi) hc

theorem offset_ray (U : Window) (z : ℂ) (γ : Ray) (k : ℝ) : (Passage.ray U z γ k 0).offset = 0 := by
  simp [Passage.ray, Passage.fromRay, Passage.project, Passage.logLine]

theorem select_sub_sign (k : ℝ) (e : Side) :
    e.select (-lam k) (lam k - period k) - e.sign * lam k =
      -((e.select (0 : ℤ) 1 : ℤ) : ℝ) * period k := by
  cases e
  · show (if Side.left = Side.left then -lam k else lam k - period k) - (-1) * lam k =
      -(((if Side.left = Side.left then (0 : ℤ) else 1 : ℤ)) : ℝ) * period k
    rw [if_pos (rfl : Side.left = Side.left), if_pos (rfl : Side.left = Side.left)]
    push_cast
    ring
  · show (if Side.right = Side.left then -lam k else lam k - period k) - 1 * lam k =
      -(((if Side.right = Side.left then (0 : ℤ) else 1 : ℤ)) : ℝ) * period k
    have hne : Side.right ≠ Side.left := fun h => Side.noConfusion h
    rw [if_neg hne, if_neg hne]
    push_cast
    ring

/-- (e4), arithmetic half: the wall clause is a terminal index condition with a fixed index. -/
theorem wallGap_iff {k : ℝ} (hk : flowing k) {a : Passage} (ha : a.offset = 0) (x : ℝ) (e : Side) :
    a.wallGap k x (e.sign * lam k) e 0 ↔ a.terminalIndex x (e.select (0 : ℤ) 1) := by
  have hP : period k ≠ 0 := (period_pos_flowing hk).ne'
  constructor
  · rintro ⟨j, hj, hd⟩
    rw [ha, add_sub_assoc, select_sub_sign] at hd
    have h1 : ((j : ℝ) - ((e.select (0 : ℤ) 1 : ℤ) : ℝ)) * period k = 0 := by
      linear_combination -1 * hd
    have h2 : (j : ℝ) = ((e.select (0 : ℤ) 1 : ℤ) : ℝ) :=
      sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right hP)
    have h3 : j = e.select (0 : ℤ) 1 := by exact_mod_cast h2
    subst h3
    exact hj
  · intro h
    refine ⟨e.select (0 : ℤ) 1, h, ?_⟩
    rw [ha, add_sub_assoc, select_sub_sign]
    ring

/-- The wall clause of `wallSet`, in terminal index form. -/
theorem ray_wallGap_iff {k : ℝ} (hk : flowing k) (U : Window) (z : ℂ) (γ : Ray) (x : ℝ) (e : Side) :
    (Passage.ray U z γ k 0).wallGap k x (e.sign * lam k) e 0 ↔
      (Passage.ray U z γ k 0).terminalIndex x (e.select (0 : ℤ) 1) :=
  wallGap_iff hk (offset_ray U z γ k) x e

/-- The matched corridor word reads `k − 4` on the landing contacts. This lies in n5_4's window
`(crit k, avoid k)` exactly for flowing `k`. -/
theorem wall_reading_mem {k : ℝ} (hk : flowing k) : crit k < k - 4 ∧ k - 4 < avoid k := by
  unfold crit avoid
  constructor <;> linarith [hk.1, hk.2]

/-- Heights `λ(1 + (k − 4)) = λ − period k`: one full turn of the corridor lift against the wall
reading `λ` (the paper's target reading `s(λ − P)`). -/
theorem lam_one_add_wall {k : ℝ} (hk : 0 < k) : lam k * (1 + (k - 4)) = lam k - period k := by
  obtain ⟨s, hs0, rfl⟩ : ∃ s : ℝ, 0 < s ∧ k = s ^ 2 :=
    ⟨Real.sqrt k, Real.sqrt_pos.2 hk, (Real.sq_sqrt hk.le).symm⟩
  show Real.pi / Real.sqrt (s ^ 2) * (1 + (s ^ 2 - 4)) =
    Real.pi / Real.sqrt (s ^ 2) - 2 * Real.pi * (2 / Real.sqrt (s ^ 2) - Real.sqrt (s ^ 2) / 2)
  rw [Real.sqrt_sq hs0.le]
  have hs1 : s ≠ 0 := hs0.ne'
  field_simp
  try ring

end IGBlueprint.Lib.N27_1
