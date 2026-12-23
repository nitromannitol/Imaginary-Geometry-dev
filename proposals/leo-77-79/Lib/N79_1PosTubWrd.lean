import IGBlueprint.Lib.N7_1Heights
import IGBlueprint.Lib.N14_1Cum
import IGBlueprint.Walk

/-!
# Step 1a of 79.1, part `TubeStep`: a word with three given heights on each side

The middle heights are those of the empty word. Only the heights next to 0 have to pass the threshold.
-/

set_option autoImplicit false
noncomputable section

open Set
open scoped Real

namespace IGBlueprint.Lib.N79_1Pos

open IGBlueprint

/-- Marks at 0, `u`, `v` with the cumulative weights `c`, 0, `e`. -/
def three (u v c e : ℝ) : Marks := [(0, c), (u, -c), (v, e)]

def tubeWord (L x₁ x₂ y₁ y₂ P₁ P₃ N₁ N₃ : ℝ) : Word :=
  ⟨three (-y₁) (-y₂) (-N₁ / L - 1) (-N₃ / L - 1), three x₁ x₂ (P₁ / L - 1) (P₃ / L - 1)⟩

/-- Only the marks at 0 count for the threshold (as `N11_4.ready_of_cum0`, which is not compiled in the common tree). -/
theorem ready_of_zero {w : Word} (hw : w.ordered) (h : ∀ s, -2 < w.cum s 0) : w.ready := by
  refine ⟨hw, ?_⟩
  rintro (h' | h')
  · refine absurd h' (not_le.2 ?_)
    rw [Finset.sum_filter]
    refine lt_of_lt_of_eq (h .left) (Finset.sum_congr rfl fun i _ => ?_)
    show (if |w.xL i| ≤ 0 then (w.left.get i).2 else 0) = if w.xL i = 0 then _ else 0
    simp only [abs_nonpos_iff]
    rfl
  · refine absurd h' (not_le.2 ?_)
    rw [Finset.sum_filter]
    refine lt_of_lt_of_eq (h .right) (Finset.sum_congr rfl fun i _ => ?_)
    show (if |w.xR i| ≤ 0 then (w.right.get i).2 else 0) = if w.xR i = 0 then _ else 0
    simp only [abs_nonpos_iff]
    rfl

variable {q x₁ x₂ y₁ y₂ P₁ P₃ N₁ N₃ : ℝ}

theorem tubeWord_ready (hx : 0 < x₁ ∧ x₁ < x₂) (hy : 0 < y₁ ∧ y₁ < y₂) {L : ℝ} (hL : 0 < L) (hP : -L < P₁) (hN : N₁ < L) :
    (tubeWord L x₁ x₂ y₁ y₂ P₁ P₃ N₁ N₃).ready := by
  have hx2 : 0 < x₂ := hx.1.trans hx.2
  have hy2 : 0 < y₂ := hy.1.trans hy.2
  refine ready_of_zero ⟨?_, ?_, ?_, ?_⟩ fun s => ?_
  · show Antitone fun i : Fin 3 => ((three (-y₁) (-y₂) (-N₁ / L - 1) (-N₃ / L - 1)).get i).1
    refine Fin.antitone_iff_succ_le.2 fun i => ?_
    fin_cases i
    · show -y₁ ≤ 0; linarith
    · show -y₂ ≤ -y₁; linarith
  · show ∀ i : Fin 3, ((three (-y₁) (-y₂) (-N₁ / L - 1) (-N₃ / L - 1)).get i).1 ≤ 0
    intro i
    fin_cases i
    · exact le_rfl
    · show -y₁ ≤ 0; linarith
    · show -y₂ ≤ 0; linarith
  · show Monotone fun i : Fin 3 => ((three x₁ x₂ (P₁ / L - 1) (P₃ / L - 1)).get i).1
    refine Fin.monotone_iff_le_succ.2 fun i => ?_
    fin_cases i
    · exact hx.1.le
    · exact hx.2.le
  · show ∀ i : Fin 3, 0 ≤ ((three x₁ x₂ (P₁ / L - 1) (P₃ / L - 1)).get i).1
    intro i
    fin_cases i
    · exact le_rfl
    · exact hx.1.le
    · exact hx2.le
  · rw [N14_1.cum_list']
    have h1 : -1 < P₁ / L := by rw [lt_div_iff₀ hL]; linarith
    have h2 : -1 < -N₁ / L := by rw [lt_div_iff₀ hL]; linarith
    cases s
    · show -2 < ((three (-y₁) (-y₂) (-N₁ / L - 1) (-N₃ / L - 1)).map fun p => if |p.1| ≤ 0 then p.2 else 0).sum
      simp [three, hy.1.ne', hy2.ne']; linarith
    · show -2 < ((three x₁ x₂ (P₁ / L - 1) (P₃ / L - 1)).map fun p => if |p.1| ≤ 0 then p.2 else 0).sum
      simp [three, hx.1.ne', hx2.ne']; linarith

theorem tubeWord_off {L x : ℝ} (h : x ∉ (tubeWord L x₁ x₂ y₁ y₂ P₁ P₃ N₁ N₃).breaks) :
    x ≠ 0 ∧ x ≠ x₁ ∧ x ≠ x₂ ∧ x ≠ -y₁ ∧ x ≠ -y₂ := by
  simp only [Word.breaks, tubeWord, three, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.toFinset_cons,
    List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false, not_or] at h
  tauto

theorem tubeWord_right (hq : 0 < q) (hx : 0 < x₁ ∧ x₁ < x₂) {x : ℝ} (h0 : 0 < x) :
    (tubeWord (lam q) x₁ x₂ y₁ y₂ P₁ P₃ N₁ N₃).heights q x = if x < x₁ then P₁ else if x < x₂ then lam q else P₃ := by
  have hL : 0 < lam q := div_pos Real.pi_pos (Real.sqrt_pos.2 hq)
  rw [N7_1H.heights_eq, ite_eq_right (not_lt.2 h0.le)]
  show lam q * (1 + ((three x₁ x₂ (P₁ / lam q - 1) (P₃ / lam q - 1)).map fun m => if m.1 ≤ x then m.2 else 0).sum) = _
  simp only [three, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0.le, ite_true]
  rcases lt_or_ge x x₁ with h1 | h1
  · rw [ite_eq_right (not_le.2 h1), ite_eq_right (not_le.2 (h1.trans hx.2)), ite_eq_left h1]; field_simp; ring
  · rw [ite_eq_left h1, ite_eq_right (not_lt.2 h1)]
    rcases lt_or_ge x x₂ with h2 | h2
    · rw [ite_eq_right (not_le.2 h2), ite_eq_left h2]; ring
    · rw [ite_eq_left h2, ite_eq_right (not_lt.2 h2)]; field_simp; ring

theorem tubeWord_left (hq : 0 < q) (hy : 0 < y₁ ∧ y₁ < y₂) {x : ℝ} (h0 : x < 0) (h1 : x ≠ -y₁) (h2 : x ≠ -y₂) :
    (tubeWord (lam q) x₁ x₂ y₁ y₂ P₁ P₃ N₁ N₃).heights q x = if -y₁ < x then N₁ else if -y₂ < x then -lam q else N₃ := by
  have hL : 0 < lam q := div_pos Real.pi_pos (Real.sqrt_pos.2 hq)
  rw [N7_1H.heights_eq, ite_eq_left h0]
  show -lam q * (1 + ((three (-y₁) (-y₂) (-N₁ / lam q - 1) (-N₃ / lam q - 1)).map fun m => if x < m.1 then m.2 else 0).sum) = _
  simp only [three, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0, ite_true]
  rcases lt_or_gt_of_ne h1 with h3 | h3
  · rw [ite_eq_left h3, ite_eq_right (not_lt.2 h3.le)]
    rcases lt_or_gt_of_ne h2 with h4 | h4
    · rw [ite_eq_left h4, ite_eq_right (not_lt.2 h4.le)]; field_simp; ring
    · rw [ite_eq_right (not_lt.2 h4.le), ite_eq_left h4]; ring
  · rw [ite_eq_right (not_lt.2 h3.le), ite_eq_right (not_lt.2 (by linarith)), ite_eq_left h3]; field_simp; ring

end IGBlueprint.Lib.N79_1Pos
