import IGBlueprint.Lib.N44_2FinTch
import IGBlueprint.Lib.N43_3FinRstVal
import IGBlueprint.Lib.N43_3FinReg

/-!
# Node 44.2, step `EdgeStep`: the terminal index of the first arc

`index_own`, `index_neg`, `index_big`: the terminal index is `1` if the first arc lands on its own side or at a point of negative
cumulative, and `0` at a point of large cumulative.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex Bornology
open scoped Real

namespace IGBlueprint.Lib.N44_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_3Fin IGBlueprint.Lib.N43_3Fin.Rst

variable {a : ArmInput} {E : Finset ℝ}

/-- The passage of the first arc. -/
abbrev psg (a : ArmInput) : Passage := Passage.ray hWin a.z (a.incoming .left) a.k (Side.θ .left)

theorem index_eq (h : Reg a E) {i : ℤ}
    (he : (a.contactGap .left) = -(π / 2 * chi a.k) + i * period a.k + (lam a.k - period a.k) - a.b.value a.x) : (psg a).terminalIndex a.x i := by
  obtain ⟨j, hj, hg⟩ := h.gap .left
  have hk := (dual_flowing h.big).1
  have h3 : (psg a).offset = -(π / 2 * chi a.k) := by
    show -(-(-1 : ℝ) * π / 2) * chi a.k - ((0 : ℤ) : ℝ) * _ = _
    push_cast; ring
  rw [show Side.left.opp.sign = 1 from rfl, one_mul, he, show (Passage.ray hWin a.z (a.incoming .left) a.k (Side.θ .left)).offset = _ from h3] at hg
  change _ = -(π / 2 * chi a.k) + j * period a.k + (lam a.k - period a.k) - a.b.value a.x at hg
  have h5 : ((i : ℝ) - j) * period a.k = 0 := by linarith
  have h6 : (0 : ℝ) < period a.k := by
    show 0 < 2 * π * chi a.k
    have := N43_1Fin.chi_pos hk; have := Real.pi_pos; positivity
  have h7 : (i : ℝ) = j := sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_right h6.ne')
  have h8 : i = j := by exact_mod_cast h7
  rw [h8]; exact hj

theorem x_off (h : Reg a E) : a.x ∉ a.w.breaks := fun h' => h.off .left (Finset.mem_union_left _ h')

/-- The first arc lands on its own side. -/
theorem index_own (h : Reg a E) (hx : a.x < 0) : (psg a).terminalIndex a.x 1 := by
  obtain ⟨c1, -, -⟩ := half_chi (a := a) (by linarith [h.big])
  have h1 : a.x ∈ Side.left.ray := by show 0 < (-1 : ℝ) * a.x; linarith
  have h2 : a.contactGap .left = -a.w.cum .left |a.x| * lam a.K := ite_eq_left h1
  have h3 : a.b.value a.x = -(-1 * lam a.K * (1 + a.w.cum .left |a.x|)) := value_unsigned (s := .left) h.ends.1.1 h1 (x_off h)
  refine index_eq h ?_
  rw [h2, h3]; push_cast
  linarith

theorem right_ray (hx : 0 < a.x) : a.x ∈ Side.right.ray ∧ a.land .left ∉ Side.left.ray :=
  ⟨by show 0 < (1 : ℝ) * a.x; linarith, fun h' => by
    have h1 : 0 < (-1 : ℝ) * a.x := h'
    linarith⟩

/-- The first arc lands on the other side, at a point of negative cumulative. -/
theorem index_neg (h : Reg a E) (hx : 0 < a.x) (hc : a.w.cum .right a.x < 0) : (psg a).terminalIndex a.x 1 := by
  obtain ⟨c1, -, -⟩ := half_chi (a := a) (by linarith [h.big])
  obtain ⟨h1, h1'⟩ := right_ray hx
  have hc' : a.w.cum .right |a.x| < 0 := by rwa [abs_of_pos hx]
  have h2 : a.contactGap .left = (2 + a.w.cum .right |a.x|) * lam a.K - 0 := by
    unfold ArmInput.contactGap; simp only; rw [ite_eq_right h1']
    show (2 + a.w.cum .right |a.x|) * lam a.K - (if a.w.cum .right |a.x| < 0 then 0 else period a.k) = _
    rw [ite_eq_left hc']
  have h3 : a.b.value a.x = -(1 * lam a.K * (1 + a.w.cum .right |a.x|)) := value_unsigned (s := .right) h.ends.1.1 h1 (x_off h)
  refine index_eq h ?_
  rw [h2, h3]; push_cast
  linarith

/-- The first arc lands on the other side, at a point of large cumulative. -/
theorem index_big (h : Reg a E) (hx : 0 < a.x) (hc : crit a.K < a.w.cum .right a.x) : (psg a).terminalIndex a.x 0 := by
  obtain ⟨c1, -, -⟩ := half_chi (a := a) (by linarith [h.big])
  obtain ⟨h1, h1'⟩ := right_ray hx
  have h0 : 0 ≤ crit a.K := by unfold crit; linarith [h.big]
  have hc' : ¬ a.w.cum .right |a.x| < 0 := by rw [abs_of_pos hx]; linarith
  have h2 : a.contactGap .left = (2 + a.w.cum .right |a.x|) * lam a.K - period a.k := by
    unfold ArmInput.contactGap; simp only; rw [ite_eq_right h1']
    show (2 + a.w.cum .right |a.x|) * lam a.K - (if a.w.cum .right |a.x| < 0 then 0 else period a.k) = _
    rw [ite_eq_right hc']
  have h3 : a.b.value a.x = -(1 * lam a.K * (1 + a.w.cum .right |a.x|)) := value_unsigned (s := .right) h.ends.1.1 h1 (x_off h)
  refine index_eq h ?_
  rw [h2, h3]; push_cast
  linarith

end IGBlueprint.Lib.N44_2Fin
