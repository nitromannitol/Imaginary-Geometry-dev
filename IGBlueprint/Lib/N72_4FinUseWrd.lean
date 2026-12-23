import IGBlueprint.Lib.N72_4FinUseRst
import IGBlueprint.Lib.N72_5FinWrd
import IGBlueprint.Lib.N8_4FinRel

/-!
# Node 72.4, the restarts: the words

`tw h h' a b` has one mark on each side. `nw` is the word which is read in the half disc of radius `r`: the marks `a`, `b` moved by `x ↦ ee (x/r)`, and no
mark on the right if `b` is not in the disc. `nw_heights`: marks and heights agree in the common chart `x ↦ (r/2) x`, `x ↦ ee (x/2)`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin.Use

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_5Fin (ee marks_side)

/-- One mark on each side. -/
def tw (h h' a b : ℝ) : Word := ⟨[(a, h)], [(b, h')]⟩

/-- The word in the half disc. -/
def nw (h h' r a b : ℝ) : Word := ⟨[(ee (a/r), h)], [if b < r then (ee (b/r), h') else (0, 0)]⟩

variable {h h' r a b : ℝ}

theorem ee_zero : ee 0 = 0 := by simp [ee]

theorem tw_zero : tw h h' 0 0 = .adjacent h h' := rfl

theorem nw_zero (hr : 0 < r) : nw h h' r 0 0 = .adjacent h h' := by
  simp [nw, Word.adjacent, hr, ee_zero]

theorem nw_left (hb : r ≤ b) : nw h h' r 0 b = .adjacent h 0 := by
  simp [nw, Word.adjacent, not_lt.2 hb, ee_zero]

theorem tw_ordered (ha : a ≤ 0) (hb : 0 ≤ b) : (tw h h' a b).ordered := by
  refine (N8_4Fin.ordered_iff _).2 fun s => ?_
  cases s
  · exact ⟨List.pairwise_singleton _ _, fun m hm => by
      have : m = (a, h) := List.mem_singleton.1 hm
      subst this; show 0 ≤ (-1 : ℝ) * a; linarith⟩
  · exact ⟨List.pairwise_singleton _ _, fun m hm => by
      have : m = (b, h') := List.mem_singleton.1 hm
      subst this; show 0 ≤ (1 : ℝ) * b; linarith⟩

theorem tw_cum_left (x : ℝ) : (tw h h' a b).cum .left x = if |a| ≤ x then h else 0 := by
  rw [N61_1.cum_eq]; simp [tw, Word.atSide, Side.select]

theorem tw_cum_right (x : ℝ) : (tw h h' a b).cum .right x = if |b| ≤ x then h' else 0 := by
  rw [N61_1.cum_eq]; simp [tw, Word.atSide, Side.select]

theorem tw_ready (hh : -2 < h) (hh' : -2 < h') (ha : a ≤ 0) (hb : 0 ≤ b) : (tw h h' a b).ready := by
  refine N42_1Fin.ready_iff.2 ⟨tw_ordered ha hb, fun s => ?_⟩
  cases s
  · rw [tw_cum_left]; split_ifs <;> linarith
  · rw [tw_cum_right]; split_ifs <;> linarith

/-- The new word is again of this form. -/
theorem nw_eq : nw h h' r a b = tw h (if b < r then h' else 0) (ee (a/r)) (if b < r then ee (b/r) else 0) := by
  unfold nw tw; split_ifs <;> rfl

theorem ee_nonneg {t : ℝ} (h : 0 ≤ t) : 0 ≤ ee t := div_nonneg h (by positivity)
theorem ee_nonpos {t : ℝ} (h : t ≤ 0) : ee t ≤ 0 := div_nonpos_of_nonpos_of_nonneg h (by positivity)

theorem nw_ready (hr : 0 < r) (hh : -2 < h) (hh' : -2 < h') (ha : a ≤ 0) (hb : 0 ≤ b) : (nw h h' r a b).ready := by
  rw [nw_eq]
  refine tw_ready hh (by split_ifs <;> linarith) (ee_nonpos (div_nonpos_of_nonpos_of_nonneg ha hr.le)) ?_
  split_ifs
  · exact ee_nonneg (div_nonneg hb hr.le)
  · exact le_rfl

theorem tw_marks {x : ℝ} : x ∈ (tw h h' a b).marks ↔ x = 0 ∨ x = a ∨ x = b := by
  rw [marks_side]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨s, c, hc⟩
    cases s
    · exact Or.inl (congrArg Prod.fst (List.mem_singleton.1 hc))
    · exact Or.inr (congrArg Prod.fst (List.mem_singleton.1 hc))
  · rintro (rfl | rfl)
    · exact ⟨.left, h, List.mem_singleton_self _⟩
    · exact ⟨.right, h', List.mem_singleton_self _⟩

/-- `ee` is increasing on `(-1, 1)`. -/
theorem ee_mono : StrictMonoOn ee (Ioo (-1) 1) := by
  intro x hx y hy hxy
  unfold ee
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h1 : x * y < 1 := by
    have h2 : |x| < 1 := abs_lt.2 hx
    have h3 : |y| < 1 := abs_lt.2 hy
    calc x * y ≤ |x * y| := le_abs_self _
      _ = |x| * |y| := abs_mul _ _
      _ < 1 := by nlinarith [abs_nonneg x, abs_nonneg y]
  nlinarith

theorem ee_iff {x y : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (hy : y ∈ Ioo (-1 : ℝ) 1) : ee x = ee y ↔ x = y :=
  ⟨fun h => ee_mono.injOn hx hy h, fun h => by rw [h]⟩

/-- The heights of a word with one mark on each side. -/
theorem tw_heights (k : ℝ) (ha : a ≤ 0) (hb : 0 ≤ b) {x : ℝ} (hx : x ∉ (tw h h' a b).marks) :
    (tw h h' a b).heights k x = if x < 0 then -lam k * (1 + if x < a then h else 0) else lam k * (1 + if b < x then h' else 0) := by
  have h0 : x ≠ 0 ∧ x ≠ a ∧ x ≠ b := by
    rw [tw_marks] at hx; push Not at hx; exact hx
  have hm : ∀ s, ∀ m ∈ (tw h h' a b).atSide s, m.1 ≠ x := fun s m hm e => hx (marks_side.2 (Or.inr ⟨s, m.2, by rw [← e]; exact hm⟩))
  by_cases h1 : x < 0
  · have e : Side.left.sign * x = -x := by show (-1 : ℝ) * x = -x; ring
    rw [ite_eq_left h1, N7_3Fin.heights_cum (tw_ordered ha hb) .left (by rw [e]; linarith) (hm _), tw_cum_left, abs_of_nonpos ha, e]
    have e2 : Side.left.sign = -1 := rfl
    rw [e2]
    have e3 : -a ≤ -x ↔ x < a := ⟨fun h => lt_of_le_of_ne (by linarith) h0.2.1, fun h => by linarith⟩
    simp only [e3]; ring
  · have h3 : 0 < x := lt_of_le_of_ne (not_lt.1 h1) (Ne.symm h0.1)
    have e : Side.right.sign * x = x := by show (1 : ℝ) * x = x; ring
    rw [ite_eq_right h1, N7_3Fin.heights_cum (tw_ordered ha hb) .right (by rw [e]; exact h3) (hm _), tw_cum_right, abs_of_nonneg hb, e]
    have e2 : Side.right.sign = 1 := rfl
    rw [e2]
    have e3 : b ≤ x ↔ b < x := ⟨fun h => lt_of_le_of_ne h (Ne.symm h0.2.2), fun h => h.le⟩
    simp only [e3]; ring

/-- **Marks and heights agree in the common chart.** -/
theorem nw_match (hr : 0 < r) (ha : a ≤ 0) (har : -r < a) (hb : 0 ≤ b) (k : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    (r * x ∈ (tw h h' a b).marks ↔ ee x ∈ (nw h h' r a b).marks) ∧
      (r * x ∉ (tw h h' a b).marks → (tw h h' a b).heights k (r * x) = (nw h h' r a b).heights k (ee x)) := by
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  have ha1 : a / r ∈ Ioo (-1 : ℝ) 1 := ⟨by rw [lt_div_iff₀ hr]; linarith, (div_nonpos_of_nonpos_of_nonneg ha hr.le).trans_lt one_pos⟩
  have e0 : r * x = 0 ↔ ee x = 0 := by
    rw [show (ee x = 0 ↔ ee x = ee 0) by rw [ee_zero], ee_iff hx h0]; simp [hr.ne']
  have ea : r * x = a ↔ ee x = ee (a/r) := by
    rw [ee_iff hx ha1, eq_div_iff hr.ne', mul_comm]
  have hm : r * x ∈ (tw h h' a b).marks ↔ ee x ∈ (nw h h' r a b).marks := by
    rw [nw_eq, tw_marks, tw_marks, e0, ea]
    split_ifs with hbr
    · have hb1 : b / r ∈ Ioo (-1 : ℝ) 1 := ⟨by have := div_nonneg hb hr.le; linarith, (div_lt_one hr).2 hbr⟩
      rw [ee_iff hx hb1, eq_div_iff hr.ne', mul_comm x r]
    · have : r * x ≠ b := fun e => hbr (by rw [← e]; nlinarith [hx.2])
      tauto
  refine ⟨hm, fun hn => ?_⟩
  have hn' := fun h => hn (hm.2 h)
  rw [tw_heights k ha hb hn]
  rw [nw_eq] at hn' ⊢
  have hb' : 0 ≤ if b < r then ee (b/r) else 0 := by
    split_ifs
    · exact ee_nonneg (div_nonneg hb hr.le)
    · exact le_rfl
  rw [tw_heights k (ee_nonpos (div_nonpos_of_nonpos_of_nonneg ha hr.le)) hb' hn']
  have k0 : r * x < 0 ↔ ee x < 0 := by
    rw [show (ee x < 0 ↔ ee x < ee 0) by rw [ee_zero], ee_mono.lt_iff_lt hx h0]
    exact ⟨fun h => by by_contra hc; nlinarith [not_lt.1 hc], fun h => by nlinarith⟩
  have k1 : r * x < a ↔ ee x < ee (a/r) := by rw [ee_mono.lt_iff_lt hx ha1, lt_div_iff₀ hr, mul_comm]
  simp only [k0, k1]
  refine if_congr Iff.rfl rfl ?_
  congr 2
  by_cases hbr : b < r
  · have hb1 : b / r ∈ Ioo (-1 : ℝ) 1 := ⟨by have := div_nonneg hb hr.le; linarith, (div_lt_one hr).2 hbr⟩
    simp only [hbr, ite_true]
    refine if_congr ?_ rfl rfl
    rw [ee_mono.lt_iff_lt hb1 hx, div_lt_iff₀ hr, mul_comm]
  · simp only [hbr, ite_false]
    rw [ite_eq_right (by have := hx.2; push Not; nlinarith [not_lt.1 hbr]), ite_self]

end IGBlueprint.Lib.N72_4Fin.Use
