import IGBlueprint.Lib.N79_1RulLevPts
import IGBlueprint.Lib.N79_1RulCht
import IGBlueprint.Lib.N7_1Heights
import IGBlueprint.Lib.N9_8

/-!
# Node 79.1, `LevelStep`: the heights of the rule on the walls, and the places on the outer edge
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1Rul

open IGBlueprint

variable {p : PairParameters} {I : AnnularCut} {A : Curve} {second : Bool} {D : Chamber}

theorem lam_pos (hp : p.good) : 0 < lam p.q := div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)

theorem turn_pos : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity

theorem one_heights (q u v l r x : ℝ) : (⟨[(u,l)],[(v,r)]⟩ : Word).heights q x =
    if x < 0 then -lam q * (1 + if x < u then l else 0) else lam q * (1 + if v ≤ x then r else 0) := by
  rw [N7_1H.heights_eq]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rfl

/-- The word of the rule on the held line. -/
theorem word_rail (hp : p.good) (h0 : IsFirst I second D → ∀ e, 0 ≤ nearest I A D e) {e : Side} {x : ℝ} (hx : x ∈ e.ray)
    (h : IsFirst I second D → nearest I A D e < |x|) :
    (AnnularCut.word p second I A D).heights p.q x = railHeight p second e := by
  have hl := (lam_pos hp).ne'
  have e1 : ∀ l r : ℝ, (Word.adjacent l r).heights p.q x = e.select (-lam p.q * (1 + l)) (lam p.q * (1 + r)) := fun l r => by
    rw [Word.adjacent, one_heights]
    cases e
    · have h1 : x < 0 := by have : 0 < Side.left.sign * x := hx; simp only [Side.sign] at this; linarith
      simp [h1, Side.select]
    · have h1 : 0 < x := by have : 0 < Side.right.sign * x := hx; simp only [Side.sign] at this; linarith
      simp [h1.le, not_lt.2 h1.le, Side.select]
  unfold AnnularCut.word railHeight
  cases second
  · simp only [Bool.false_eq_true, ite_false]
    split_ifs with h2
    · have h3 := h ⟨rfl, h2⟩
      have h4 := h0 ⟨rfl, h2⟩ e
      rw [one_heights]
      unfold nearest at h3 h4
      cases e
      · have h1 : x < 0 := by have : 0 < Side.left.sign * x := hx; simp only [Side.sign] at this; linarith
        rw [abs_of_neg h1] at h3
        simp only [Side.sign, neg_one_mul, neg_lt_neg_iff] at h3
        rw [ite_eq_left h1, ite_eq_left h3]
        simp only [PairParameters.right, Side.select, ite_true]
        field_simp; ring
      · have h1 : 0 < x := by have : 0 < Side.right.sign * x := hx; simp only [Side.sign] at this; linarith
        rw [abs_of_pos h1] at h3
        simp only [Side.sign, one_mul] at h3
        rw [ite_eq_right (not_lt.2 h1.le), ite_eq_left h3.le]
        simp only [PairParameters.left, Side.select, reduceCtorEq, ite_false]
        field_simp; ring
    · unfold PairParameters.word
      rw [e1]
      cases e <;> simp only [PairParameters.left, PairParameters.right, PairParameters.swap, Side.select, reduceCtorEq, ite_true, ite_false] <;>
        field_simp <;> ring
  · simp only [ite_true]
    unfold PairParameters.word
    rw [e1]
    cases e <;> simp only [PairParameters.left, PairParameters.right, Side.select, reduceCtorEq, ite_true, ite_false] <;>
      field_simp <;> ring

theorem left_key {y : ℝ} (n : ℤ) (h1 : I.driver + fullTurn * n ≤ y) (h2 : y < I.driver + fullTurn * (n + 1)) :
    I.leftHeight p y = (-π * chi p.q / 2) + (if y - fullTurn * n < I.force then -lam p.q else lam p.q - p.r) - n * p.r := by
  have hT := turn_pos
  have h : ⌊(y - I.driver) / fullTurn⌋ = n := by
    rw [Int.floor_eq_iff, le_div_iff₀ hT, div_lt_iff₀ hT]
    constructor <;> linarith
  unfold AnnularCut.leftHeight
  simp only [h]

/-- The word of the rule on the inner edge. -/
theorem word_base (hp : p.good) (hs : I.separated) {e : Side} {x y : ℝ} (hx : x ∈ e.ray) (hy : y ∈ baseRange I second e)
    (h : second = false → IsFirst I second D ∧ |x| < nearest I A D e) :
    (AnnularCut.word p second I A D).heights p.q x = I.leftHeight p y + lift p second + chi p.q * (π / 2) := by
  have hl := (lam_pos hp).ne'
  have hT := turn_pos
  obtain ⟨s1, s2⟩ := hs
  cases second
  · obtain ⟨⟨-, h2⟩, h3⟩ := h rfl
    unfold AnnularCut.word
    unfold nearest at h3
    simp only [Bool.false_eq_true, ite_false, h2, ite_true, one_heights, lift, add_zero]
    cases e
    · have h1 : x < 0 := by have : 0 < Side.left.sign * x := hx; simp only [Side.sign] at this; linarith
      rw [abs_of_neg h1] at h3
      simp only [Side.sign, neg_one_mul, neg_lt_neg_iff] at h3
      simp only [baseRange, Bool.false_eq_true, ite_false, Side.select, ite_true] at hy
      rw [ite_eq_left h1, ite_eq_right (not_lt.2 h3.le), left_key 0 (by push_cast; linarith [hy.1]) (by push_cast; linarith [hy.2]),
        ite_eq_left (by push_cast; linarith [hy.2])]
      push_cast; ring
    · have h1 : 0 < x := by have : 0 < Side.right.sign * x := hx; simp only [Side.sign] at this; linarith
      rw [abs_of_pos h1] at h3
      simp only [Side.sign, one_mul] at h3
      simp only [baseRange, Bool.false_eq_true, ite_false, Side.select, reduceCtorEq] at hy
      rw [ite_eq_right (not_lt.2 h1.le), ite_eq_right (not_le.2 h3), left_key (-1) (by push_cast; linarith [hy.1]) (by push_cast; linarith [hy.2]),
        ite_eq_right (by push_cast; linarith [hy.1])]
      push_cast; ring
  · rw [word_rail (A := A) hp (fun h => absurd h.1 (by simp)) hx fun h => absurd h.1 (by simp)]
    simp only [railHeight, lift, ite_true]
    cases e
    · simp only [baseRange, ite_true, Side.select] at hy ⊢
      rw [left_key 0 (by push_cast; linarith [hy.1]) (by push_cast; linarith [hy.2]), ite_eq_right (by push_cast; linarith [hy.1])]
      push_cast; ring
    · simp only [baseRange, ite_true, Side.select, reduceCtorEq, ite_false] at hy ⊢
      rw [left_key 0 (by push_cast; linarith [hy.1]) (by push_cast; linarith [hy.2]), ite_eq_left (by push_cast; linarith [hy.2])]
      push_cast; ring

theorem word_ready (hp : p.good) (h0 : IsFirst I second D → ∀ e, 0 ≤ nearest I A D e) :
    (AnnularCut.word p second I A D).ready := by
  have hl := lam_pos hp
  have r1 : -2 < p.right := by have := div_pos hp.2.1 hl; unfold PairParameters.right; linarith
  have r2 : -2 < p.left := by have := div_pos (sub_pos.2 hp.2.2) hl; unfold PairParameters.left; linarith
  have r3 : -2 < p.swap.right := by have := div_pos (sub_pos.2 hp.2.2) hl; simp only [PairParameters.right, PairParameters.swap]; linarith
  have r4 : -2 < p.swap.left := by
    have := div_pos hp.2.1 hl; simp only [PairParameters.left, PairParameters.swap, sub_sub_cancel]; linarith
  have key : ∀ u v l r : ℝ, u ≤ 0 → 0 ≤ v → -2 < l → -2 < r → (⟨[(u,l)],[(v,r)]⟩ : Word).ready := fun u v l r hu hv hl hr => by
    refine ⟨⟨fun i j _ => ?_, fun i => ?_, fun i j _ => ?_, fun i => ?_⟩, fun h => ?_⟩
    · have e : i = j := Subsingleton.elim (α := Fin 1) i j
      rw [e]
    · have e : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
      rw [e]; exact hu
    · have e : i = j := Subsingleton.elim (α := Fin 1) i j
      rw [e]
    · have e : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
      rw [e]; exact hv
    · unfold InteractingSLE.ForceWord.ThresholdCondition at h
      rw [Finset.sum_filter, Finset.sum_filter] at h
      have e1 : ∀ f : Fin 1 → ℝ, ∑ i, f i = f 0 := fun f => Fin.sum_univ_one f
      rcases h with h | h
      · have h' : (if u = 0 then l else 0) ≤ -2 := (e1 _).symm.trans_le h
        split_ifs at h' <;> linarith
      · have h' : (if v = 0 then r else 0) ≤ -2 := (e1 _).symm.trans_le h
        split_ifs at h' <;> linarith
  unfold AnnularCut.word
  cases second
  · simp only [Bool.false_eq_true, ite_false]
    split_ifs with h2
    · have h3 := h0 ⟨rfl, h2⟩ .left
      have h4 := h0 ⟨rfl, h2⟩ .right
      unfold nearest at h3 h4
      simp only [Side.sign] at h3 h4
      exact key _ _ _ _ (by linarith) (by linarith) r1 r2
    · exact key _ _ _ _ le_rfl le_rfl r4 r3
  · exact key _ _ _ _ le_rfl le_rfl r2 r1

end IGBlueprint.Lib.N79_1Rul
