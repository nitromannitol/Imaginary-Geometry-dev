import IGBlueprint.S08Data
import IGBlueprint.S06
import IGBlueprint.Lib.N14_1Cum
import IGBlueprint.Lib.N61_1W
import IGBlueprint.Lib.N9_8D

/-!
# Node 8.1, words whose marks move

Positions of a word as an array, cumulatives read off the positions, and the comparison of node 6.1
between a word and a word whose marks moved inside small boxes.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N8_1Fin

open IGBlueprint

theorem position_get (w : Word) (s : Side) (i : Fin (w.atSide s).length) :
    position w s i = ((w.atSide s).get i).1 := by
  simp [position]

theorem position_ge (w : Word) (s : Side) {i : ℕ} (hi : (w.atSide s).length ≤ i) :
    position w s i = 0 := by
  rw [position, List.getD_eq_default _ _ hi]

theorem lt_of_position {w : Word} {s : Side} {i : ℕ} (h : position w s i ≠ 0) :
    i < (w.atSide s).length := by
  by_contra hn
  exact h (position_ge w s (not_lt.1 hn))

theorem mem_sites_of {w : Word} {s : Side} {i : ℕ} (h : position w s i ≠ 0) :
    position w s i ∈ w.sites s := by
  have hi := lt_of_position h
  rw [position_get w s ⟨i, hi⟩]
  exact ⟨_, List.get_mem _ _⟩

/-- The sign of a position. -/
theorem position_sign {w : Word} (hw : w.ordered) (s : Side) (i : ℕ) :
    0 ≤ s.sign * position w s i := by
  rcases lt_or_ge i (w.atSide s).length with hi | hi
  · rw [position_get w s ⟨i, hi⟩]
    cases s
    · have := hw.2.1 ⟨i, hi⟩
      show 0 ≤ (-1 : ℝ) * (w.xL ⟨i, hi⟩)
      linarith
    · have := hw.2.2.2 ⟨i, hi⟩
      show 0 ≤ (1 : ℝ) * (w.xR ⟨i, hi⟩)
      linarith
  · rw [position_ge w s hi, mul_zero]

theorem position_ray {w : Word} (hw : w.ordered) {s : Side} {i : ℕ} (h : position w s i ≠ 0) :
    position w s i ∈ s.ray := by
  refine lt_of_le_of_ne (position_sign hw s i) (Ne.symm (mul_ne_zero ?_ h))
  cases s <;> simp [Side.sign]

theorem marks_position {w : Word} {x : ℝ} (hx : x ∈ w.marks) :
    x = 0 ∨ ∃ s i, position w s i = x := by
  rcases hx with h | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact .inl h
  · exact .inr ⟨.left, i, position_get w .left i⟩
  · exact .inr ⟨.right, i, position_get w .right i⟩

theorem cum_range (w : Word) (s : Side) (r : ℝ) : w.cum s r =
    ∑ i ∈ Finset.range ((w.atSide s).map Prod.snd).length,
      if |position w s i| ≤ r then ((w.atSide s).map Prod.snd).getD i 0 else 0 := by
  rw [List.length_map, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [position_get]
  simp

theorem cum_congr {w v : Word} {s : Side} {r r' : ℝ}
    (h : (v.atSide s).map Prod.snd = (w.atSide s).map Prod.snd)
    (hp : ∀ i, |position w s i| ≤ r ↔ |position v s i| ≤ r') : w.cum s r = v.cum s r' := by
  rw [cum_range, cum_range, h]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [hp i]

/-- The boxes of radius `δ` about the points of a finite set. -/
def boxOf (S : Finset ℝ) (δ : ℝ) : Boxes := ⟨S.card, fun i => S.equivFin.symm i, fun _ => δ⟩

theorem mem_boxOf {S : Finset ℝ} {δ : ℝ} {p : Sph} : p ∈ (boxOf S δ).union ↔
    p ∈ closure half ∧ p ≠ pole ∧ ∃ a ∈ S, ‖value p - (a : ℂ)‖ ≤ δ := by
  constructor
  · rintro ⟨h1, h2, i, hi⟩
    exact ⟨h1, h2, _, (S.equivFin.symm i).2, hi⟩
  · rintro ⟨h1, h2, a, ha, h⟩
    refine ⟨h1, h2, S.equivFin ⟨a, ha⟩, ?_⟩
    show ‖value p - ((S.equivFin.symm (S.equivFin ⟨a, ha⟩) : ℝ) : ℂ)‖ ≤ δ
    simpa using h

theorem realPt_mem_boxOf {S : Finset ℝ} {δ x : ℝ} :
    realPt x ∈ (boxOf S δ).union ↔ ∃ a ∈ S, |x - a| ≤ δ := by
  rw [mem_boxOf]
  have h (a : ℝ) : ‖value (realPt x) - (a : ℂ)‖ = |x - a| := by
    show ‖(x : ℂ) - (a : ℂ)‖ = _
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  simp only [h]
  exact ⟨fun h => h.2.2, fun h => ⟨N9_8.realPt_mem_closure_half x, OnePoint.coe_ne_infty _, h⟩⟩

/-- **The comparison of node 6.1 for a small motion inside boxes.** -/
theorem compare {w v : Word} (hw : w.ready) (hv : v.ready)
    (hsnd : ∀ s, (v.atSide s).map Prod.snd = (w.atSide s).map Prod.snd)
    (h0 : ∀ s i, position w s i = 0 ↔ position v s i = 0) {S : Finset ℝ} {δ η : ℝ}
    (hδ : 0 < δ) (hη : 0 ≤ η) (hηδ : η ≤ δ / 4)
    (hS : ∀ a ∈ S, a ≠ 0 ∧ ∃ s i, position w s i = a)
    (hsep : ∀ a ∈ S, ∀ b, (b = 0 ∨ ∃ s i, position w s i = b) → a ≠ b → 3 * δ < |a - b|)
    (hcl : ∀ s i, position v s i = position w s i ∨
      (position w s i ∈ S ∧ |position v s i - position w s i| ≤ η)) :
    (boxOf S δ).comparison w v (η / δ) := by
  have habs : ∀ a ∈ S, 3 * δ < |a| := fun a ha => by
    simpa using hsep a ha 0 (.inl rfl) (hS a ha).1
  have hconf : ∀ x, (x = 0 ∨ ∃ s i, position w s i = x) → ∀ a ∈ S, |x - a| ≤ 3 * δ → x = a := by
    intro x hx a ha hle
    by_contra hne
    have := hsep a ha x hx (Ne.symm hne)
    rw [abs_sub_comm] at this
    linarith
  have hηδ' : η / δ * δ = η := div_mul_cancel₀ _ hδ.ne'
  refine ⟨⟨fun i => ⟨hδ, ?_⟩, fun i j hij => ?_⟩, by positivity, ?_, hw, hv, ?_, ?_, ?_, ?_⟩
  · have := habs _ (S.equivFin.symm i).2
    show δ < |((S.equivFin.symm i : S) : ℝ)|
    linarith
  · show δ + δ < |((S.equivFin.symm i : S) : ℝ) - (S.equivFin.symm j : S)|
    have := hsep _ (S.equivFin.symm i).2 _ (.inr (hS _ (S.equivFin.symm j).2).2)
      (fun h => hij (S.equivFin.symm.injective (Subtype.ext h)))
    linarith
  · rw [div_le_iff₀ hδ]; linarith
  · intro x hx i hi
    have := hconf x (marks_position hx) _ (S.equivFin.symm i).2 (le_trans hi (by
      show δ ≤ 3 * δ; linarith))
    show |x - ((S.equivFin.symm i : S) : ℝ)| ≤ η / δ * δ
    rw [this, sub_self, abs_zero, hηδ']
    exact hη
  · intro x hx i hi
    show |x - ((S.equivFin.symm i : S) : ℝ)| ≤ η / δ * δ
    have hi' : |x - ((S.equivFin.symm i : S) : ℝ)| ≤ δ := hi
    set a := ((S.equivFin.symm i : S) : ℝ) with ha
    have haS : a ∈ S := (S.equivFin.symm i).2
    rw [hηδ']
    rcases marks_position hx with rfl | ⟨s, j, rfl⟩
    · have := habs a haS
      rw [zero_sub, abs_neg] at hi'
      linarith
    · rcases hcl s j with h | ⟨hm, h⟩
      · rw [h] at hi' ⊢
        rw [hconf _ (.inr ⟨s, j, rfl⟩) a haS (by linarith), sub_self, abs_zero]
        exact hη
      · have h3 : |position w s j - a| ≤ 3 * δ := by
          have := abs_sub_le (position w s j) (position v s j) a
          rw [abs_sub_comm (position w s j) (position v s j)] at this
          linarith
        rw [← hconf _ (.inr ⟨s, j, rfl⟩) a haS h3]
        exact h
  · intro s
    refine cum_congr (hsnd s) fun i => ?_
    simp only [abs_nonpos_iff]
    exact h0 s i
  · intro s x hx hxL
    refine cum_congr (hsnd s) fun i => ?_
    rcases hcl s i with h | ⟨hm, h⟩
    · rw [h]
    · have hfar : δ < |x - position w s i| := by
        by_contra hle
        exact hxL (realPt_mem_boxOf.2 ⟨_, hm, not_lt.1 hle⟩)
      have h1 := position_sign hw.1 s i
      have h2 := position_sign hv.1 s i
      have hx' : 0 < s.sign * x := hx
      have e1 : ∀ y, 0 ≤ s.sign * y → |y| = s.sign * y := fun y hy => by
        cases s
        · have : y ≤ 0 := by simpa [Side.sign] using hy
          simp [Side.sign, abs_of_nonpos this]
        · have : 0 ≤ y := by simpa [Side.sign] using hy
          simp [Side.sign, abs_of_nonneg this]
      rw [e1 _ h1, e1 _ h2, e1 _ hx'.le]
      have e2 : ∀ y, |s.sign * y| = |y| := fun y => by
        rw [abs_mul]; cases s <;> simp [Side.sign]
      rw [← e2, mul_sub] at hfar h
      rw [abs_le] at h
      rw [lt_abs] at hfar
      constructor <;> intro hle <;> rcases hfar with hf | hf <;> linarith [h.1, h.2]

end IGBlueprint.Lib.N8_1Fin
