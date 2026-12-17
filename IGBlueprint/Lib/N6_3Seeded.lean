import IGBlueprint.Chordal

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N6_3

open IGBlueprint

/-- The word with a zero-weight mark at `0` put first on each side. -/
def seeded (w : Word) : Word := ⟨(0, 0) :: w.left, (0, 0) :: w.right⟩

theorem cum_eq' (w : Word) (s : Side) (r : ℝ) :
    w.cum s r = ((w.atSide s).map fun p => if |p.1| ≤ r then p.2 else 0).sum := by
  unfold Word.cum
  simp only [List.get_eq_getElem]
  exact Fin.sum_univ_fun_getElem (w.atSide s) (fun p => if |p.1| ≤ r then p.2 else 0)

theorem atSide_more (w : Word) (s : Side) : (seeded w).atSide s = (0, 0) :: w.atSide s := by
  cases s <;> simp [Word.atSide, Side.select, seeded]

theorem cum_more (w : Word) (s : Side) (r : ℝ) : (seeded w).cum s r = w.cum s r := by
  rw [cum_eq', cum_eq', atSide_more, List.map_cons, List.sum_cons]
  simp

theorem ordered_more {w : Word} (hw : w.ordered) : (seeded w).ordered := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    have hab' : a ≤ b := hab
    cases a with
    | zero =>
      cases b with
      | zero => exact le_rfl
      | succ b => exact h2 ⟨b, Nat.lt_of_succ_lt_succ hb⟩
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        exact h1 (show (⟨a, Nat.lt_of_succ_lt_succ ha⟩ : Fin w.left.length) ≤
          ⟨b, Nat.lt_of_succ_lt_succ hb⟩ from Nat.le_of_succ_le_succ hab')
  · rintro ⟨a, ha⟩
    cases a with
    | zero => exact le_rfl
    | succ a => exact h2 ⟨a, Nat.lt_of_succ_lt_succ ha⟩
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    have hab' : a ≤ b := hab
    cases a with
    | zero =>
      cases b with
      | zero => exact le_rfl
      | succ b => exact h4 ⟨b, Nat.lt_of_succ_lt_succ hb⟩
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        exact h3 (show (⟨a, Nat.lt_of_succ_lt_succ ha⟩ : Fin w.right.length) ≤
          ⟨b, Nat.lt_of_succ_lt_succ hb⟩ from Nat.le_of_succ_le_succ hab')
  · rintro ⟨a, ha⟩
    cases a with
    | zero => exact le_rfl
    | succ a => exact h4 ⟨a, Nat.lt_of_succ_lt_succ ha⟩

theorem legal_more {w : Word} (hw : w.legal) : (seeded w).legal :=
  ⟨ordered_more hw.1, fun s r hr => by rw [cum_more]; exact hw.2 s r hr⟩

end IGBlueprint.Lib.N6_3
