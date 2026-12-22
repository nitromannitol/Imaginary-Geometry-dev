import IGBlueprint.Lib.N27_1WallGap
import IGBlueprint.Lib.N25_6TerminalWordBanks
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

def wallWord (k : ℝ) (e : Side) (y : ℝ) := Word.one e (y/2) (k-4)

theorem wallWord_left (k y : ℝ) : wallWord k .left y = ⟨[(y/2,k-4)],[]⟩ := by
  simp [wallWord, Word.one, Side.select]

theorem wallWord_right (k y : ℝ) : wallWord k .right y = ⟨[],[(y/2,k-4)]⟩ := by
  simp [wallWord, Word.one, Side.select]

theorem wallPoint_neg {y : ℝ} (hy : y ∈ Side.ray .left) : y < 0 := by
  simpa [Side.ray, Side.sign] using hy

theorem wallPoint_pos {y : ℝ} (hy : y ∈ Side.ray .right) : 0 < y := by
  simpa [Side.ray, Side.sign] using hy

theorem wallPoint_ne {e : Side} {y : ℝ} (hy : y ∈ e.ray) : y ≠ 0 := by
  cases e
  · exact (wallPoint_neg hy).ne
  · exact (wallPoint_pos hy).ne'

theorem wallSum (p : ℝ × ℝ) (f : ℝ × ℝ → ℝ) : (∑ i : Fin [p].length, f ([p].get i)) = f p := by
  show (∑ i : Fin 1, f ([p].get i)) = f p
  rw [Fin.sum_univ_one]
  rfl

theorem wallSum_nil (f : ℝ × ℝ → ℝ) : (∑ i : Fin ([] : Marks).length, f (([] : Marks).get i)) = 0 :=
  Finset.sum_eq_zero fun i _ => Fin.elim0 i

/-- IG 27.1 card 202: the one-mark wall word is ordered and has the two expected jumps. -/
theorem WallOrder {e : Side} {y k : ℝ} (hy : y ∈ e.ray) :
    (wallWord k e y).ordered ∧ (wallWord k e y).marks = {0,y/2} := by
  cases e
  · have hy' := wallPoint_neg hy
    rw [wallWord_left]
    refine ⟨⟨?_,?_,?_,?_⟩, ?_⟩
    · intro i j _
      fin_cases i; fin_cases j; rfl
    · intro i
      fin_cases i
      show y/2 ≤ 0
      linarith
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · ext t
      constructor
      · rintro (h | ⟨i, h⟩ | ⟨i, -⟩)
        · exact Or.inl h
        · fin_cases i; exact Or.inr h.symm
        · exact Fin.elim0 i
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨⟨0, Nat.zero_lt_one⟩, (show y/2 = t from Eq.symm h)⟩)
  · have hy' := wallPoint_pos hy
    rw [wallWord_right]
    refine ⟨⟨?_,?_,?_,?_⟩, ?_⟩
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · intro i j _
      fin_cases i; fin_cases j; rfl
    · intro i
      fin_cases i
      show 0 ≤ y/2
      linarith
    · ext t
      constructor
      · rintro (h | ⟨i, -⟩ | ⟨i, h⟩)
        · exact Or.inl h
        · exact Fin.elim0 i
        · fin_cases i; exact Or.inr h.symm
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr ⟨⟨0, Nat.zero_lt_one⟩, (show y/2 = t from Eq.symm h)⟩)

end IGBlueprint.Lib.N27_1
