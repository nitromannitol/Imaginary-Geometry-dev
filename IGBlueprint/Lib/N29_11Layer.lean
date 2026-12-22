import IGBlueprint.Lib.N29_11Defs
import IGBlueprint.Lib.N29_2D
import IGBlueprint.Lib.N29_1SideCross

/-!
# Node 29.11: all switches are on one sheet
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_11

open N29_1

variable {F G : ℤ → ℝ → ℂ} {q : ℝ → ℂ} {E : Set (ℝ × ℝ)}

theorem layer (ha : Arrangement E F G q) {j : ℤ} (hs : InStrip G q j) :
    ∃ i, ∀ p ∈ E, F i p.1 = q p.2 ∧ Swap (F i) q p.2 := by
  obtain ⟨hF, hG, -, ⟨d, hlo, hhi⟩, hE⟩ := ha
  have hFt : ∀ l, F (d + l) = fun t => F d t + ((fullTurn * (l : ℝ) : ℝ) : ℂ) * Complex.I := by
    intro l
    funext t
    rw [hF.2 (d + l), hF.2 d]
    push_cast
    ring
  have hG0 : ∀ l, G l = fun t => G 0 t + ((fullTurn * (l : ℝ) : ℝ) : ℂ) * Complex.I :=
    fun l => funext (hG.2 l)
  have hG1 : ∀ l, G (l + 1) = fun t => G 1 t + ((fullTurn * (l : ℝ) : ℝ) : ℂ) * Complex.I := by
    intro l
    funext t
    rw [hG.2 (l + 1), hG.2 1]
    push_cast
    ring
  have lower : ∀ l, Above (G l) (F (d + l)) := by
    intro l
    rw [hFt l, hG0 l]
    exact above_translate _ hlo
  have upper : ∀ l, Above (F (d + l)) (G (l + 1)) := by
    intro l
    rw [hFt l, hG1 l]
    exact above_translate _ hhi
  have mono : ∀ a b : ℤ, a ≤ b → Above (G a) (G b) := by
    intro a b hab
    induction b, hab using Int.le_induction with
    | base => exact fun z hz => ((hG.1 a).subset_closure_sides hz).1
    | succ n _ ih =>
      exact Above.trans (hG.1 a) (hG.1 n) ih
        (Above.trans (hG.1 n) (hF.1 (d + n)) (lower n) (upper n))
  refine ⟨d + j, fun p hp => ?_⟩
  obtain ⟨i, hi, hsw⟩ := hE p hp
  suffices h : i = d + j by
    subst h
    exact ⟨hi, hsw⟩
  by_contra hne
  obtain ⟨l, rfl⟩ : ∃ l, i = d + l := ⟨i - d, by omega⟩
  have hside : range q ⊆ closure (upSet (F (d + l))) ∨
      range q ⊆ closure (downSet (F (d + l))) := by
    rcases lt_or_gt_of_ne (show l ≠ j by omega) with h | h
    · left
      have hab : Above (F (d + l)) (G j) :=
        Above.trans (hF.1 _) (hG.1 (l + 1)) (upper l) (mono (l + 1) j (by omega))
      exact (hs.trans inter_subset_left).trans
        (closure_mono (Above.up_subset (hF.1 _) (hG.1 j) hab))
    · right
      have hab : Above (G (j + 1)) (F (d + l)) :=
        Above.trans (hG.1 _) (hG.1 l) (mono (j + 1) l (by omega)) (lower l)
      exact (hs.trans inter_subset_right).trans
        (closure_mono (Above.down_subset (hG.1 _) (hF.1 _) hab))
  rcases hsw with h | h
  · exact no_switch_of_closed_side (hF.1 _) hside (Or.inl ⟨rfl, rfl⟩) p.2 h
  · exact no_switch_of_closed_side (hF.1 _) hside (Or.inr ⟨rfl, rfl⟩) p.2 h

end IGBlueprint.Lib.N29_11
