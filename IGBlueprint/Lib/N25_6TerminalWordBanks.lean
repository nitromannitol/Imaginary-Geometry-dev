import IGBlueprint.Lib.N25_6TerminalWord
import IGBlueprint.Lib.N2_2Ref

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib

/-- The auxiliary word has exactly the three possible exceptional
points, with the additional mark between the two endpoint collars. -/
theorem terminalWord_marks (k hL hR a : ℝ) :
    (terminalWord k hL hR a).marks={0,1/2,1} := by
  ext t
  change (t=0 ∨ (∃ i : Fin 0, _ ) ∨ (∃ i : Fin 2, _ )) ↔ _
  simp [terminalWord,Word.xL,Word.xR,Fin.exists_fin_two,or_assoc]
  constructor <;> rintro (h|h|h) <;> first
    | exact Or.inl h
    | exact Or.inr (Or.inl h.symm)
    | exact Or.inr (Or.inr h.symm)

/-- Exact word heights at all points of the four endpoint banks. -/
theorem terminalWord_bank_values {k : ℝ} (hk : 0<k) (hL hR a : ℝ) :
    (∀ x<0,(terminalWord k hL hR a).heights k x= -lam k) ∧
    (∀ x∈Ioo 0 (1/2),(terminalWord k hL hR a).heights k x=lam k) ∧
    (∀ x∈Ioo (1/2) 1,(terminalWord k hL hR a).heights k x=hL-chi k*a) ∧
    (∀ x>1,(terminalWord k hL hR a).heights k x=hR-chi k*a) := by
  have hlam := (N4_3.lam_pos hk).ne'
  have key (x : ℝ) (hx : 0≤x) : (terminalWord k hL hR a).heights k x=
      lam k*(1+(if (1/2:ℝ)≤x then (hL-chi k*a)/lam k-1 else 0)+
        (if (1:ℝ)≤x then (hR-hL)/lam k else 0)) := by
    simp only [Word.heights,InteractingSLE.forceBoundaryData,if_neg (not_lt.2 hx),Finset.sum_filter]
    erw [Fin.sum_univ_two]
    rw [add_assoc]
    rfl
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx
    simp only [Word.heights,InteractingSLE.forceBoundaryData,if_pos hx,Finset.sum_filter]
    erw [Fin.sum_univ_zero]
    rw [add_zero,mul_one]
    rfl
  · intro x hx
    rw [key x hx.1.le,if_neg (not_le_of_gt hx.2),if_neg (show ¬(1:ℝ)≤x by linarith [hx.2])]
    ring
  · intro x hx
    rw [key x (by linarith [hx.1]),if_pos hx.1.le,if_neg (not_le_of_gt hx.2)]
    field_simp [hlam] <;> ring
  · intro x hx
    rw [key x (by linarith),if_pos (by linarith : (1/2:ℝ)≤x),if_pos hx.le]
    field_simp [hlam] <;> ring

end IGBlueprint.Lib.N25_6
