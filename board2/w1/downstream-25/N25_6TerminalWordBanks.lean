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

/-- Exact word heights at all points of the four endpoint banks. -/
theorem terminalWord_bank_values {k : ℝ} (hk : 0<k) (hL hR a : ℝ) :
    (∀ x<0,(terminalWord k hL hR a).heights k x= -lam k) ∧
    (∀ x∈Ioo 0 (1/2),(terminalWord k hL hR a).heights k x=lam k) ∧
    (∀ x∈Ioo (1/2) 1,(terminalWord k hL hR a).heights k x=hL-chi k*a) ∧
    (∀ x>1,(terminalWord k hL hR a).heights k x=hR-chi k*a) := by
  have hλ := (N4_3.lam_pos hk).ne'
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx
    simp [terminalWord,Word.heights,InteractingSLE.forceBoundaryData,hx,lam,InteractingSLE.sleLambda]
  · intro x hx
    simp [terminalWord,Word.heights,InteractingSLE.forceBoundaryData,not_lt_of_ge hx.1.le,
      Word.xR,Word.ρR,Fin.sum_univ_two,Finset.sum_filter,not_le_of_gt hx.2,
      show ¬ (1:ℝ)≤x by linarith [hx.2],lam,InteractingSLE.sleLambda]
  · intro x hx
    simp only [Word.heights,InteractingSLE.forceBoundaryData,if_neg (show ¬x<0 by linarith [hx.1]),
      Finset.sum_filter,terminalWord,Word.xR,Word.ρR,Fin.sum_univ_two]
    change lam k*(1+(if (1/2:ℝ)≤x then (hL-chi k*a)/lam k-1 else 0)+
      (if (1:ℝ)≤x then (hR-hL)/lam k else 0))=_
    rw [if_pos hx.1.le,if_neg (not_le_of_gt hx.2)]
    field_simp [hλ] <;> ring
  · intro x hx
    simp only [Word.heights,InteractingSLE.forceBoundaryData,if_neg (show ¬x<0 by linarith),
      Finset.sum_filter,terminalWord,Word.xR,Word.ρR,Fin.sum_univ_two]
    change lam k*(1+(if (1/2:ℝ)≤x then (hL-chi k*a)/lam k-1 else 0)+
      (if (1:ℝ)≤x then (hR-hL)/lam k else 0))=_
    rw [if_pos (by linarith : (1/2:ℝ)≤x),if_pos hx.le]
    field_simp [hλ] <;> ring

end IGBlueprint.Lib.N25_6
