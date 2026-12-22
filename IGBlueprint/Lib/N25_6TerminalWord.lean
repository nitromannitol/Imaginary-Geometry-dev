import IGBlueprint.S04Path
import IGBlueprint.Lib.N4_6Ident

set_option autoImplicit false
noncomputable section
open Set Topology Filter Finset
open scoped Real Classical
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib

/-- Auxiliary finite-coordinate word for the two receiving banks.
There are no force marks at launch and no assumptions on terminal heights. -/
def terminalWord (k hL hR a : ℝ) : Word :=
  ⟨[],[(1/2,(hL-chi k*a)/lam k-1),
    (1,(hR-hL)/lam k)]⟩

theorem terminalWord_ordered (k hL hR a : ℝ) :
    (terminalWord k hL hR a).ordered := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i; exact Fin.elim0 i
  · intro i; exact Fin.elim0 i
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [terminalWord,Word.xR] at *
  · intro i
    fin_cases i <;> norm_num [terminalWord,Word.xR]

theorem terminalWord_ready (k hL hR a : ℝ) :
    (terminalWord k hL hR a).ready := by
  apply (N4_6.ready_of_away (terminalWord_ordered k hL hR a) ?_).1
  intro s p hp
  cases s <;> simp [terminalWord,Word.atSide,Side.select] at hp
  rcases hp with rfl|rfl <;> norm_num

/-- Exact one-sided finite heights at the prescribed receiving point 1. -/
theorem terminalWord_heights {k : ℝ} (hk : 0<k) (hL hR a : ℝ) :
    heightsMinus (terminalWord k hL hR a) k 1=hL-chi k*a ∧
    heightsPlus (terminalWord k hL hR a) k 1=hR-chi k*a := by
  let w := terminalWord k hL hR a
  have h := N4_3.heights_right w k (show (0:ℝ)<1 from zero_lt_one)
  have hlam := (N4_3.lam_pos hk).ne'
  constructor
  · change limUnder (𝓝[<] 1) (w.heights k)=_
    rw [h.2]
    simp [w,terminalWord,Word.xR,Word.ρR,Finset.sum_filter]
    erw [Fin.sum_univ_two]
    norm_num <;> field_simp [hlam] <;> ring
  · change limUnder (𝓝[>] 1) (w.heights k)=_
    rw [h.1]
    simp [w,terminalWord,Word.xR,Word.ρR,Finset.sum_filter]
    erw [Fin.sum_univ_two]
    norm_num <;> field_simp [hlam] <;> ring

/-- Inverting the receiving pole to 1 subtracts exactly one full
period from the pole-chart negative terminal height. Thus the
finite 4.3 inequalities give the literal signed terminal bounds. -/
theorem terminalWord_transfer {k hL hR a : ℝ} (hk : 0<k)
    (h : avoid k≤terminalLeft (terminalWord k hL hR a) k 1 ∧
      avoid k≤terminalRight (terminalWord k hL hR a) k 1) :
    (hR-hL)/lam k≤-2 ∧
      avoid k≤ -(hR-chi k*(a-fullTurn))/lam k-1 ∧
      avoid k≤ (hL-chi k*a)/lam k-1 := by
  obtain ⟨hm,hp⟩ := terminalWord_heights hk hL hR a
  have hP : hR-chi k*a+period k=hR-chi k*(a-fullTurn) := by
    unfold period fullTurn
    ring
  have hL' := h.1
  have hR' := h.2
  unfold terminalLeft at hL'
  unfold terminalRight at hR'
  rw [hp,if_pos zero_lt_one,hP] at hL'
  rw [hm,if_neg (by norm_num : ¬ (1:ℝ)<0),sub_zero] at hR'
  refine ⟨?_,hL',hR'⟩
  have hJ := N4_3.jump_le hk (show (1:ℝ)≠0 from one_ne_zero) h.1 h.2
  change (heightsPlus (terminalWord k hL hR a) k 1-
    heightsMinus (terminalWord k hL hR a) k 1)/lam k≤-2 at hJ
  rw [hp,hm,show hR-chi k*a-(hL-chi k*a)=hR-hL by ring] at hJ
  exact hJ

end IGBlueprint.Lib.N25_6
