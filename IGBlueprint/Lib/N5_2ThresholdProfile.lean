import IGBlueprint.Lib.N5_2PocketTerminalLaw
import IGBlueprint.Lib.N61_1B
import IGBlueprint.Lib.N6_3Zero

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Finset
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N5_2
open IGBlueprint

/-- A cumulative profile with its only illegal prefix at the finite
right extreme satisfies the precise hypotheses of the terminal theorem. -/
theorem ae_terminal_of_right_profile {q : ℝ} (hq : flowing q) {w : Word} (hw : w.ordered)
    {R : ℝ} (hR : 0<R) (hmax : ∀ i : Fin w.right.length,w.xR i ≤ R)
    (hcut : w.cum .right R= -2) (hprev : ∀ r,0 ≤ r → r<R → -2<w.cum .right r)
    (hleft : ∀ r,0 ≤ r → -2<w.cum .left r) :
    ∀ᵐ a ∂stageLaw q w,a.life<⊤ ∧ (a.η a.life.toNNReal).im=0 ∧ R<(a.η a.life.toNNReal).re := by
  have hready : w.ready := IGBlueprint.Lib.N61_1.ready_of hw fun s=>by
    cases s
    · exact hleft 0 le_rfl
    · exact hprev 0 le_rfl hR
  have htot : w.total .right= -2 := by
    have he : w.cum .right R=w.total .right := by
      unfold Word.cum Word.total
      apply Finset.sum_congr rfl
      intro j _
      change (if |w.xR j| ≤ R then w.ρR j else 0)=w.ρR j
      rw [abs_of_nonneg (hw.2.2.2 j),if_pos (hmax j)]
    exact he.symm.trans hcut
  have hne : w.right.length≠0 := by
    intro hz
    have he : w.total .right=0 := by
      unfold Word.total
      change (∑ i : Fin w.right.length,w.ρR i)=0
      haveI : IsEmpty (Fin w.right.length) := ⟨fun i=>Nat.not_lt_zero i.val (hz ▸ i.isLt)⟩
      simp
    linarith
  let i : Fin w.right.length := ⟨w.right.length-1,by omega⟩
  have hm (j : Fin w.right.length) : j ≤ i := by
    change j.val ≤ w.right.length-1
    omega
  have he : w.xR i=R := by
    refine le_antisymm (hmax i) (le_of_not_gt fun hlt=>?_)
    have hprev' := hprev (w.xR i) (hw.2.2.2 i) hlt
    have hcum : w.cum .right (w.xR i)=w.total .right := by
      unfold Word.cum Word.total
      apply Finset.sum_congr rfl
      intro j _
      change (if |w.xR j| ≤ w.xR i then w.ρR j else 0)=w.ρR j
      rw [abs_of_nonneg (hw.2.2.2 j),if_pos (hw.2.2.1 (hm j))]
    linarith
  have hLt : -2<w.total .left := by
    obtain ⟨r,hr,he⟩ := IGBlueprint.Lib.N6_3.exists_cum_eq_total w .left
    rw [←he]
    exact hleft r hr
  have h := ae_terminal_beyond_right hq hready (i := i) (by rw [he]; exact hR) hm htot
    (by unfold Word.nearerLegal; rw [he,abs_of_pos hR]; exact hprev) hleft hLt
  simpa only [he] using h

end IGBlueprint.Lib.N5_2
