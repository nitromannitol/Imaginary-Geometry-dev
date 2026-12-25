import IGBlueprint.Lib.PrintedP16CutoffA
import IGBlueprint.Lib.PrintedP16CutoffFollows
import IGBlueprint.Lib.N21_2OldBand
import IGBlueprint.Lib.N21_2OldPerturb
import IGBlueprint.Lib.N22_1Clip

/-!
# Components cut off by the path: the labels stay

`cut_to_cut`: a coherent ray carries the mark to the mark, since old points on both sides of the
mark come as near to it as one likes. `labels` is the piece `Labels`: at a good point the angle from
the tip follows the boundary equation, and coherence keeps it on its side of the mark.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.PrintedIV.Cutoff

open IGBlueprint.Lib
open IGBlueprint.Lib.N24_3Fin (hull_trace trans_e)

/-- A coherent ray carries the mark to the mark. -/
theorem cut_to_cut {e : PlaneRay} {T s t y : ℝ} (hg : e.geometricTo T) (hc : e.coherentTo T)
    (hst : s < t) (ht : t ≤ T) (ho : e.oldPoint s t (e.cut s) y) : y = e.cut t := by
  have hU : Continuous (e.absolute T).U := by
    show Continuous fun r => e.U (min T r)
    exact hg.2.1.comp_continuous (continuous_const.min continuous_id)
      fun r => mem_Iic.2 (min_le_left _ _)
  obtain ⟨g, hg0, hg1, hgu⟩ := (N22_1.oldPoint_absolute hst.le ht).2 ho
  obtain ⟨a, ha, haπ, hband⟩ := N21_2.oldPoint_band hst.le hU hgu
  -- old points near the mark end near `y`
  have key : ∀ x', |x' - e.cut s| < a / 2 →
      ∃ y', e.oldPoint s t x' y' ∧ |y' - y| ≤ |x' - e.cut s| := by
    intro x' hx'
    obtain ⟨f, hf0, hf⟩ := N21_2.oldPoint_perturb hst.le hU ha haπ
      (fun u hu => ⟨hband u hu, (hgu u hu).2⟩) x' (by rwa [hg0])
    refine ⟨f t + (e.absolute T).U t, (N22_1.oldPoint_absolute hst.le ht).1
      ⟨f, hf0, rfl, fun u hu => ⟨(hf u hu).1, (hf u hu).2.1⟩⟩, ?_⟩
    have h1 := (hf t ⟨hst.le, le_rfl⟩).2.2
    rw [hg0] at h1
    rw [← hg1, add_sub_add_right_eq_sub]
    exact h1
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
    (le_of_forall_pos_le_add fun ε hε => ?_)
  · have hη : 0 < min ε (a / 4) := lt_min hε (by linarith)
    have h0 : |e.cut s - min ε (a / 4) - e.cut s| = min ε (a / 4) := by
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos hη]
    obtain ⟨y', ho', hy'⟩ := key (e.cut s - min ε (a / 4))
      (by rw [h0]; linarith [min_le_right ε (a / 4)])
    rw [h0] at hy'
    have h1 := (hc s t hst ht _ _ ho').1 (by linarith)
    linarith [(abs_le.1 hy').1, min_le_left ε (a / 4)]
  · have hη : 0 < min ε (a / 4) := lt_min hε (by linarith)
    have h0 : |e.cut s + min ε (a / 4) - e.cut s| = min ε (a / 4) := by
      rw [add_sub_cancel_left, abs_of_pos hη]
    obtain ⟨y', ho', hy'⟩ := key (e.cut s + min ε (a / 4))
      (by rw [h0]; linarith [min_le_right ε (a / 4)])
    rw [h0] at hy'
    have h1 := (hc s t hst ht _ _ ho').2 (by linarith)
    linarith [(abs_le.1 hy').2, min_le_left ε (a / 4)]

/-- **The label of a good point stays.** -/
theorem labels : Labels := by
  intro e F S t t' u h hc htt ht' hu
  obtain ⟨x, y, ho, hx, hy⟩ := follows e F S t t' u h htt ht' hu
  obtain ⟨hxI, hyI⟩ : x ∈ Ioo 0 fullTurn ∧ y ∈ Ioo 0 fullTurn := by
    obtain ⟨g, h1, h2, h3⟩ := ho
    exact ⟨h1 ▸ (h3 t ⟨le_rfl, htt.le⟩).1, h2 ▸ (h3 t' ⟨htt.le, le_rfl⟩).1⟩
  have hco := hc t t' htt ht'.le x y ho
  -- the mark, as an angle from the tip
  have hcis : ∀ r, cis (-e.U r - e.X r) = cis (e.cut r - e.U r) := fun r => by
    rw [← cis_add_turn (-e.U r - e.X r)]
    congr 1
    unfold PlaneRay.cut
    ring
  refine ⟨fun hl => seen_left hyI.2 hy (hco.2 (cut_lt hxI hx hl)),
    fun hr => seen_right hyI.1 hy (hco.1 (lt_cut hxI hx hr)), fun hm => ?_⟩
  have h1 : x = e.cut t := by
    have h2 := bdry_unique hx hm
    rw [hcis] at h2
    have hX := (h.1.2.2.2 t (htt.trans ht').le).1
    have h3 : e.cut t = fullTurn - e.X t := rfl
    rcases lt_trichotomy x (e.cut t) with h4 | h4 | h4
    · exact absurd h2.symm (cis_ne (by linarith) (by linarith [hxI.1, hX.1]))
    · exact h4
    · exact absurd h2 (cis_ne (by linarith) (by linarith [hxI.2, hX.2]))
  rw [h1] at ho
  have h2 := cut_to_cut h.1 hc htt ht'.le ho
  show BdryValue (psi e F t') u (cis (-e.U t' - e.X t'))
  rw [hcis, ← h2]
  exact hy

end IGBlueprint.PrintedIV.Cutoff
