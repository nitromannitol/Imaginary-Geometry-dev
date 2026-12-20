import IGBlueprint.Lib.N15_3Up
import IGBlueprint.Lib.N15_2
import IGBlueprint.Lib.N6_3Keep

/-! Node 6.4: legal words miss all separated vertices. A chord of a legal word
almost surely does not visit any nonzero mark (Lemma farvertex for the chord,
on each side). -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N6_4
open IGBlueprint IGBlueprint.Lib

/-- **Separated marks are missed.** A chord of a legal word almost surely
visits no nonzero mark. -/
theorem ae_miss_marks {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) :
    ∀ᵐ c ∂chordal k w, ∀ x ∈ w.marks, x ≠ 0 → x ∉ c.realTrace := by
  have hfin := N6_3.ae_finish_legal hk.1 hw
  have hcrit (s : Side) (r : ℝ) (hr : 0 ≤ r) : crit k < w.cum s r := by
    have h := hw.2 s r hr
    have h' : crit k ≤ -2 := by unfold crit; linarith [hk.2]
    linarith
  have hR : ∀ᵐ c ∂chordal k w, ∀ j : Fin w.right.length, w.xR j ≠ 0 →
      w.xR j ∉ c.realTrace := by
    rw [ae_all_iff]
    intro j
    by_cases hj : w.xR j = 0
    · exact Filter.Eventually.of_forall fun _ h => absurd hj h
    · have hz : 0 < w.xR j := lt_of_le_of_ne (hw.1.2.2.2 j) (Ne.symm hj)
      filter_upwards [N15_3.novisit_right hk.1 hw.1 j hz (fun r hr _ => hw.2 _ r hr)
        (hcrit _ _ hz.le), hfin] with c h hc _
      exact h hc
  have hL : ∀ᵐ c ∂chordal k w, ∀ j : Fin w.left.length, w.xL j ≠ 0 →
      w.xL j ∉ c.realTrace := by
    rw [ae_all_iff]
    intro j
    by_cases hj : w.xL j = 0
    · exact Filter.Eventually.of_forall fun _ h => absurd hj h
    · have hz : w.xL j < 0 := lt_of_le_of_ne (hw.1.2.1 j) hj
      filter_upwards [N15_2.novisit_left hk.1 hw.1 j hz (fun r hr _ => hw.2 _ r hr)
        (hcrit _ _ (abs_nonneg _)), hfin] with c h hc _
      exact h hc
  filter_upwards [hR, hL] with c hRc hLc
  intro x hx hx0
  rcases hx with h0 | hx
  · exact absurd h0 hx0
  rcases hx with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact hLc j hx0
  · exact hRc j hx0

end IGBlueprint.Lib.N6_4
