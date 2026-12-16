import IGBlueprint.Lib.N2_6Moment

/-!
# Node 2.6 with a left mark

`n2_6_of_left`: the statement of node 2.6 when the word has a left mark. The outermost left force
process is the companion; the outermost right mark sits at `x`; `exit_moment_seq` gives the clock
bound through `clockBound_of_seq`, and `n2_6_of_clockBound` concludes.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N2_6

open IGBlueprint

theorem total_right (w : Word) : w.total .right = ∑ i, w.ρR i := rfl

theorem total_left (w : Word) : w.total .left = ∑ j, w.ρL j := rfl

/-- **Node 2.6 when the word has a left mark.** -/
theorem n2_6_of_left (q : ℝ) (w : Word) (hq : 0 < q) (hw : w.ready)
    (hr : w.total .right < avoid q) (hl : -2 < w.total .left)
    (x : ℝ) (hx : IsGreatest (w.sites .right) x) (hL : w.left ≠ []) :
    ∀ᵐ a ∂stageLaw q w, x = 0 ∨ (∃ t, a.toDrive.swallows x t) ∨
      (a.life < ⊤ ∧ a.toDrive.exposed x a.life.toNNReal) := by
  have hc : 2 * (2 + ∑ i, w.ρR i) < q := by
    rw [total_right] at hr
    unfold avoid at hr
    linarith
  have ho : -2 < ∑ j, w.ρL j := by
    rw [← total_left]
    exact hl
  have hLpos : 0 < w.left.length := by
    rcases hcl : w.left with _ | ⟨a, l⟩
    · exact absurd hcl hL
    · simp
  have hjMlt : w.left.length - 1 < w.left.length := by omega
  have hjM : ∀ j : Fin w.left.length, j ≤ ⟨w.left.length - 1, hjMlt⟩ := fun j =>
    Fin.le_iff_val_le_val.2 (Nat.le_sub_one_of_lt j.isLt)
  refine n2_6_of_clockBound q w hq hw x hx fun i hxi _ e X hR => ?_
  have hRpos : 0 < w.right.length := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hiPlt : w.right.length - 1 < w.right.length := by omega
  have hiP : ∀ j : Fin w.right.length, j ≤ ⟨w.right.length - 1, hiPlt⟩ := fun j =>
    Fin.le_iff_val_le_val.2 (Nat.le_sub_one_of_lt j.isLt)
  have hmem : w.xR ⟨w.right.length - 1, hiPlt⟩ ∈ w.sites .right :=
    ⟨w.ρR ⟨w.right.length - 1, hiPlt⟩, List.mem_iff_get.2 ⟨⟨w.right.length - 1, hiPlt⟩, rfl⟩⟩
  have hle : w.xR ⟨w.right.length - 1, hiPlt⟩ ≤ w.xR i := by
    rw [hxi]
    exact hx.2 hmem
  have heq : w.xR i = w.xR ⟨w.right.length - 1, hiPlt⟩ :=
    le_antisymm (hw.1.2.2.1 (hiP i)) hle
  obtain ⟨C, f, hfm, hmom, hlim⟩ :=
    exit_moment_seq hR hw hq hc ho ⟨w.right.length - 1, hiPlt⟩ hiP ⟨w.left.length - 1, hjMlt⟩ hjM
  refine clockBound_of_seq (fun ω => (X ω).V .left (w.left.length - 1)) C ?_ f hfm hmom ?_
  · filter_upwards [ae_companion hR ⟨w.left.length - 1, hjMlt⟩] with ω h hl
    exact h hl
  · intro ε hε T M
    filter_upwards [hlim ε hε T M, ae_right_eq hR i ⟨w.right.length - 1, hiPlt⟩ (hiP i) heq]
      with ω h1 h2 hl hev
    rw [h2 hl] at hev
    exact h1 hl hev

end IGBlueprint.Lib.N2_6
