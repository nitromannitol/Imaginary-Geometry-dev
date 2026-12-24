import IGBlueprint.Lib.N78_MzyLin
import IGBlueprint.Lib.N78_MzyCla

/-!
# Node 78.1, `TrialBackStep`: the landing clauses of the second pair

`Moved.ends`: an auxiliary of the second pair is a first piece of its line which ends in the arc. **`Moved.base_of`**: `Base` for the second pair, from the lenses, the rays and gap zero.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzy
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Mze (junk)

attribute [-instance] IGBlueprint.curveTopology

local notation "I" => unitInterval

namespace Moved

variable {e : Exp} {j : Bool} {x y : DirectedPair} {γ γ' : Ray × Ray} (T : Moved e j x y γ γ')
include T

theorem ends (i : Bool) : ∃ c ∈ e.arc i, (E3.aux e y γ' i).trace = (E3.line e x γ i).run '' Icc 0 c ∧ (E3.line e x γ i).run c = (E3.aux e y γ' i).finish ∧
    (E3.aux e y γ' i).finish ∈ (pr y i).trace := by
  rcases Bool.eq_or_eq_not i j with rfl | rfl
  · obtain ⟨-, -, -, -, -, -, h7, -⟩ := T.base
    obtain ⟨-, -, -, -, -, -, -, b8, -, -, -, -, b13, -, b15, -, b17, -⟩ := h7 i
    obtain ⟨c₁, h1, -, h3, h4, -⟩ := cut_line b8 b17 b13
    exact ⟨c₁, h1, by rw [T.same, h4], by rw [T.same, h3], by rw [T.same, T.held]; exact b8⟩
  · obtain ⟨c₁, h1, c₂, h2, -, f1, f2, h3, h4, k1, k2⟩ := T.cuts
    exact ⟨c₂, h2, h4, f2, T.hits⟩

theorem no_pole (i : Bool) : pole ∉ (E3.aux e y γ' i).trace := fun h => by
  obtain ⟨c, hc, h1, -⟩ := T.ends i
  obtain ⟨-, -, -, -, -, -, h7, -⟩ := T.base
  obtain ⟨-, -, -, -, -, -, -, -, -, -, b11, -, -, -, b15, -⟩ := h7 i
  rw [h1] at h
  obtain ⟨v, hv, ev⟩ := h
  have hc1 := b15 (Ioo_subset_Icc_self hc)
  have h2 : v ∈ (E3.line e x γ i).times pole := ⟨⟨hv.1, hv.2.trans hc1.2.le⟩, ev⟩
  rw [b11] at h2
  exact absurd hc1.2 (not_lt.2 ((show v = 1 from h2) ▸ hv.2))

/-- The end of an auxiliary is not on the other path. -/
theorem out (i : Bool) : (E3.aux e y γ' i).finish ∉ (pr y (!i)).trace := by
  rcases Bool.eq_or_eq_not i j with rfl | rfl
  · obtain ⟨c, hc, h1, h2, -⟩ := T.ends i
    obtain ⟨-, -, -, -, -, -, h7, -⟩ := T.base
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, b15, b16, -⟩ := h7 i
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, d15, -⟩ := h7 (!i)
    have hc1 := b15 (Ioo_subset_Icc_self hc)
    have harc : (E3.aux e y γ' i).finish ∈ (E3.line e x γ i).run '' e.arc i := ⟨c, hc, h2⟩
    rintro ⟨t, ht, et⟩
    rcases lt_or_ge t (arrive e y γ' (!i)) with h | h
    · refine (connectedComponentIn_subset _ _ (T.inside ⟨t, ⟨ht.1, h⟩, rfl⟩)) ?_
      rw [et]
      exact line_sub e x γ i ⟨c, ⟨hc1.1.le, hc1.2.le⟩, h2⟩
    · obtain ⟨c₁, k1, c₂, k2, -, -, -, -, -, -, k5⟩ := T.cuts
      have h5 : (pr y (!i)).run t ∈ (E3.line e x γ (!i)).run '' Icc c₂ 1 := k5 ▸ ⟨t, ⟨h, ht.2⟩, rfl⟩
      obtain ⟨w, hw, ew⟩ := h5
      exact disjoint_left.1 b16 harc ⟨w, ⟨(d15 (Ioo_subset_Icc_self k2)).1.le.trans hw.1, hw.2⟩, ew.trans et⟩
  · rw [Bool.not_not, T.held]
    exact fun h => disjoint_left.1 T.held_arc h T.foot

/-- **`Base` for the second pair**, from its lenses and rays. -/
theorem base_of (hl : ∀ i, ∃ l, lensProp e y i l) (hr : ∀ i, rayOf γ' i ∈ RayW.Good ∧ Ends (chartSeed e y i) (rayOf γ' i))
    (hju : ∀ i, junk.finish ∉ (pr y i).trace ∨ junk.finish = pt 0 ∨ junk.finish = pole) (gap : GapZero e y γ') : Base e y γ' := by
  refine T.base_y (fun i => ⟨hl i, ?_, ?_⟩) gap
  · obtain ⟨-, ⟨u, h1, -, h2⟩, -⟩ := Classical.epsilon_spec (hl i)
    exact ⟨u, h1, h2⟩
  · refine lands_clause T.lifts (hl i) (hr i) (hju i) ?_ (T.ends i).choose_spec.2.2.2 (T.out i) (T.no_pole i)
    have : ∀ i, pt 0 ∈ (pr y i).trace := fun i => by
      cases i
      exacts [⟨0, ⟨le_rfl, zero_le_one⟩, T.first.1⟩, ⟨0, ⟨le_rfl, zero_le_one⟩, T.second.1⟩]
    exact this _

end Moved
end IGBlueprint.Lib.N78_Mzy
