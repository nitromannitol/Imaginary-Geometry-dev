import IGBlueprint.Lib.N30_1SelectedCut

/-! Consistency of compact exit records identifies the actual physical
value read at any earlier live cursor with the past of a later cut. -/

set_option autoImplicit false
noncomputable section

open Set

namespace IGBlueprint.Lib.N30_1ClockConsistency

/-- An adjacent later exit has the identical traversal through the
recorded earlier exit time. The earlier exit times are nondecreasing. -/
theorem adjacent_past_of_consistent {U : Window} {γ : Ray}
    (hV : ∀ i, points (exhauster U i) ⊆ points (exhauster U (i+1)))
    (hc : Ray.consistent (exhauster U) γ) :
    ∀ i, Ray.endTime U γ i ≤ Ray.endTime U γ (i+1) ∧
      EqOn (γ i).η (γ (i+1)).η (Iic (Ray.endTime U γ i)) := by
  intro i
  let E := Ray.endTime U γ i
  let E' := Ray.endTime U γ (i+1)
  let τ := (γ (i+1)).exitTime (exhauster U i)
  have he (u : ℝ) : (γ i).η u = (γ (i+1)).η (min τ u) :=
    (congrArg (fun a : PlaneRay => a.η u) (hc i).2).symm
  obtain ⟨hout,hbefore,-⟩ := (hc i).1
  have hτ : E ≤ τ := by
    by_contra! h
    have hinside := hbefore τ h
    have hEq : (γ i).η E = (γ i).η τ := by
      rw [he E,he τ,min_eq_left h.le,min_self]
    exact hout (hEq.symm ▸ hinside)
  have hEq : EqOn (γ i).η (γ (i+1)).η (Iic E) := by
    intro u hu
    rw [he,min_eq_right (hu.trans hτ)]
  refine ⟨?_ ,hEq⟩
  by_contra! h
  have he' := hbefore E' h
  exact (hc (i+1)).1.1 (hV i (hEq h.le ▸ he'))

/-- Nesting gives agreement through the earlier level for every
ordered pair of levels. -/
theorem past_of_consistent {U : Window} {γ : Ray}
    (hV : ∀ i, points (exhauster U i) ⊆ points (exhauster U (i+1)))
    (hc : Ray.consistent (exhauster U) γ) {i j : ℕ} (hij : i ≤ j) :
    Ray.endTime U γ i ≤ Ray.endTime U γ j ∧
      EqOn (γ i).η (γ j).η (Iic (Ray.endTime U γ i)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hij
  induction k with
  | zero => exact ⟨le_rfl,fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨hE,hη⟩ := adjacent_past_of_consistent hV hc (i+k)
    have hprev := ih (by omega)
    exact ⟨hprev.1.trans hE,hprev.2.trans (hη.mono (Iic_subset_Iic.2 hprev.1))⟩

/-- The later selected stopped representative reads the same physical
point at each earlier time as the ray's own cursor there. -/
theorem atClock_past_eq {U : Window} {γ : Ray}
    (hV : ∀ i, points (exhauster U i) ⊆ points (exhauster U (i+1)))
    (hc : Ray.consistent (exhauster U) γ) {s T : ℝ} (hsT : s ≤ T)
    (hlive : Ray.live U γ T) : (Ray.atClock U γ T).η s = (Ray.atClock U γ s).η s := by
  let j := sInf {n | T ≤ Ray.endTime U γ n}
  let i := sInf {n | s ≤ Ray.endTime U γ n}
  have hj : T ≤ Ray.endTime U γ j := N30_1SelectedCut.selected_level_live hlive
  have hi : s ≤ Ray.endTime U γ i := N30_1SelectedCut.selected_level_live
    (show Ray.live U γ s from ⟨j,hsT.trans hj⟩)
  have hij : i ≤ j := Nat.sInf_le (s := {n | s ≤ Ray.endTime U γ n}) (hsT.trans hj)
  have he := (past_of_consistent hV hc hij).2 hi
  change (γ j).η (min T s) = (γ i).η (min s s)
  rw [min_eq_right hsT,min_self]
  exact he.symm

end IGBlueprint.Lib.N30_1ClockConsistency
