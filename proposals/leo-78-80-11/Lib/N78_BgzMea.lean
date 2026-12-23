import IGBlueprint.Lib.N78_GpzIdx

/-!
# Node 78.1: the last clause `GapZero` of `Base` is measurable

Where each auxiliary lands on its line, with the sign fixed by the experiment, `GapZero` says that the terminal index is `0` or `1`, fixed by
the experiment (`gapZero_iff'`). This is a Borel condition on the ray (`measurableSet_idx`). So `GapMeas` holds, the part of `base_measurable` for
the last clause. The text was in `N78_Gpz`, over the old `Base`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Gpz
open IGBlueprint IGBlueprint.E3

/-- The index which `GapZero` asks for. -/
def wanted (e : Exp) (j : Bool) : ℤ := if e.side j ≠ j then 0 else 1

/-- For regular rays which land on their lines, `GapZero` is a condition on the two rays alone. -/
theorem gapZero_iff' {q : ℝ} (hk : flowing q) {e : Exp} {x : DirectedPair} {γ : Ray × Ray} (hc : ∀ j, ChartOK e x j) (hl : ∀ j, Landed e x γ j)
    (hR : ∀ j, rayOf γ j ∈ Reg q) : GapZero e x γ ↔ ∀ j, Idx (wanted e j) (rayOf γ j) := by
  have key : ∀ j y, landsAt e x j (rayOf γ j) y →
      ((Passage.ray hWin (chartSeed e x j) (rayOf γ j) 1 0).terminalIndex y (if 0 < y then 0 else 1) ↔ Idx (wanted e j) (rayOf γ j)) := fun j y hy => by
    have h1 : (if 0 < y then (0 : ℤ) else 1) = wanted e j := by
      have h2 := hy.1
      unfold wanted
      by_cases h : e.side j ≠ j
      · rw [ite_eq_left h] at h2
        rw [ite_eq_left h, ite_eq_left h2]
      · rw [ite_eq_right h] at h2
        rw [ite_eq_right h, ite_eq_right (not_lt.2 h2.le)]
    rw [h1]
    exact idx_seed (seed_height (hc j).1) (reg_nice hk (hR j)) hy.2 _
  constructor
  · intro h j
    obtain ⟨y, hy, -⟩ := hl j
    exact (key j y hy).1 (h j y hy)
  · exact fun h j y hy => (key j y hy).2 (h j)

/-- **The part of `base_measurable` for `GapZero`.** -/
theorem gapMeas : GapMeas := by
  intro p P e κ s
  have hk : flowing p.q := ⟨s.good.1.1, s.good.1.2⟩
  refine ⟨{q | ∀ j, Idx (wanted e j) (rayOf q.2 j)},
    (N78_Bon.meas_all fun j => measurable_rayOf j (measurableSet_idx _)).nullMeasurableSet, ?_⟩
  have h3 : ∀ᵐ q ∂(P ⊗ₘ κ), ∀ j, (∃ l, lensProp e q.1 j l) → rayOf q.2 j ∈ Reg p.q :=
    ae_all_iff.2 fun j => ae_rays s j (measurableSet_reg hk) fun _ hx => flow_reg s.good hx
  filter_upwards [h3] with q hq hc hl
  exact gapZero_iff' hk hc hl fun j => hq j (hc j).1

end IGBlueprint.Lib.N78_Gpz
