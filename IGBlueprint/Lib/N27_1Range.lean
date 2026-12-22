import IGBlueprint.Lib.N4_1Transfer
import IGBlueprint.RayFamilies

/-! Node 27.1 (board draft, igc-c2), I-e step (e1): the range clause of `wallSet` from the decoded
prefixes. `Ray.rangeAt U z γ` is the union of the finite traces of the prefix curves
`geometry U z γ i`. So if each decoded prefix has finite trace in `ball 0 2`, so does the range. The
per-curve condition is Borel: a countable intersection of `N4_1.measurableSet_disjoint_trace` over
the compact annuli `closedBall 0 n \ ball 0 2`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

theorem measurableSet_finiteTrace_subset_ball (R : ℝ) :
    MeasurableSet {c : Curve | c.finiteTrace ⊆ ball (0 : ℂ) R} := by
  have hpt : Continuous pt := OnePoint.continuous_coe
  have e : {c : Curve | c.finiteTrace ⊆ ball (0 : ℂ) R} =
      ⋂ n : ℕ, {c : Curve | Disjoint c.trace (pt '' (closedBall (0 : ℂ) n \ ball 0 R))} := by
    ext c
    simp only [mem_setOf_eq, mem_iInter]
    constructor
    · intro h n
      rw [Set.disjoint_left]
      rintro _ hx ⟨z, ⟨-, hz2⟩, rfl⟩
      exact hz2 (h (show z ∈ c.finiteTrace from hx))
    · intro h z hz
      by_contra hzb
      obtain ⟨n, hn⟩ := exists_nat_ge ‖z‖
      exact Set.disjoint_left.1 (h n) (show pt z ∈ c.trace from hz)
        ⟨z, ⟨mem_closedBall_zero_iff.2 hn, hzb⟩, rfl⟩
  rw [e]
  exact MeasurableSet.iInter fun n => N4_1.measurableSet_disjoint_trace
    (((isCompact_closedBall (0 : ℂ) n).diff isOpen_ball).image hpt)

/-- (e1): the range clause from the decoded prefixes. -/
theorem rangeAt_subset_ball {U : Window} {z : ℂ} {γ : Ray} {R : ℝ}
    (h : ∀ i, (Ray.geometry U z γ i).finiteTrace ⊆ ball (0 : ℂ) R) :
    Ray.rangeAt U z γ ⊆ ball (0 : ℂ) R :=
  iUnion_subset h

/-- The decoded event for (e1) is Borel on prefix sequences. -/
theorem measurableSet_prefixes_in_ball (R : ℝ) :
    MeasurableSet {X : ℕ → Curve | ∀ i, (X i).finiteTrace ⊆ ball (0 : ℂ) R} := by
  have e : {X : ℕ → Curve | ∀ i, (X i).finiteTrace ⊆ ball (0 : ℂ) R} =
      ⋂ i, (fun X : ℕ → Curve => X i) ⁻¹' {c : Curve | c.finiteTrace ⊆ ball (0 : ℂ) R} := by
    ext X
    simp only [mem_setOf_eq, mem_iInter, mem_preimage]
  rw [e]
  exact MeasurableSet.iInter fun i => measurable_pi_apply i (measurableSet_finiteTrace_subset_ball R)

end IGBlueprint.Lib.N27_1
