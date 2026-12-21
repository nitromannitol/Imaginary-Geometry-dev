import IGBlueprint.S28Loops
import IGBlueprint.Lib.RadSewC
import IGBlueprint.Lib.N20_0Sphere
import IGBlueprint.Lib.SectorSeparation

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- A retained late circle gap of 28.1 is a physical gap in the
actual future trace, read in the injective closed reciprocal chart
of the old Jordan loop. -/
theorem retained_physical_gap {a : PlaneRay} {s t : ℝ} (hst : s < t)
    (hg : a.geometricTo t) (hret : a.retained s t)
    (hi : InjOn (a.inv s) (closure disc)) :
    let r := a.inward s
    let d := (t-s).toNNReal
    let e := if a.X s = 0 then Side.left else Side.right
    ∃ ε ∈ Ioo (0 : ℝ) fullTurn,
      ∀ x ∈ Ioo 0 ε, let z := cis (a.w s-e.sign*x)
        z ∈ closure (r.dom d) ∧ a.inv s (pt z) ∉ pt '' (a.η '' Icc s t) := by
  intro r d e
  obtain ⟨ε,hε,hgap,_⟩ := hret
  refine ⟨ε,hε,?_⟩
  intro x hx
  let z := cis (a.w s-e.sign*x)
  have hz := hgap x hx
  refine ⟨hz.1,?_⟩
  rintro ⟨w,⟨u,hu,rfl⟩,he⟩
  let τ := (u-s).toNNReal
  have hτ : (τ : ℝ) = u-s := Real.coe_toNNReal _ (sub_nonneg.2 hu.1)
  have hτd : τ ≤ d := Real.toNNReal_le_toNNReal (sub_le_sub_right hu.2 s)
  have hu' : s+(τ : ℝ) = u := by rw [hτ]; ring
  have hstep := (hg.2.2.2 s hst.le).2.2.2 τ (by rw [hu']; exact hu.2)
  have htip : r.tip τ ∈ closure D := RadSew.tip_mem_closure hstep.1
  have htipS : pt (r.tip τ) ∈ closure disc := by
    rw [N20_0.closure_disc_eq_image]; exact mem_image_of_mem _ htip
  have hzS : pt z ∈ closure disc := by
    rw [N20_0.closure_disc_eq_image]
    exact mem_image_of_mem _ (by
      change z ∈ closure (Metric.ball (0 : ℂ) 1)
      rw [closure_ball _ one_ne_zero]
      exact sphere_subset_closedBall (SectorSeparation.cis_mem_circle _))
  have hEq : a.inv s (pt (r.tip τ)) = a.inv s (pt z) := by
    rw [hstep.2.1,hu']
    exact he
  have hphysical := OnePoint.coe_injective (hi htipS hzS hEq)
  apply hz.2
  exact ⟨τ,⟨zero_le, hτd⟩,hphysical⟩

end IGBlueprint.Lib.N28_2
