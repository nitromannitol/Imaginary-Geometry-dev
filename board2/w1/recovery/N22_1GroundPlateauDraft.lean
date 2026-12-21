import IGBlueprint.Lib.N22_1GroundSource

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- The Green source vanishes on every open region of the ambient domain
on which the grounded cutoff equals one. -/
theorem sourceTerm_disjoint_plateau {e : PlaneRay} {U : Window} (p : Seed) (s : ℝ)
    {m ψ : ℂ→ℝ} (hm : Harmonic (points U) m) (hb : e.hasBanks p s)
    {N : Set ℂ} (hN : IsOpen N) (hNU : N⊆points U)
    (hOne : ∀ z∈N,ψ z=1) :
    Disjoint (tsupport (e.sourceTerm p s m ψ)) N := by
  apply Set.disjoint_left.2
  intro z hz hzn
  obtain ⟨w,hw,hws⟩ := mem_closure_iff_nhds.1 hz _ (hN.mem_nhds hzn)
  apply hws
  by_cases he : w∈e.outside s
  · have hEq : ψ*(e.mean p s-m)=ᶠ[𝓝 w] fun v=>e.mean p s v-m v := by
      filter_upwards [hN.mem_nhds hw] with v hv
      simp only [Pi.mul_apply,Pi.sub_apply,hOne v hv,one_mul]
    have hh := (InnerProductSpace.harmonicAt_congr_nhds hEq).2
      ((hb.1 w he).sub (hm w (hNU hw)))
    rw [PlaneRay.sourceTerm,indicator_of_mem he,negLap_eq_at hh.1,hh.2.eq_of_nhds]
    simp
  · exact indicator_of_notMem he _

end IGBlueprint.Lib.N22_1
