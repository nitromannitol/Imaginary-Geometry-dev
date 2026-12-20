import IGBlueprint.Lib.N22_1GroundSource

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- The grounded source is supported in the transition of the
chosen plateau. It pairs to zero with residual energies on either
untouched side of that transition. -/
theorem ground_source_support {e : PlaneRay} {U : Window}
    (p : Seed) (s : ℝ) {m ψ : ℂ→ℝ}
    (hm : Harmonic (points U) m) (hb : e.hasBanks p s)
    {N : Set ℂ} (hN : IsOpen N) (hNU : N⊆points U) (hOne : EqOn ψ 1 N) :
    tsupport (e.sourceTerm p s m ψ)⊆tsupport ψ ∧
      Disjoint (tsupport (e.sourceTerm p s m ψ)) N := by
  let f := ψ*(e.mean p s-m)
  let S := e.sourceTerm p s m ψ
  have hNear (z : ℂ) (hz : z∈N) : S z=0 := by
    by_cases he : z∈e.outside s
    · have hEq : f=ᶠ[𝓝 z] fun w=>e.mean p s w-m w := by
        filter_upwards [hN.mem_nhds hz] with w hw
        simp only [f,Pi.mul_apply,Pi.sub_apply,hOne hw,Pi.one_apply,one_mul]
      have hh : InnerProductSpace.HarmonicAt f z :=
        (InnerProductSpace.harmonicAt_congr_nhds hEq).2 ((hb.1 z he).sub (hm z (hNU hz)))
      change (e.outside s).indicator (fun w=>-negLap f w) z=0
      rw [indicator_of_mem he,negLap_eq_at hh.1,hh.2.eq_of_nhds]
      simp
    · exact indicator_of_notMem he _
  have hFar (z : ℂ) (hz : z∉tsupport ψ) : S z=0 := by
    have hEq : f=ᶠ[𝓝 z] fun _=>0 := by
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hz] with w hw
      simp only [f,Pi.mul_apply,image_eq_zero_of_notMem_tsupport hw,zero_mul]
    have hh : InnerProductSpace.HarmonicAt f z :=
      (InnerProductSpace.harmonicAt_congr_nhds hEq).2 (InnerProductSpace.harmonicAt_const 0)
    have hl : negLap f z=0 := by rw [negLap_eq_at hh.1,hh.2.eq_of_nhds];simp
    by_cases he : z∈e.outside s
    · change (e.outside s).indicator (fun w=>-negLap f w) z=0
      rw [indicator_of_mem he,hl,neg_zero]
    · exact indicator_of_notMem he _
  refine ⟨closure_minimal (fun z hz=>by by_contra hn;exact hz (hFar z hn)) (isClosed_tsupport ψ),?_⟩
  apply Set.disjoint_left.2
  intro z hz hzN
  obtain ⟨w,hw,hws⟩ := mem_closure_iff_nhds.1 hz _ (hN.mem_nhds hzN)
  exact hws (hNear w hw)

end IGBlueprint.Lib.N22_1
