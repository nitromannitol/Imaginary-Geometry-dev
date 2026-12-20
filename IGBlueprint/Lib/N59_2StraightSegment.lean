import IGBlueprint.Lib.N59_2SimpleJoin

set_option autoImplicit false
noncomputable section
open Set Topology Complex
namespace IGBlueprint.Lib.N59_2

/-- A finite nondegenerate straight segment as an actual simple curve,
with its exact affine trace. -/
theorem exists_straight_segment_curve {a b : ℂ} (h : a≠b) :
    ∃ C : Curve,C.Simple ∧ C.start=pt a ∧ C.finish=pt b ∧
      C.trace=(fun t : ℝ => pt (a+(t:ℂ)*(b-a))) '' Icc 0 1 := by
  let f (t : ℝ) : Sph := pt (a+(t:ℂ)*(b-a))
  have hfc : Continuous f := OnePoint.continuous_coe.comp (by fun_prop)
  let p : RawCurve := ⟨fun t : unitInterval => f t,hfc.comp continuous_subtype_val⟩
  have hpi : Function.Injective p := by
    intro s t he
    apply Subtype.ext
    have hh : a+(s:ℝ)*(b-a)=a+(t:ℝ)*(b-a) := OnePoint.coe_injective he
    have hprod : (((s:ℝ):ℂ)-(t:ℝ))*(b-a)=0 := by linear_combination hh
    exact sub_eq_zero.1 (by exact_mod_cast (mul_eq_zero.1 hprod).resolve_right (sub_ne_zero.2 h.symm))
  refine ⟨Curve.ofRaw p,N4_5B.simple_ofRaw hpi,?_,?_,?_⟩
  · rw [N4_3Rep.start_ofRaw]
    change pt (a+(0:ℂ)*(b-a))=pt a
    simp
  · rw [N4_3Rep.finish_ofRaw]
    change pt (a+(1:ℂ)*(b-a))=pt b
    congr 1
    ring
  · rw [N15_3G1Cut.trace_ofRaw]
    ext z
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨t,t.property,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨⟨t,ht⟩,rfl⟩

end IGBlueprint.Lib.N59_2
