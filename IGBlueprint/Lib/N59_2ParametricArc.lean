import IGBlueprint.Lib.N59_2SimpleJoin

set_option autoImplicit false
noncomputable section
open Set Topology Complex Function
namespace IGBlueprint.Lib.N59_2

/-- A continuous injective parametrization on a nondegenerate compact
real interval gives an actual simple curve with its exact trace. -/
theorem exists_curve_of_parametric_arc {w : ℝ→Sph} {s t : ℝ}
    (hst : s<t) (hc : ContinuousOn w (Icc s t)) (hi : InjOn w (Icc s t)) :
    ∃ C : Curve,C.Simple ∧ C.start=w s ∧ C.finish=w t ∧ C.trace=w '' Icc s t := by
  let a (u : unitInterval) := s+(t-s)*(u:ℝ)
  have ha (u : unitInterval) : a u∈Icc s t := by
    dsimp [a]
    exact ⟨by nlinarith [mul_nonneg (sub_nonneg.2 hst.le) u.property.1],
      by nlinarith [mul_nonneg (sub_nonneg.2 hst.le) (sub_nonneg.2 u.property.2)]⟩
  have hac : Continuous a := continuous_const.add (continuous_const.mul continuous_subtype_val)
  have h0 : a 0=s := by simp [a]
  have h1 : a 1=t := by dsimp [a]; ring
  let p : RawCurve := ⟨w ∘ a,continuousOn_univ.mp (hc.comp hac.continuousOn (fun u _ => ha u))⟩
  have hpi : Injective p := by
    intro u v he
    have hh := hi (ha u) (ha v) he
    change s+(t-s)*(u:ℝ)=s+(t-s)*(v:ℝ) at hh
    apply Subtype.ext
    exact sub_eq_zero.1 ((mul_eq_zero.1 (show (t-s)*((u:ℝ)-(v:ℝ))=0 by linear_combination hh)).resolve_left (sub_ne_zero.2 hst.ne'))
  refine ⟨Curve.ofRaw p,N4_5B.simple_ofRaw hpi,?_,?_,?_⟩
  · rw [N4_3Rep.start_ofRaw]
    change w (a 0)=w s
    rw [h0]
  · rw [N4_3Rep.finish_ofRaw]
    change w (a 1)=w t
    rw [h1]
  · rw [N15_3G1Cut.trace_ofRaw]
    ext z
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨a u,ha u,rfl⟩
    · rintro ⟨v,hv,rfl⟩
      let u : unitInterval := ⟨(v-s)/(t-s),⟨div_nonneg (sub_nonneg.2 hv.1) (sub_nonneg.2 hst.le),
        (div_le_one (sub_pos.2 hst)).2 (by linarith [hv.2])⟩⟩
      refine ⟨u,?_⟩
      change w (a u)=w v
      congr 1
      dsimp [a,u]
      field_simp [sub_ne_zero.2 hst.ne']
      ring

end IGBlueprint.Lib.N59_2
