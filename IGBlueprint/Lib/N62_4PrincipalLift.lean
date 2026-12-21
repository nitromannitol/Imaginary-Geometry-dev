import IGBlueprint.Lib.N59_2LocalBoundaryTurn

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
namespace IGBlueprint.Lib.N62_4

/-- A holomorphic physical transition with positive real derivative
part has a continuous principal argument, grounded at every real
boundary point where it maps the real line to itself. -/
theorem principal_lift_of_positive_re {U : Set ℂ} (ho : IsOpen U)
    {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F U)
    (hp : ∀ z∈U,0<(deriv F z).re)
    (hr : ∀ z∈U,z.im=0 → (F z).im=0) :
    Lift U F (arg ∘ deriv F) ∧
      ∀ y : ℝ,(y:ℂ)∈U → ContinuousAt (arg ∘ deriv F) y ∧ (arg ∘ deriv F) y=0 := by
  have hc := (hd.analyticOnNhd ho).deriv.continuousOn
  refine ⟨⟨continuousOn_arg.comp hc (fun z hz=>Or.inl (hp z hz)),?_⟩,?_⟩
  · intro z hz
    exact N4_2.argOf_arg (fun he=> (hp z hz).ne' (by simp [he]))
  · intro y hy
    have hdim : (deriv F y).im=0 := by
      apply N4_5.im_deriv_eq_zero ((hd.differentiableAt (ho.mem_nhds hy)).hasDerivAt)
      filter_upwards [continuous_ofReal.tendsto y |>.eventually (ho.mem_nhds hy)] with x hx
      exact hr _ hx (by simp)
    refine ⟨(continuousAt_arg (Or.inl (hp y hy))).comp ((hc _ hy).continuousAt (ho.mem_nhds hy)),?_⟩
    exact arg_eq_zero_iff.mpr ⟨(hp y hy).le,hdim⟩

end IGBlueprint.Lib.N62_4
