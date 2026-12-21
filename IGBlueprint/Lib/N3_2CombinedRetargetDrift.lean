import IGBlueprint.Lib.N3_2ImageDriftAlgebra

set_option autoImplicit false
noncomputable section
namespace IGBlueprint.Lib.N3_2

/-- Allow the actual time-dependent Möbius normalization scale. The
intermediate drift scales with the reciprocal of that scale. -/
theorem intermediateJ_scale {k ρ s X Y : ℝ} (hs : s≠0) :
    intermediateJ k ρ (s*X) (s*Y)=intermediateJ k ρ X Y/s := by
  have hratio : (s*X)/(s*Y)=X/Y := by
    by_cases hY : Y=0
    · simp [hY]
    · field_simp [hs,hY]
  unfold intermediateJ
  rw [hratio]
  by_cases hX : X=0
  · simp [hX,div_mul_eq_div_div_swap,mul_comm]
  · by_cases hY : Y=0
    · simp [hY];field_simp [hs,hX];ring
    · field_simp [hs,hX,hY];ring

/-- The evolving Möbius chart has the standard Loewner time
pre-Schwarzian at the mapped driver. The three real time derivatives
are expressed in the original capacity clock, with speed λ². -/
theorem combined_retarget_time_at_driver {A O α α' β' O' Ftime A1 A2 : ℝ}
    (hgap : A≠O) (hα : α' = -2*α*A1^2/(O-A)^2)
    (hβ : β' = -2*α*A1^2/(O-A)^3)
    (hO : O'=2*A1^2/(O-A)) (hF : Ftime= -3*A2) :
    β'+α'/(O-A)-α*(O'-Ftime)/(O-A)^2=
      -3*(α*A2/(O-A)^2+2*α*A1^2/(O-A)^3) := by
  have h : O-A≠0 := sub_ne_zero.2 hgap.symm
  rw [hα,hβ,hO,hF]
  field_simp [h]
  ring

/-- The complete combined retargeted chart, with no intermediate
stochastic clock, gives the exact nonlinear two-gap drift after
its own quadratic-variation clock. -/
theorem combined_retarget_driver_drift {k ρ A B C O α A1 A2 l : ℝ}
    (hAB : A<B) (hBC : B<C) (hCO : C<O) (hα : 0<α) (hA1 : A1≠0)
    (hq : A1*l+(k/2-3)*A2=A1^2*((k-6)/(A-O)+
      intermediateG k ρ (intermediateCross A B C O)*(1/(A-B)-1/(A-C)))) :
    let H₁ := α*A1/(O-A)^2
    let H₂ := α*A2/(O-A)^2+2*α*A1^2/(O-A)^3
    let X := α*(1/(O-B)-1/(O-A))
    let Y := α*(1/(O-C)-1/(O-A))
    (H₁*l+(k/2-3)*H₂)/H₁^2=intermediateJ k ρ X Y := by
  intro H₁ H₂ X Y
  have hOA : O-A≠0 := sub_ne_zero.2 ((hAB.trans (hBC.trans hCO)).ne')
  have he := intermediate_image_retarget_drift (k:=k) (ρ:=ρ) hAB hBC hCO
  dsimp only at he
  rw [intermediateJ_scale hα.ne']
  rw [←he]
  dsimp [H₁,H₂]
  rw [show α*A1/(O-A)^2*l+(k/2-3)*(α*A2/(O-A)^2+2*α*A1^2/(O-A)^3)=
    α/(O-A)^2*(A1*l+(k/2-3)*A2)+(k/2-3)*2*α*A1^2/(O-A)^3 by ring,hq]
  field_simp [hOA,hA1,hα.ne']
  ring

end IGBlueprint.Lib.N3_2
