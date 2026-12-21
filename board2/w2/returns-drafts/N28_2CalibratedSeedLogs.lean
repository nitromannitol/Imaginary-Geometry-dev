import IGBlueprint.Lib.N28_2RelativeLogPath

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N29_1

/-- Holomorphic derivative and centered quotient logarithms use
one actual prescribed derivative argument and the same seed value.
Their difference is consequently small in a fixed seed ball. -/
theorem calibrated_seed_logs {U : Set ℂ} (ho : IsOpen U) (hc : IsSimplyConnected U)
    {F : ℂ→ℂ} (hF : DifferentiableOn ℂ F U) (hi : InjOn F U)
    {α : ℂ→ℝ} (hα : Lift U F α) {x : ℂ} (hx : x∈U) :
    ∃ D K : ℂ→ℂ,DifferentiableOn ℂ D U ∧ DifferentiableOn ℂ K U ∧
      (∀ z∈U,Complex.exp (D z)=deriv F z ∧ (D z).im=α z ∧
        Complex.exp (K z)=N4_2.dd F z x) ∧ D x=K x := by
  have hN (z : ℂ) (hz : z∈U) : deriv F z≠0 := (hα.2 z hz).1
  have hFd := hF.deriv ho
  obtain ⟨D₀,hD₀,hDe₀⟩ := Complex.exists_continuousOn_eqOn_exp_comp hc ho hFd.continuousOn
    (by rintro ⟨z,hz,he⟩;exact hN z hz he)
  have hA (z : ℂ) (hz : z∈U) : ArgOf (D₀ z).im (deriv F z) := by
    rw [←hDe₀ hz]
    exact argOf_exp_im _
  obtain ⟨n,hn⟩ := ArcTurn.argOf_sub (hA x hx) (hα.2 x hx)
  let d : ℂ := (n:ℂ)*(2*Real.pi)*Complex.I
  let D := fun z=>D₀ z-d
  have hdExp : Complex.exp d=1 := by rw [d,mul_assoc,Complex.exp_int_mul_two_pi_mul_I]
  have hDe (z : ℂ) (hz : z∈U) : Complex.exp (D z)=deriv F z := by
    rw [D,Complex.exp_sub,hDe₀ hz,hdExp,div_one]
  have hDc : ContinuousOn D U := hD₀.sub continuousOn_const
  have hDd : DifferentiableOn ℂ D U := fun z hz=>
    (differentiableAt_of_exp_eq ho hFd hDc hDe hz).differentiableWithinAt
  have hDArg (z : ℂ) (hz : z∈U) : ArgOf (D z).im (deriv F z) := by
    rw [←hDe z hz];exact argOf_exp_im _
  have hDx : (D x).im=α x := by
    dsimp [D,d]
    simp [Complex.mul_im,fullTurn] at hn ⊢
    linarith
  have hDi (z : ℂ) (hz : z∈U) : (D z).im=α z := by
    have he := arg_lifts_sub_const hc.isPathConnected.isConnected.isPreconnected
      (Complex.continuous_im.comp_continuousOn hDc) hα.1
      (fun z hz=>⟨hDArg z hz,hα.2 z hz⟩) hz hx
    linarith
  obtain ⟨K₀,hK₀,hKe₀⟩ := centered_chart_log ho hc hF hi hx
  have hEq : Complex.exp (D x)=Complex.exp (K₀ x) := by rw [hDe x hx,hKe₀ x hx,N4_2.dd,if_pos rfl]
  obtain ⟨m,hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 hEq
  let k : ℂ := (m:ℂ)*(2*Real.pi)*Complex.I
  let K := fun z=>K₀ z+k
  have hKx : D x=K x := by dsimp [K,k];rw [hm];ring
  refine ⟨D,K,hDd,hK₀.add differentiableOn_const,fun z hz=>⟨hDe z hz,hDi z hz,?_⟩,hKx⟩
  rw [K,Complex.exp_add,hKe₀ z hz,k,mul_assoc,Complex.exp_int_mul_two_pi_mul_I,mul_one]

end IGBlueprint.Lib.N28_2
