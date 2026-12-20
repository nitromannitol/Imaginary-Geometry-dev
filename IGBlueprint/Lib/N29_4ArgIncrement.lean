import IGBlueprint.Lib.N29_4UniformArg

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_4

/-- On the upper half-plane the first-order remainder of an argument
increment is quadratic in the relative increment. -/
theorem arg_increment_linear {z z' : ℂ} (hz : 0 < z.im) (hz' : 0 < z'.im)
    (h : 2*‖z'-z‖ ≤ ‖z‖) :
    |z'.arg-z.arg-((z'-z)/z).im| ≤ ‖z'-z‖^2/‖z‖^2 := by
  have hz0 : z ≠ 0 := by intro he; simp [he] at hz
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  let δ := (z'-z)/z
  have hδ : ‖δ‖ ≤ 1/2 := by dsimp [δ]; rw [norm_div,div_le_iff₀ hn]; linarith
  have hq : z'/z = 1+δ := by dsimp [δ]; field_simp; ring
  have hh := arg_one_add_im hδ
  rw [←hq,←arg_sub_arg hz' hz] at hh
  simpa [δ,norm_div,div_pow] using hh

/-- A Lipschitz estimate for argument increments under the same margin. -/
theorem arg_increment_bound {z z' : ℂ} (hz : 0 < z.im) (hz' : 0 < z'.im)
    (h : 2*‖z'-z‖ ≤ ‖z‖) :
    |z'.arg-z.arg| ≤ 2*‖z'-z‖/‖z‖ := by
  have hz0 : z ≠ 0 := by intro he; simp [he] at hz
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  let δ := (z'-z)/z
  have hδ : ‖δ‖ ≤ 1/2 := by dsimp [δ]; rw [norm_div,div_le_iff₀ hn]; linarith
  have hq : z'/z = 1+δ := by dsimp [δ]; field_simp; ring
  have hh := abs_arg_one_add hδ
  rw [←hq,←arg_sub_arg hz' hz] at hh
  simpa [δ,norm_div,mul_div_assoc] using hh

/-- Two complex values in the right half-plane have a principal argument
difference equal to the principal argument of their quotient. -/
theorem arg_sub_arg_right {z z' : ℂ} (hz : 0 < z.re) (hz' : 0 < z'.re) :
    z'.arg-z.arg = (z'/z).arg := by
  have hz0 : z ≠ 0 := by intro he; simp [he] at hz
  have hz'0 : z' ≠ 0 := by intro he; simp [he] at hz'
  have h1 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hz))
  have h2 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hz'))
  have e1 : (z'/z).arg = ((((z'/z).arg : ℝ) : Real.Angle)).toReal :=
    (Real.Angle.toReal_coe_eq_self_iff.2 ⟨neg_pi_lt_arg _,arg_le_pi _⟩).symm
  rw [e1,arg_div_coe_angle hz'0 hz0,←Real.Angle.coe_sub,
    Real.Angle.toReal_coe_eq_self_iff.2 ⟨by linarith,by linarith⟩]

theorem arg_increment_bound_right {z z' : ℂ} (hz : 0 < z.re) (hz' : 0 < z'.re)
    (h : 2*‖z'-z‖ ≤ ‖z‖) :
    |z'.arg-z.arg| ≤ 2*‖z'-z‖/‖z‖ := by
  have hz0 : z ≠ 0 := by intro he; simp [he] at hz
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  let δ := (z'-z)/z
  have hδ : ‖δ‖ ≤ 1/2 := by dsimp [δ]; rw [norm_div,div_le_iff₀ hn]; linarith
  have hq : z'/z = 1+δ := by dsimp [δ]; field_simp; ring
  have hh := abs_arg_one_add hδ
  rw [←hq,←arg_sub_arg_right hz hz'] at hh
  simpa [δ,norm_div,mul_div_assoc] using hh

end IGBlueprint.Lib.N29_4
