import IGBlueprint.Lib.N3_2ZhanV
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N3_2

/-- The normalized hypergeometric factor has its prescribed unit value at
zero cross-ratio (including zero force). -/
theorem intermediateU_zero {k ρ : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) : intermediateU k ρ 0=1 := by
  by_cases h : ρ=0
  · simp [intermediateU,h]
  · have ha : 0<2*ρ/k := div_pos (mul_pos (by norm_num) (lt_of_le_of_ne hρ (Ne.symm h))) hk
    have hq : 0<4/k-1 := sub_pos.mpr ((lt_div_iff₀ hk).2 (by linarith))
    rw [intermediateU,if_neg h]
    exact div_self (eulerIntegral_pos ha hq (by norm_num)).ne'

/-- After replacing the two zero seed gaps by divided differences,
Zhan's extended density (4.37) cancels exactly on an axis. Here g is the
remote force gap, d the force-force gap, and A the chart derivative. -/
theorem intermediate_density_axis {k ρ g d A : ℝ} (hk : 0<k) (hg : 0<g) (hd : 0<d) (hA : 0<A) :
    let α := (6-k)/(2*k)
    let τ := (ρ+2)*(k-6-ρ)/(2*k)
    let δ := -ρ*(k-4-ρ)/(4*k)
    g^(-(k-6-ρ)/k)*d^(-ρ*(k-6-ρ)/(2*k))*A^(τ/2)*
      (A/d^2)^δ*(d*g)^(-ρ/k)*(A/g^2)^α*A^(ρ/k)=1 := by
  dsimp only
  have hd2 : 0<d^2 := by positivity
  have hg2 : 0<g^2 := by positivity
  rw [Real.rpow_def_of_pos hg,Real.rpow_def_of_pos hd,Real.rpow_def_of_pos hA,
    Real.rpow_def_of_pos (div_pos hA hd2),Real.rpow_def_of_pos (mul_pos hd hg),
    Real.rpow_def_of_pos (div_pos hA hg2),Real.rpow_def_of_pos hA]
  rw [Real.log_div hA.ne' hd2.ne',Real.log_pow,Real.log_mul hd.ne' hg.ne',Real.log_div hA.ne' hg2.ne',Real.log_pow]
  simp only [←Real.exp_add]
  rw [←Real.exp_zero]
  congr 1
  field_simp [hk.ne']
  ring

end IGBlueprint.Lib.N3_2
