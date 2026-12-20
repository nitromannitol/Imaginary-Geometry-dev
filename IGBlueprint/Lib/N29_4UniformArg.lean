import IGBlueprint.Lib.N29_4UniformMarks
import IGBlueprint.Lib.N29_4MeanRead
import IGBlueprint.Lib.N29_4ShiftRead

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE

/-- Uniform estimate of the calibrated derivative argument on the high ray. -/
theorem uniform_high_arg_decay {a : HalfPath} (ha : a.valid) (t : ℝ≥0) {R r : ℝ}
    (hR : 0 < R) (hK : fillH (a.track t) ⊆ closedBall (0 : ℂ) R) (hr : 8*R < r) :
    |a.argDeriv t (r*I)| ≤ 32*R^2/r^2 := by
  have hr0 : 0 < r := by linarith
  have hD := uniform_high_deriv_decay ha t hR hK hr
  have hsmall : ‖deriv (a.g t) (r*I)-1‖ ≤ 1/2 := hD.trans (by
    apply (div_le_iff₀ (sq_pos_of_pos hr0)).2
    nlinarith)
  rw [high_arg_eq ha t hR hK hr]
  have h := abs_arg_one_add hsmall
  rw [show 1+(deriv (a.g t) (r*I)-1) = deriv (a.g t) (r*I) by ring] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hD (by norm_num : 0 ≤ (2 : ℝ))).trans_eq (by ring))

/-- Uniform inverse-height estimate for the argument relative to a bounded
real force mark, after subtraction of its limiting angle. -/
theorem uniform_high_mark_arg {a : HalfPath} (ha : a.valid) (t : ℝ≥0) {R B r u : ℝ}
    (hR : 0 < R) (hK : fillH (a.track t) ⊆ closedBall (0 : ℂ) R)
    (hB : |u| ≤ B) (hr : 8*R+4*B+2 < r) :
    |r*((a.g t (r*I)-u).arg-π/2)| ≤ 8*R^2+2*B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hB
  have hr0 : 0 < r := by linarith
  let z := (r : ℂ)*I
  have hzN : ‖z‖ = r := by simp [z,abs_of_pos hr0]
  have hzH : 0 < z.im := by simpa [z,mul_im] using hr0
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by rw [hzN]; exact hr0)
  have hg := uniform_map_decay ha t hR hK (show z ∈ H from hzH) (by rw [hzN]; linarith)
  rw [hzN] at hg
  have hzE := highBump_survives ha hR hK (show 8*R+2 < r by linarith) le_rfl (mem_closedBall_self zero_le_one)
  have hy : 0 < (a.g t z-(u : ℂ)).im := by
    simp only [sub_im,ofReal_im,sub_zero]
    exact (actual_mapOut ha t).1.2.mapsTo (by
      change z ∈ H \ fillH (a.track t)
      rw [←exterior_eq_fill ha]
      exact hzE)
  let δ := (a.g t z-(u : ℂ)-z)/z
  have hδ : ‖δ‖ ≤ (4*R^2/r+B)/r := by
    rw [show δ = ((a.g t z-z)-(u : ℂ))/z by congr 1; ring,
      norm_div,hzN]
    apply div_le_div_of_nonneg_right _ hr0.le
    exact (norm_sub_le _ _).trans (by simpa using add_le_add hg hB)
  have hsmall : ‖δ‖ ≤ 1/2 := hδ.trans (by
    rw [div_le_iff₀ hr0]
    have h1 : 4*R^2/r ≤ r/4 := by
      rw [div_le_iff₀ hr0]; nlinarith
    linarith)
  have hq : (a.g t z-(u : ℂ))/z = 1+δ := by
    dsimp [δ]
    field_simp
    ring
  have harg := abs_arg_one_add hsmall
  rw [←hq,←arg_sub_arg hy hzH,show z.arg = π/2 by rw [show z = I*(r : ℂ) by simp [z,mul_comm],arg_mul_real hr0,arg_I]] at harg
  change |r*((a.g t z-(u : ℂ)).arg-π/2)| ≤ _
  rw [abs_mul,abs_of_pos hr0]
  calc
    r*|(a.g t z-(u : ℂ)).arg-π/2| ≤ r*(2*((4*R^2/r+B)/r)) :=
      mul_le_mul_of_nonneg_left (harg.trans (mul_le_mul_of_nonneg_left hδ (by norm_num))) hr0.le
    _ = 2*(4*R^2/r+B) := by field_simp
    _ ≤ 8*R^2+2*B := by
      have h := div_le_self (show 0 ≤ 4*R^2 by positivity) (show 1 ≤ r by linarith)
      linarith

end IGBlueprint.Lib.N29_4
