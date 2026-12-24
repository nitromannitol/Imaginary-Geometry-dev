import IGBlueprint.Lib.N11_4TfaCut
import IGBlueprint.Lib.N11_4TffGat
import IGBlueprint.Lib.N11_4SrbBak

/-! # Node 11.4, `ExitStep`: the half circle at one level

`arcAt e ℓ θ`, `0 ≤ θ ≤ π`: the points of the closed half plane at the level `ℓ` of the end `e`. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgi
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4

/-- The half circle at the level `ℓ`. -/
def arcAt (e : End) (ℓ θ : ℝ) : Sph := pt ((Real.exp (e.sign * ℓ) : ℂ) * Complex.exp (θ * Complex.I))

variable {e : End} {ℓ : ℝ}

theorem arcAt_cont : Continuous (arcAt e ℓ) := OnePoint.continuous_coe.comp (by fun_prop)

theorem arcAt_norm (θ : ℝ) : ‖(Real.exp (e.sign * ℓ) : ℂ) * Complex.exp (θ * Complex.I)‖ = Real.exp (e.sign * ℓ) := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

theorem arcAt_im (θ : ℝ) : ((Real.exp (e.sign * ℓ) : ℂ) * Complex.exp (θ * Complex.I)).im = Real.exp (e.sign * ℓ) * Real.sin θ := by
  rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

theorem arcAt_cl {θ : ℝ} (h : θ ∈ Icc 0 Real.pi) : arcAt e ℓ θ ∈ closure half := by
  refine StrongMarkov.pt_mem_closure_half' ?_
  rw [arcAt_im]; exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_mem_Icc h)

theorem arcAt_pi : arcAt e ℓ Real.pi ∉ half := by
  rintro ⟨z, hz, h⟩
  have h1 := congrArg Complex.im (OnePoint.coe_injective h)
  rw [arcAt_im, Real.sin_pi, mul_zero] at h1
  exact hz.ne' h1

theorem arcAt_level (θ : ℝ) : arcAt e ℓ θ ∈ extendedLevel e ℓ := by
  have hl : Real.log ‖(Real.exp (e.sign * ℓ) : ℂ) * Complex.exp (θ * Complex.I)‖ = e.sign * ℓ := by rw [arcAt_norm, Real.log_exp]
  refine ⟨?_, ?_⟩
  · rintro (h | ⟨-, h⟩)
    · exact OnePoint.coe_ne_infty _ h
    · exact h.ne' hl
  · rintro (h | ⟨-, h⟩)
    · have := arcAt_norm (e := e) (ℓ := ℓ) θ
      rw [OnePoint.coe_injective h, norm_zero] at this
      exact (Real.exp_pos _).ne this
    · exact h.ne hl

/-- Every point of the half plane at this level is on the half circle. -/
theorem arcAt_onto {p : Sph} (hp : p ∈ half) (h : p ∈ extendedLevel e ℓ) : ∃ θ ∈ Icc 0 Real.pi, arcAt e ℓ θ = p := by
  obtain ⟨w, hw, rfl⟩ := hp
  have hw' : 0 < w.im := hw
  have h0 : w ≠ 0 := fun k => by rw [k] at hw'; exact lt_irrefl _ hw'
  obtain ⟨h1, h2⟩ := h
  have e1 : Real.log ‖w‖ = e.sign * ℓ := by
    refine le_antisymm (not_lt.1 fun k => h1 (Or.inr ⟨fun k' => h0 (OnePoint.coe_injective k'), k⟩)) (not_lt.1 fun k => h2 (Or.inr ⟨OnePoint.coe_ne_infty _, k⟩))
  refine ⟨w.arg, ⟨Complex.arg_nonneg_iff.2 hw'.le, Complex.arg_le_pi _⟩, congrArg pt ?_⟩
  rw [← e1, Real.exp_log (norm_pos_iff.2 h0)]
  exact Complex.norm_mul_exp_arg_mul_I w

/-- A point at the level `ℓ` is not in the levels from `d ≥ ℓ` on. -/
theorem arcAt_far {d : ℝ} (hd : ℓ ≤ d) (θ : ℝ) : arcAt e ℓ θ ∉ e.near d := fun h =>
  N11_4Srb.not_level (N11_4Rdn.near_mono hd h) (arcAt_level θ)

/-- Where a way leaves the levels from `ℓ` on it is at the level `ℓ`. -/
theorem level_of_exit {J : Junction} (hL : 0 < J.L) {p : Sph} (h : p ∉ J.e.near ℓ) (h' : p ∈ closure (J.e.near ℓ)) : p ∈ extendedLevel J.e ℓ :=
  (N11_4Tfa.level_near hL).2 ⟨h, fun _ hd => N11_4Rfl.closure_near_sub hd h'⟩

end IGBlueprint.Lib.N11_4Tgi
