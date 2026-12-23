import IGBlueprint.Lib.N79_1FedChaBac
import IGBlueprint.Lib.N79_1PosStaCodE
import IGBlueprint.Lib.N79_1PosFtmTur
import IGBlueprint.Lib.N72_4FinMrgPts
import IGBlueprint.Lib.N48_3FinKrd

/-!
# Node 78.1, `CatchContStep`: the slit chart as a coordinate on a window with a flat side

`Slt σ g a`: `g` is a conformal map of the half-plane which is real on the open ray of the side `σ`, and `a` is the argument of `g'`, zero on this ray.
`fit`: a compact set of the closed half-plane which misses the closed ray of the other side is, by `ζ ↦ σ ζ²`, the image of a set in a half disc whose diameter is in the ray.
`exists_crd`: the image under `g` of such a set is in a window with a flat side, on which the field `h` is the field `g`-pulled `h` in the coordinate `g⁻¹`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mcc

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2FinLaw (argMul argInv)
open IGBlueprint.Lib.N72_4Fin IGBlueprint.Lib.N72_4Fin.Mg
open IGBlueprint.Lib.N79_1Fed.Cha (Good real_mem bk bk_left exists_ext exists_turn)

structure Slt (σ : Side) (g : ℂ → ℂ) (a : ℂ → ℝ) : Prop where
  diff : DifferentiableOn ℂ g H
  inj : InjOn g H
  maps : MapsTo g H H
  cont : ContinuousOn g {z | 0 ≤ z.im}
  lift : Lift H g a
  real : ∀ t : ℝ, 0 < σ.sign * t → (g t).im = 0
  van : ∀ t : ℝ, 0 < σ.sign * t → Tendsto a (𝓝[H] (t : ℂ)) (𝓝 0)

/-- The square of the side `σ`. -/
def sq (σ : Side) (ζ : ℂ) : ℂ := (σ.sign : ℂ) * ζ ^ 2

variable {σ : Side}

theorem sgn_cases (σ : Side) : σ.sign = 1 ∨ σ.sign = -1 := by cases σ <;> simp [Side.sign]

theorem sq_im (σ : Side) (ζ : ℂ) : (sq σ ζ).im = 2 * (σ.sign * ζ.re) * ζ.im := by
  unfold sq; rw [pow_two, Complex.im_ofReal_mul, Complex.mul_im]; ring

theorem sq_real (σ : Side) (t : ℝ) : sq σ (t : ℂ) = ((σ.sign * t ^ 2 : ℝ) : ℂ) := by unfold sq; push_cast; ring

theorem sq_diff (σ : Side) : Differentiable ℂ (sq σ) := by unfold sq; fun_prop

theorem sq_deriv (σ : Side) (ζ : ℂ) : HasDerivAt (sq σ) (2 * ((σ.sign : ℂ) * ζ)) ζ := by
  have h := ((hasDerivAt_pow 2 ζ).const_mul (σ.sign : ℂ))
  refine h.congr_deriv ?_
  push_cast; ring

theorem sq_inj (σ : Side) : InjOn (sq σ) {ζ | 0 < σ.sign * ζ.re} := by
  intro u hu v hv e
  have hu : 0 < σ.sign * u.re := hu
  have hv : 0 < σ.sign * v.re := hv
  have hs : (σ.sign : ℂ) ≠ 0 := by rcases sgn_cases σ with h | h <;> simp [h]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (mul_left_cancel₀ hs e) with h | h
  · exact h
  · have : u.re = -v.re := by rw [h]; simp
    rw [this] at hu; linarith

/-- The points of a ball about `σ M` of radius `M` are on the side `σ`. -/
theorem side_ball {M : ℝ} {ζ : ℂ} (h : ζ ∈ ball ((σ.sign * M : ℝ) : ℂ) M) : 0 < σ.sign * ζ.re := by
  have h1 := (Complex.abs_re_le_norm _).trans_lt (mem_ball_iff_norm.1 h)
  rw [Complex.sub_re, Complex.ofReal_re] at h1
  have h2 := abs_lt.1 h1
  rcases sgn_cases σ with e | e <;> rw [e] at h2 ⊢ <;> linarith [h2.1, h2.2]

/-- **The half disc for a compact set.** -/
theorem fit {K : Set ℂ} (hK : IsCompact K) (hc : ∀ w ∈ K, 0 ≤ w.im ∧ (w.im = 0 → 0 < σ.sign * w.re)) :
    ∃ M R₁ : ℝ, 0 < R₁ ∧ R₁ < M ∧ ∀ w ∈ K, ∃ ζ ∈ ball ((σ.sign * M : ℝ) : ℂ) R₁, 0 ≤ ζ.im ∧ sq σ ζ = w := by
  have hs2 : σ.sign * σ.sign = 1 := by rcases sgn_cases σ with h | h <;> simp [h]
  have hs2' : (σ.sign : ℂ) * (σ.sign : ℂ) = 1 := by exact_mod_cast hs2
  let ρ : ℂ → ℂ := fun w => (σ.sign : ℂ) * ((σ.sign : ℂ) * w) ^ ((1:ℂ) / 2)
  have hsl : ∀ w ∈ K, (σ.sign : ℂ) * w ∈ Complex.slitPlane := fun w hw => by
    obtain ⟨h1, h2⟩ := hc w hw
    rw [Complex.mem_slitPlane_iff, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    by_cases h0 : w.im = 0
    · exact .inl (h2 h0)
    · exact .inr (mul_ne_zero (by rcases sgn_cases σ with h | h <;> simp [h]) h0)
  have hre : ∀ w ∈ K, 0 < (((σ.sign : ℂ) * w) ^ ((1:ℂ) / 2)).re := fun w hw => by
    have h1 := hsl w hw
    have h0 := Complex.slitPlane_ne_zero h1
    have e : ((1:ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [Complex.cpow_def_of_ne_zero h0, Complex.exp_re]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
    have h2 : (Complex.log ((σ.sign : ℂ) * w) * (1 / 2)).im = ((σ.sign : ℂ) * w).arg / 2 := by
      rw [e, Complex.im_mul_ofReal, Complex.log_im]; ring
    rw [h2]
    have h3 := Complex.neg_pi_lt_arg ((σ.sign : ℂ) * w)
    have h4 := lt_of_le_of_ne (Complex.arg_le_pi ((σ.sign : ℂ) * w)) (Complex.mem_slitPlane_iff_arg.1 h1).1
    exact ⟨by linarith, by linarith⟩
  have hρre : ∀ w ∈ K, 0 < σ.sign * (ρ w).re := fun w hw => by
    show 0 < σ.sign * ((σ.sign : ℂ) * _).re
    rw [Complex.re_ofReal_mul, ← mul_assoc, hs2, one_mul]; exact hre w hw
  have hρ2 : ∀ w ∈ K, sq σ (ρ w) = w := fun w hw => by
    show (σ.sign : ℂ) * ((σ.sign : ℂ) * ((σ.sign : ℂ) * w) ^ ((1:ℂ) / 2)) ^ 2 = w
    rw [mul_pow, ← Complex.cpow_nat_mul]
    have : ((2:ℕ) : ℂ) * (1 / 2) = 1 := by norm_num
    rw [this, Complex.cpow_one, pow_two, hs2', one_mul, ← mul_assoc, hs2', one_mul]
  have hρc : ContinuousOn ρ K := fun w hw => by
    refine (ContinuousAt.mul continuousAt_const ?_).continuousWithinAt
    exact (by fun_prop : ContinuousAt (fun w : ℂ => (σ.sign : ℂ) * w) w).cpow continuousAt_const (hsl w hw)
  have hK' := hK.image_of_continuousOn hρc
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨2, 1, one_pos, by norm_num, fun w hw => absurd hw (notMem_empty _)⟩
  obtain ⟨ζ₀, ⟨w₀, hw₀, e₀⟩, hmin⟩ := hK'.exists_isMinOn (hne.image ρ) (f := fun ζ : ℂ => σ.sign * ζ.re) (by fun_prop)
  set δ := σ.sign * ζ₀.re with hδ
  have hδ0 : 0 < δ := by rw [hδ, ← e₀]; exact hρre _ hw₀
  obtain ⟨B, hB⟩ := hK'.isBounded.exists_norm_le
  have hM : B ^ 2 / δ * δ = B ^ 2 := div_mul_cancel₀ _ hδ0.ne'
  have hq : 0 ≤ B ^ 2 / δ := by positivity
  refine ⟨B ^ 2 / δ + 1 + δ, B ^ 2 / δ + 1 + δ - δ / 2, by linarith, by linarith, fun w hw => ⟨ρ w, ?_, ?_, hρ2 w hw⟩⟩
  · set M := B ^ 2 / δ + 1 + δ with hMd
    have h1 : δ ≤ σ.sign * (ρ w).re := hmin (mem_image_of_mem ρ hw)
    have h2 := hB _ (mem_image_of_mem ρ hw)
    rw [mem_ball_iff_norm]
    refine lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_
    have h3 : ‖ρ w - ((σ.sign * M : ℝ) : ℂ)‖ ^ 2 = ‖ρ w‖ ^ 2 - 2 * M * (σ.sign * (ρ w).re) + M ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
      linear_combination M ^ 2 * hs2
    rw [h3]
    have h4 : ‖ρ w‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have hM0 : 0 < M := by linarith
    have h5 : M * δ ≤ M * (σ.sign * (ρ w).re) := mul_le_mul_of_nonneg_left h1 hM0.le
    have h6 : B ^ 2 < M * δ := by rw [hMd]; nlinarith
    nlinarith [sq_nonneg δ]
  · have h1 := sq_im σ (ρ w)
    rw [hρ2 w hw] at h1
    have h2 := (hc w hw).1
    have h3 := hρre w hw
    by_contra h4
    have h5 : 2 * (σ.sign * (ρ w).re) * (ρ w).im < 0 := mul_neg_of_pos_of_neg (by linarith) (not_le.1 h4)
    linarith

end IGBlueprint.Lib.N78_Mcc
