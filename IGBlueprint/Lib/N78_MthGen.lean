import IGBlueprint.Lib.N78_MthIto
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-!
# Node 78.1, thin seed lines: the supersolution

State `z = (θ, φ, h, L)`: the angles of the point seen from the driver and from the mark, the height `h = -log |g_t(w)|`, the logarithm of the relative
conformal radius. With `s = (4 - κ)/2`, `a = s (4 - κ)(8 + κ)/32`, `ρ = 2 - κ` let
`F = (sinh h)^a (cosh h - cos θ)^(-s/2) (cosh h - cos φ)^(-sρ/4)`. `gen_nonpos`: for small `α > 0` the generator of the radial ray of weight `ρ`
is `≤ 0` on `G = e^{-αL} (1 + F)`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N78_Mth

/-- The state space `(θ, φ, h, L)`. -/
abbrev Sz := ℝ × ℝ × ℝ × ℝ

def sx (κ : ℝ) : ℝ := (4 - κ) / 2
def ax (κ : ℝ) : ℝ := sx κ * (4 - κ) * (8 + κ) / 32

/-- The three positive factors. -/
def pp (z : Sz) : ℝ := Real.cosh z.2.2.1 - Real.cos z.1
def rr (z : Sz) : ℝ := Real.cosh z.2.2.1 - Real.cos z.2.1
def Fk (κ : ℝ) (z : Sz) : ℝ := Real.sinh z.2.2.1 ^ ax κ * pp z ^ (-(sx κ / 2)) * rr z ^ (-(sx κ * (2 - κ) / 4))
def Gk (κ α : ℝ) (z : Sz) : ℝ := Real.exp (-α * z.2.2.2) * (1 + Fk κ z)

/-- The region off the circle. -/
def Oz : Set Sz := {z | 0 < z.2.2.1}

/-- The direction of the noise. -/
def nz (κ : ℝ) : Sz := (-Real.sqrt κ, 0, 0, 0)

theorem isOpen_Oz : IsOpen Oz := isOpen_lt continuous_const (by fun_prop)

theorem one_lt_ch {h : ℝ} (h0 : 0 < h) : 1 < Real.cosh h := Real.one_lt_cosh.2 h0.ne'

theorem pp_pos {z : Sz} (h : z ∈ Oz) : 0 < pp z := by
  have := one_lt_ch h
  have := Real.cos_le_one z.1
  unfold pp; linarith

theorem rr_pos {z : Sz} (h : z ∈ Oz) : 0 < rr z := by
  have := one_lt_ch h
  have := Real.cos_le_one z.2.1
  unfold rr; linarith

theorem sh_pos {z : Sz} (h : z ∈ Oz) : 0 < Real.sinh z.2.2.1 := Real.sinh_pos_iff.2 h

theorem Fk_pos {κ : ℝ} {z : Sz} (h : z ∈ Oz) : 0 < Fk κ z :=
  mul_pos (mul_pos (Real.rpow_pos_of_pos (sh_pos h) _) (Real.rpow_pos_of_pos (pp_pos h) _)) (Real.rpow_pos_of_pos (rr_pos h) _)

theorem measurable_Gk (κ α : ℝ) : Measurable (Gk κ α) := by
  unfold Gk Fk pp rr
  fun_prop

theorem contDiffOn_Fk (κ : ℝ) {n : ℕ} : ContDiffOn ℝ n (Fk κ) Oz := by
  have h1 : ContDiff ℝ n fun z : Sz => Real.sinh z.2.2.1 := Real.contDiff_sinh.comp (by fun_prop)
  have h2 : ContDiff ℝ n pp := (Real.contDiff_cosh.comp (by fun_prop)).sub (Real.contDiff_cos.comp (by fun_prop))
  have h3 : ContDiff ℝ n rr := (Real.contDiff_cosh.comp (by fun_prop)).sub (Real.contDiff_cos.comp (by fun_prop))
  exact ((h1.contDiffOn.rpow_const_of_ne fun z hz => (sh_pos hz).ne').mul (h2.contDiffOn.rpow_const_of_ne fun z hz => (pp_pos hz).ne')).mul
    (h3.contDiffOn.rpow_const_of_ne fun z hz => (rr_pos hz).ne')

theorem contDiffOn_Gk (κ α : ℝ) {n : ℕ} : ContDiffOn ℝ n (Gk κ α) Oz :=
  (Real.contDiff_exp.comp (by fun_prop : ContDiff ℝ n fun z : Sz => -α * z.2.2.2)).contDiffOn.mul (contDiffOn_const.add (contDiffOn_Fk κ))

/-! ### Derivatives along lines -/

theorem rpow_line {f : ℝ → ℝ} {f' p : ℝ} (h : HasDerivAt f f' 0) (h0 : 0 < f 0) :
    HasDerivAt (fun t => f t ^ p) (f 0 ^ p * (p * f' / f 0)) 0 := by
  refine (h.rpow_const (p := p) (Or.inl h0.ne')).congr_deriv ?_
  rw [Real.rpow_sub_one h0.ne']; ring

theorem lin1 (a v : ℝ) : HasDerivAt (fun t : ℝ => a + t * v) v 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v).const_add a

/-- The logarithmic derivative of `F` in the direction `v`. -/
def lam (κ : ℝ) (z v : Sz) : ℝ :=
  ax κ * Real.cosh z.2.2.1 / Real.sinh z.2.2.1 * v.2.2.1 - sx κ / 2 * (Real.sinh z.2.2.1 * v.2.2.1 + Real.sin z.1 * v.1) / pp z -
    sx κ * (2 - κ) / 4 * (Real.sinh z.2.2.1 * v.2.2.1 + Real.sin z.2.1 * v.2.1) / rr z

theorem Fk_line {κ : ℝ} {z : Sz} (hz : z ∈ Oz) (v : Sz) : HasDerivAt (fun t : ℝ => Fk κ (z + t • v)) (Fk κ z * lam κ z v) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => Real.sinh (z.2.2.1 + t * v.2.2.1)) (Real.cosh z.2.2.1 * v.2.2.1) 0 := by simpa using (lin1 z.2.2.1 v.2.2.1).sinh
  have hc : HasDerivAt (fun t : ℝ => Real.cosh (z.2.2.1 + t * v.2.2.1)) (Real.sinh z.2.2.1 * v.2.2.1) 0 := by simpa using (lin1 z.2.2.1 v.2.2.1).cosh
  have h2 : HasDerivAt (fun t : ℝ => Real.cosh (z.2.2.1 + t * v.2.2.1) - Real.cos (z.1 + t * v.1)) (Real.sinh z.2.2.1 * v.2.2.1 + Real.sin z.1 * v.1) 0 := by
    refine (hc.sub (lin1 z.1 v.1).cos).congr_deriv ?_
    simp
  have h3 : HasDerivAt (fun t : ℝ => Real.cosh (z.2.2.1 + t * v.2.2.1) - Real.cos (z.2.1 + t * v.2.1)) (Real.sinh z.2.2.1 * v.2.2.1 + Real.sin z.2.1 * v.2.1) 0 := by
    refine (hc.sub (lin1 z.2.1 v.2.1).cos).congr_deriv ?_
    simp
  have hp := pp_pos hz
  have hr := rr_pos hz
  have hs := sh_pos hz
  have k1 := rpow_line (p := ax κ) h1 (by simpa using hs)
  have k2 := rpow_line (p := -(sx κ / 2)) h2 (by simpa [pp] using hp)
  have k3 := rpow_line (p := -(sx κ * (2 - κ) / 4)) h3 (by simpa [rr] using hr)
  refine ((k1.mul k2).mul k3).congr_deriv ?_
  simp only [zero_mul, add_zero, Fk, lam, Pi.mul_apply]
  rw [show Real.cosh z.2.2.1 - Real.cos z.1 = pp z from rfl, show Real.cosh z.2.2.1 - Real.cos z.2.1 = rr z from rfl]
  ring

theorem exp_line (α : ℝ) (z v : Sz) : HasDerivAt (fun t : ℝ => Real.exp (-α * (z + t • v).2.2.2)) (Real.exp (-α * z.2.2.2) * (-α * v.2.2.2)) 0 := by
  simpa using ((lin1 z.2.2.2 v.2.2.2).const_mul (-α)).exp

theorem fderiv_eq_line {g : Sz → ℝ} {z v : Sz} {d : ℝ} (hg : DifferentiableAt ℝ g z) (h : HasDerivAt (fun t : ℝ => g (z + t • v)) d 0) : fderiv ℝ g z v = d := by
  have h2 : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have h3 : HasFDerivAt g (fderiv ℝ g z) (z + (0 : ℝ) • v) := by simpa using hg.hasFDerivAt
  exact (h3.comp_hasDerivAt (0 : ℝ) h2).unique h

theorem fderiv_Gk {κ α : ℝ} {z : Sz} (hz : z ∈ Oz) (v : Sz) :
    fderiv ℝ (Gk κ α) z v = Real.exp (-α * z.2.2.2) * (-α * v.2.2.2 * (1 + Fk κ z) + Fk κ z * lam κ z v) := by
  refine fderiv_eq_line (((contDiffOn_Gk κ α (n := 1)).contDiffAt (isOpen_Oz.mem_nhds hz)).differentiableAt (by simp)) ?_
  refine ((exp_line α z v).mul ((Fk_line hz v).const_add 1)).congr_deriv ?_
  simp only [zero_smul, add_zero]
  ring

theorem De_Gk {κ α : ℝ} {z : Sz} (hz : z ∈ Oz) :
    De (nz κ) (Gk κ α) z = Real.exp (-α * z.2.2.2) * (Fk κ z * (Real.sqrt κ * (sx κ / 2) * (Real.sin z.1 / pp z))) := by
  unfold De
  rw [fderiv_Gk hz]
  simp only [nz, lam]
  ring

theorem DeDe_Gk {κ α : ℝ} (hκ : 0 ≤ κ) {z : Sz} (hz : z ∈ Oz) :
    De (nz κ) (De (nz κ) (Gk κ α)) z = Real.exp (-α * z.2.2.2) * (Fk κ z * (κ * (-(sx κ / 2) * (Real.cos z.1 / pp z) +
      sx κ / 2 * (sx κ / 2 + 1) * (Real.sin z.1 ^ 2 / pp z ^ 2)))) := by
  have hp := pp_pos hz
  have hd : DifferentiableAt ℝ (De (nz κ) (Gk κ α)) z :=
    ((De_contDiffOn (n := 1) isOpen_Oz (contDiffOn_Gk κ α) (nz κ)).contDiffAt (isOpen_Oz.mem_nhds hz)).differentiableAt (by simp)
  refine fderiv_eq_line hd ?_
  have h1 : HasDerivAt (fun t : ℝ => Real.sin (z.1 + t * -Real.sqrt κ)) (Real.cos z.1 * -Real.sqrt κ) 0 := by simpa using (lin1 z.1 (-Real.sqrt κ)).sin
  have h2 : HasDerivAt (fun t : ℝ => Real.cosh z.2.2.1 - Real.cos (z.1 + t * -Real.sqrt κ)) (Real.sin z.1 * -Real.sqrt κ) 0 := by
    simpa using (lin1 z.1 (-Real.sqrt κ)).cos.const_sub (Real.cosh z.2.2.1)
  have h3 := h1.div h2 (by simpa [pp] using hp.ne')
  have h4 := (exp_line α z (nz κ)).mul ((Fk_line (κ := κ) hz (nz κ)).mul (h3.const_mul (Real.sqrt κ * (sx κ / 2))))
  have hfun : (fun t : ℝ => De (nz κ) (Gk κ α) (z + t • nz κ)) = fun t => Real.exp (-α * (z + t • nz κ).2.2.2) * (Fk κ (z + t • nz κ) *
      (Real.sqrt κ * (sx κ / 2) * (Real.sin (z.1 + t * -Real.sqrt κ) / (Real.cosh z.2.2.1 - Real.cos (z.1 + t * -Real.sqrt κ))))) := by
    funext t
    rw [De_Gk (z := z + t • nz κ) (by simpa [Oz, nz] using hz)]
    simp [nz, pp]
  rw [hfun]
  refine h4.congr_deriv ?_
  simp only [zero_smul, add_zero, zero_mul, lam, nz, mul_zero, Pi.mul_apply, Pi.div_apply, zero_add]
  rw [show Real.cosh z.2.2.1 - Real.cos z.1 = pp z from rfl]
  have hq : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hκ
  have e : ∀ A B p : ℝ, 0 < p → (A * -Real.sqrt κ * p - B * (B * -Real.sqrt κ)) / p ^ 2 = -Real.sqrt κ * (A / p) + Real.sqrt κ * (B ^ 2 / p ^ 2) := by
    intro A B p hp
    field_simp
    ring
  rw [e _ _ _ hp]
  linear_combination (Real.exp (-α * z.2.2.2) * Fk κ z * (-(sx κ / 2) * (Real.cos z.1 / pp z) +
      sx κ / 2 * (sx κ / 2 + 1) * (Real.sin z.1 ^ 2 / pp z ^ 2))) * hq

/-! ### The algebra of the generator -/

/-- The drift of the state for the value `c` of the force of the mark. -/
def dz (κ : ℝ) (z : Sz) (c : ℝ) : Sz :=
  (Real.sin z.1 / pp z + (2 - κ) / 2 * c, Real.sin z.1 / pp z - c, -(Real.sinh z.2.2.1 / pp z), -(Real.sinh z.2.2.1 / pp z) ^ 2)

/-- The term of the mark is regular. -/
theorem mark_term {C x y : ℝ} (h : Real.sin ((x - y) / 2) ≠ 0) (hp : C - Real.cos x ≠ 0) (hr : C - Real.cos y ≠ 0) :
    Real.cot ((x - y) / 2) * (Real.sin y / (C - Real.cos y) - Real.sin x / (C - Real.cos x)) =
      (1 + Real.cos x * Real.cos y + Real.sin x * Real.sin y - C * (Real.cos x + Real.cos y)) / ((C - Real.cos x) * (C - Real.cos y)) := by
  set d := (x - y) / 2
  set m := (x + y) / 2
  have ex : x = m + d := by simp only [m, d]; ring
  have ey : y = m - d := by simp only [m, d]; ring
  have k1 := Real.sin_sq_add_cos_sq m
  have k2 := Real.sin_sq_add_cos_sq d
  rw [Real.cot_eq_cos_div_sin, div_sub_div _ _ hr hp, div_mul_div_comm, div_eq_div_iff (mul_ne_zero h (mul_ne_zero hr hp)) (mul_ne_zero hp hr)]
  rw [ex, ey, Real.sin_add, Real.sin_sub, Real.cos_add, Real.cos_sub] at *
  set sm := Real.sin m
  set cm := Real.cos m
  set sd := Real.sin d
  set cd := Real.cos d
  have e1 : sm ^ 2 = 1 - cm ^ 2 := by linarith
  have e2 : sd ^ 2 = 1 - cd ^ 2 := by linarith
  have key : cd * ((sm * cd - cm * sd) * (C - (cm * cd - sm * sd)) - (C - (cm * cd + sm * sd)) * (sm * cd + cm * sd)) =
      (1 + (cm * cd - sm * sd) * (cm * cd + sm * sd) + (sm * cd + cm * sd) * (sm * cd - cm * sd) - C * (cm * cd - sm * sd + (cm * cd + sm * sd))) * sd := by
    linear_combination (sd * cd ^ 2 * 2 - sd * cd ^ 2 + sd ^ 3) * k1 + sd * k2
  linear_combination ((C - (cm * cd - sm * sd)) * (C - (cm * cd + sm * sd))) * key

/-- The closed form. -/
theorem closed_form {κ C x sn S p : ℝ} (hp : p = C - x) (hp0 : 0 < p) (h1 : sn ^ 2 = 1 - x ^ 2) (h2 : S ^ 2 = C ^ 2 - 1) (hκ : κ ≤ 4) :
    -(ax κ * C / p) + sx κ / 2 * ((S ^ 2 - sn ^ 2) / p ^ 2) + sx κ * (2 - κ) / 4 +
        1 / 2 * (κ * (-(sx κ / 2) * (x / p) + sx κ / 2 * (sx κ / 2 + 1) * (sn ^ 2 / p ^ 2))) ≤ -(sx κ * κ * (4 - κ) / 32 * C / p) := by
  have key : -(sx κ * κ * (4 - κ) / 32 * C / p) - (-(ax κ * C / p) + sx κ / 2 * ((S ^ 2 - sn ^ 2) / p ^ 2) + sx κ * (2 - κ) / 4 +
        1 / 2 * (κ * (-(sx κ / 2) * (x / p) + sx κ / 2 * (sx κ / 2 + 1) * (sn ^ 2 / p ^ 2)))) = (4 - κ) ^ 3 / 32 * (sn ^ 2 / p ^ 2) := by
    rw [h1, h2]
    have hx : x = C - p := by linarith
    subst hx
    unfold ax sx
    field_simp
    ring
  have : 0 ≤ (4 - κ) ^ 3 / 32 * (sn ^ 2 / p ^ 2) := by
    have : 0 ≤ 4 - κ := by linarith
    positivity
  linarith

end IGBlueprint.Lib.N78_Mth
