import MoT.S07HA
import MoT.SrfBase

/-!
# S07H, file D: the observables of Itô's formula

The state `p = ((q, q', q₁₂), (D, D'), (α, β, t))` of two points moves with integrable velocity; the driver is `α + γ b`, `b` the
Brownian motion, the force angle is `β`, and `x = z exp (q - i (α + γ b))`. `obs` is the mean without the term `-α₀ log|z|`, plus the
harmless drift; `cov` is the kernel without its fixed singularity.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint
open scoped Real

namespace MoT.S07H

open InteractingSLE.Ito

abbrev St := (ℂ × ℂ × ℂ) × (ℂ × ℂ) × (ℝ × ℝ × ℝ)

/-- `z exp (q - iθ)`. -/
def pt' (z q : ℂ) (θ : ℝ) : ℂ := z * Complex.exp (q - θ * Complex.I)

theorem norm_pt' (z q : ℂ) (θ : ℝ) : ‖pt' z q θ‖ = ‖z‖ * Real.exp q.re := by
  simp [pt', Complex.norm_exp]

/-- The constant `α₀ = Q - w/(2γ)`, with `r = w + 2`. -/
def al (γ r : ℝ) : ℝ := Q γ - (r - 2) / (2 * γ)

/-- The mean at one point as a function of the state. -/
def obs (γ r : ℝ) (z : ℂ) (Qp Dp : St →L[ℝ] ℂ) (p : St × ℝ) : ℝ :=
  2 / γ * Real.log ‖1 - pt' z (Qp p.1) (p.1.2.2.1 + γ * p.2)‖ - r / γ * Real.log ‖1 - pt' z (Qp p.1) p.1.2.2.2.1‖
    - al γ r * (Qp p.1).re + Q γ * (Dp p.1).re - (1 - r / 2) / γ * p.1.2.2.2.2

/-- The kernel at two points as a function of the state. -/
def cov (z z' : ℂ) (p : St × ℝ) : ℝ :=
  -(p.1.1.2.2).re - Real.log ‖1 - z * star z' * Complex.exp (p.1.1.1 + star p.1.1.2.1)‖ + p.1.1.1.re + p.1.1.2.1.re + p.1.2.2.2.2

theorem hasDerivAt_log_norm {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) (h : f t ≠ 0) :
    HasDerivAt (fun s => Real.log ‖f s‖) (f' / f t).re t := by
  have h1 : HasDerivAt (fun s => f s / f t) (f' / f t) t := hf.div_const _
  have h2 : HasDerivAt (fun s => (Complex.log (f s / f t)).re) (f' / f t).re t := by
    have h3 := h1.clog_real (by simp [div_self h])
    rw [div_self h, div_one] at h3
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h3)
  have h4 : ∀ᶠ s in 𝓝 t, Real.log ‖f s‖ = (Complex.log (f s / f t)).re + Real.log ‖f t‖ := by
    filter_upwards [hf.continuousAt.eventually_ne h] with s hs
    rw [Complex.log_re, norm_div, Real.log_div (norm_ne_zero_iff.2 hs) (norm_ne_zero_iff.2 h), sub_add_cancel]
  exact ((h2.add_const _).congr_of_eventuallyEq h4)

theorem hasDerivAt_pt' {z : ℂ} {q : ℝ → ℂ} {θ : ℝ → ℝ} {q' : ℂ} {θ' t : ℝ} (hq : HasDerivAt q q' t) (hθ : HasDerivAt θ θ' t) :
    HasDerivAt (fun s => pt' z (q s) (θ s)) (pt' z (q t) (θ t) * (q' - θ' * Complex.I)) t := by
  have h := ((hq.sub (hθ.ofReal_comp.mul_const Complex.I)).cexp).const_mul z
  refine h.congr_deriv ?_
  simp only [pt', Pi.sub_apply]; ring

theorem hasDerivAt_log_one_sub {f : ℝ → ℂ} {m : ℂ} {t : ℝ} (hf : HasDerivAt f (f t * m) t) (h : 1 - f t ≠ 0) :
    HasDerivAt (fun s => Real.log ‖1 - f s‖) (-(f t * m) / (1 - f t)).re t :=
  hasDerivAt_log_norm (hf.const_sub 1) h

variable {γ r : ℝ} {z z' : ℂ} {Qp Dp : St →L[ℝ] ℂ}

theorem one_sub_pt'_ne {z q : ℂ} {θ : ℝ} (h : ‖z‖ * Real.exp q.re < 1) : 1 - pt' z q θ ≠ 0 := one_sub_ne (by rwa [norm_pt'])

theorem contDiffAt_log_one_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℂ} {p : E} {n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n f p) (h : 1 - f p ≠ 0) : ContDiffAt ℝ n (fun p => Real.log ‖1 - f p‖) p :=
  ((contDiffAt_const.sub hf).norm ℝ h).log (norm_ne_zero_iff.2 h)

theorem contDiff_pt' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : E → ℂ} {θ : E → ℝ} {n : WithTop ℕ∞} (z : ℂ)
    (hq : ContDiff ℝ n q) (hθ : ContDiff ℝ n θ) : ContDiff ℝ n fun p => pt' z (q p) (θ p) := by
  unfold pt'
  exact contDiff_const.mul ((hq.sub ((Complex.ofRealCLM.contDiff.comp hθ).mul contDiff_const)).cexp)

theorem contDiffAt_obs {p : St × ℝ} {n : WithTop ℕ∞} (h : ‖z‖ * Real.exp (Qp p.1).re < 1) : ContDiffAt ℝ n (obs γ r z Qp Dp) p := by
  have hQ : ContDiff ℝ n fun p : St × ℝ => Qp p.1 := Qp.contDiff.comp contDiff_fst
  have hD : ContDiff ℝ n fun p : St × ℝ => Dp p.1 := Dp.contDiff.comp contDiff_fst
  have h1 := contDiff_pt' z hQ (θ := fun p : St × ℝ => p.1.2.2.1 + γ * p.2) (by fun_prop)
  have h2 := contDiff_pt' z hQ (θ := fun p : St × ℝ => p.1.2.2.2.1) (by fun_prop)
  have hre {f : St × ℝ → ℂ} (hf : ContDiff ℝ n f) : ContDiff ℝ n fun p => (f p).re := Complex.reCLM.contDiff.comp hf
  unfold obs
  exact ((((contDiffAt_const.mul (contDiffAt_log_one_sub h1.contDiffAt (one_sub_pt'_ne h))).sub
    (contDiffAt_const.mul (contDiffAt_log_one_sub h2.contDiffAt (one_sub_pt'_ne h)))).sub
    (contDiffAt_const.mul (hre hQ).contDiffAt)).add (contDiffAt_const.mul (hre hD).contDiffAt)).sub
    (contDiffAt_const.mul (by fun_prop))

theorem partialFst_obs {p : St × ℝ} (h : ‖z‖ * Real.exp (Qp p.1).re < 1) (v : St) :
    partialFst (obs γ r z Qp Dp) p v =
      2 / γ * (-(pt' z (Qp p.1) (p.1.2.2.1 + γ * p.2) * (Qp v - v.2.2.1 * Complex.I)) / (1 - pt' z (Qp p.1) (p.1.2.2.1 + γ * p.2))).re
      - r / γ * (-(pt' z (Qp p.1) p.1.2.2.2.1 * (Qp v - v.2.2.2.1 * Complex.I)) / (1 - pt' z (Qp p.1) p.1.2.2.2.1)).re
      - al γ r * (Qp v).re + Q γ * (Dp v).re - (1 - r / 2) / γ * v.2.2.2.2 := by
  refine partialFst_eq_of_hasDerivAt ((contDiffAt_obs (n := 1) h).differentiableAt one_ne_zero) ?_
  have hl (L : St →L[ℝ] ℂ) : HasDerivAt (fun t : ℝ => L (p.1 + t • v)) (L v) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (L v)).const_add (L p.1))
  have hr (L : St →L[ℝ] ℝ) : HasDerivAt (fun t : ℝ => L (p.1 + t • v)) (L v) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (L v)).const_add (L p.1))
  have hre (L : St →L[ℝ] ℂ) : HasDerivAt (fun t : ℝ => (L (p.1 + t • v)).re) (L v).re 0 := hr (Complex.reCLM.comp L)
  let A : St →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp ((ContinuousLinearMap.snd ℝ (ℂ × ℂ) (ℝ × ℝ × ℝ)).comp
    (ContinuousLinearMap.snd ℝ (ℂ × ℂ × ℂ) ((ℂ × ℂ) × (ℝ × ℝ × ℝ))))
  let BT : St →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp ((ContinuousLinearMap.snd ℝ (ℂ × ℂ) (ℝ × ℝ × ℝ)).comp
    (ContinuousLinearMap.snd ℝ (ℂ × ℂ × ℂ) ((ℂ × ℂ) × (ℝ × ℝ × ℝ))))
  have h1 := hasDerivAt_pt' (z := z) (hl Qp) ((hr A).add_const (γ * p.2))
  have h2 := hasDerivAt_pt' (z := z) (hl Qp) (hr ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp BT))
  have h3 := hr ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp BT)
  have e0 : p.1 + (0 : ℝ) • v = p.1 := by simp
  have h1' := hasDerivAt_log_one_sub h1 (by simp only [e0]; exact one_sub_pt'_ne h)
  have h2' := hasDerivAt_log_one_sub h2 (by simp only [e0]; exact one_sub_pt'_ne h)
  have := ((((h1'.const_mul (2 / γ)).sub (h2'.const_mul (r / γ))).sub ((hre Qp).const_mul (al γ r))).add
    ((hre Dp).const_mul (Q γ))).sub (h3.const_mul ((1 - r / 2) / γ))
  simp only [e0] at this
  exact this

theorem hasDerivAt_pt'_snd (p : St × ℝ) (y : ℝ) (z : ℂ) (q : ℂ) :
    HasDerivAt (fun y : ℝ => pt' z q (p.1.2.2.1 + γ * y)) (pt' z q (p.1.2.2.1 + γ * y) * (-(γ * Complex.I))) y := by
  have h := hasDerivAt_pt' (z := z) (hasDerivAt_const y q) (((hasDerivAt_id y).const_mul γ).const_add p.1.2.2.1)
  refine h.congr_deriv ?_
  simp

theorem partialSnd_obs {p : St × ℝ} (h : ‖z‖ * Real.exp (Qp p.1).re < 1) :
    partialSnd (obs γ r z Qp Dp) p =
      2 / γ * (-(pt' z (Qp p.1) (p.1.2.2.1 + γ * p.2) * (-(γ * Complex.I))) / (1 - pt' z (Qp p.1) (p.1.2.2.1 + γ * p.2))).re := by
  refine partialSnd_eq_of_hasDerivAt ((contDiffAt_obs (n := 1) h).differentiableAt one_ne_zero) ?_
  have h1 := hasDerivAt_log_one_sub (hasDerivAt_pt'_snd (γ := γ) p p.2 z (Qp p.1)) (one_sub_pt'_ne h)
  unfold obs
  dsimp only
  exact ((((h1.const_mul (2 / γ)).sub_const _).sub_const _).add_const _).sub_const _

theorem partialSndSnd_obs {p : St × ℝ} (h : ‖z‖ * Real.exp (Qp p.1).re < 1) :
    partialSndSnd (obs γ r z Qp Dp) p =
      2 / γ * ((γ : ℂ) ^ 2 * pt' z (Qp p.1) (p.1.2.2.1 + γ * p.2) / (1 - pt' z (Qp p.1) (p.1.2.2.1 + γ * p.2)) ^ 2).re := by
  refine partialSndSnd_eq_of_hasDerivAt (contDiffAt_obs h) (Eventually.of_forall fun y => partialSnd_obs (p := (p.1, y)) h) ?_
  have hne := one_sub_pt'_ne (θ := p.1.2.2.1 + γ * p.2) h
  have h1 := hasDerivAt_pt'_snd (γ := γ) p p.2 z (Qp p.1)
  have h2 := ((h1.mul_const (-(γ * Complex.I))).neg).div (h1.const_sub 1) hne
  refine ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ h2).const_mul (2 / γ)).congr_deriv ?_
  simp only [Complex.reCLM_apply, Pi.neg_apply]
  congr 2
  field_simp
  linear_combination (-(γ : ℂ) ^ 2 * pt' z (Qp p.1) (p.1.2.2.1 + γ * p.2)) * Complex.I_sq

theorem hasDerivAt_mem (v : St) (p : St) (L : St →L[ℝ] ℂ) : HasDerivAt (fun t : ℝ => L (p + t • v)) (L v) 0 := by
  simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (L v)).const_add (L p))

theorem hasDerivAt_star {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) : HasDerivAt (fun s => star (f s)) (star f') t := hf.star

theorem cov_ne {p : St × ℝ} (h : ‖z‖ * Real.exp (p.1.1.1).re < 1) (h' : ‖z'‖ * Real.exp (p.1.1.2.1).re < 1) :
    1 - z * star z' * Complex.exp (p.1.1.1 + star p.1.1.2.1) ≠ 0 := by
  refine one_sub_ne ?_
  rw [norm_mul, norm_mul, norm_star, Complex.norm_exp, Complex.add_re, Real.exp_add]
  have e : (star p.1.1.2.1).re = p.1.1.2.1.re := rfl
  rw [e]
  have h1 : 0 ≤ ‖z‖ * Real.exp (p.1.1.1).re := by positivity
  have h2 : 0 ≤ ‖z'‖ * Real.exp (p.1.1.2.1).re := by positivity
  nlinarith [mul_nonneg h1 h2]

theorem contDiffAt_cov {p : St × ℝ} {n : WithTop ℕ∞} (h : ‖z‖ * Real.exp (p.1.1.1).re < 1) (h' : ‖z'‖ * Real.exp (p.1.1.2.1).re < 1) :
    ContDiffAt ℝ n (cov z z') p := by
  have hre {f : St × ℝ → ℂ} (hf : ContDiff ℝ n f) : ContDiff ℝ n fun p => (f p).re := Complex.reCLM.contDiff.comp hf
  have hst : ContDiff ℝ n fun p : St × ℝ => star p.1.1.2.1 := (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff.comp (by fun_prop)
  have hw : ContDiff ℝ n fun p : St × ℝ => z * star z' * Complex.exp (p.1.1.1 + star p.1.1.2.1) :=
    contDiff_const.mul (ContDiff.cexp (ContDiff.add (by fun_prop) hst))
  unfold cov
  exact ((((hre (by fun_prop)).contDiffAt.neg.sub (contDiffAt_log_one_sub hw.contDiffAt (cov_ne h h'))).add
    (hre (by fun_prop)).contDiffAt).add (hre (by fun_prop)).contDiffAt).add (by fun_prop)

theorem partialFst_cov {p : St × ℝ} (h : ‖z‖ * Real.exp (p.1.1.1).re < 1) (h' : ‖z'‖ * Real.exp (p.1.1.2.1).re < 1) (v : St) :
    partialFst (cov z z') p v = -v.1.2.2.re -
      (-(z * star z' * Complex.exp (p.1.1.1 + star p.1.1.2.1) * (v.1.1 + star v.1.2.1)) /
        (1 - z * star z' * Complex.exp (p.1.1.1 + star p.1.1.2.1))).re + v.1.1.re + v.1.2.1.re + v.2.2.2.2 := by
  refine partialFst_eq_of_hasDerivAt ((contDiffAt_cov (n := 1) h h').differentiableAt one_ne_zero) ?_
  let F : St →L[ℝ] ℂ × ℂ × ℂ := ContinuousLinearMap.fst ℝ (ℂ × ℂ × ℂ) ((ℂ × ℂ) × (ℝ × ℝ × ℝ))
  have h1 : HasDerivAt (fun t : ℝ => (p.1 + t • v).1.1) v.1.1 0 := hasDerivAt_mem v p.1 ((ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ)).comp F)
  have h2 : HasDerivAt (fun t : ℝ => (p.1 + t • v).1.2.1) v.1.2.1 0 :=
    hasDerivAt_mem v p.1 ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp ((ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ)).comp F))
  have h3 : HasDerivAt (fun t : ℝ => (p.1 + t • v).1.2.2) v.1.2.2 0 :=
    hasDerivAt_mem v p.1 ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp ((ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ)).comp F))
  have h4 : HasDerivAt (fun t : ℝ => (p.1 + t • v).2.2.2.2) v.2.2.2.2 0 := by
    have : HasDerivAt (fun t : ℝ => p.1.2.2.2.2 + t * v.2.2.2.2) v.2.2.2.2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2.2.2.2).const_add p.1.2.2.2.2
    exact this
  have hre {f : ℝ → ℂ} {f' : ℂ} (hf : HasDerivAt f f' 0) : HasDerivAt (fun t => (f t).re) f'.re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ hf
  have h5 : HasDerivAt (fun t : ℝ => z * star z' * Complex.exp ((p.1 + t • v).1.1 + star (p.1 + t • v).1.2.1))
      (z * star z' * Complex.exp ((p.1 + (0 : ℝ) • v).1.1 + star (p.1 + (0 : ℝ) • v).1.2.1) * (v.1.1 + star v.1.2.1)) 0 :=
    ((h1.add (hasDerivAt_star h2)).cexp.const_mul (z * star z')).congr_deriv (by simp only [Pi.add_apply]; ring)
  have e0 : p.1 + (0 : ℝ) • v = p.1 := by simp
  have h6 := hasDerivAt_log_one_sub h5 (by simp only [e0]; exact cov_ne h h')
  simp only [e0] at h6
  exact ((((hre h3).neg.sub h6).add (hre h1)).add (hre h2)).add h4

theorem partialSnd_cov {p : St × ℝ} (h : ‖z‖ * Real.exp (p.1.1.1).re < 1) (h' : ‖z'‖ * Real.exp (p.1.1.2.1).re < 1) :
    partialSnd (cov z z') p = 0 :=
  partialSnd_eq_of_hasDerivAt ((contDiffAt_cov (n := 1) h h').differentiableAt one_ne_zero) (by unfold cov; dsimp only; exact hasDerivAt_const _ _)

theorem partialSndSnd_cov {p : St × ℝ} (h : ‖z‖ * Real.exp (p.1.1.1).re < 1) (h' : ‖z'‖ * Real.exp (p.1.1.2.1).re < 1) :
    partialSndSnd (cov z z') p = 0 :=
  partialSndSnd_eq_of_hasDerivAt (contDiffAt_cov h h') (g := fun _ => 0)
    (Eventually.of_forall fun y => partialSnd_cov (p := (p.1, y)) h h') (hasDerivAt_const _ _)

end MoT.S07H
