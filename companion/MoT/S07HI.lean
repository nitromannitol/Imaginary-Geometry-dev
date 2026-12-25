import MoT.S07HD
import MoT.S07HE

/-!
# S07H, file I: the generator annihilates the observables; bounds along the path

`mmR u β γ r z t` and `nnR u z z' t` are the observables along a driver `u` with the force angle `b`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal Real

namespace MoT.S07H

open InteractingSLE.Ito

section Generator

variable {γ r : ℝ} {z z' : ℂ}

theorem gen_obs (hγ : γ ≠ 0) {Qp Dp : St →L[ℝ] ℂ} {p : St × ℝ} {v : St} {x V : ℂ} {c : ℝ} (h : ‖z‖ * Real.exp (Qp p.1).re < 1)
    (hx : pt' z (Qp p.1) (p.1.2.2.1 + γ * p.2) = x) (hζ : pt' z (Qp p.1) p.1.2.2.2.1 = x / V)
    (hV : ‖V‖ = 1) (hV1 : V ≠ 1) (hc : radQ V = Complex.I * c)
    (hQ : Qp v = -EE x 0) (hD : Dp v = -EE x x) (hα : v.2.2.1 = -(r / 2 * c)) (hβ : v.2.2.2.1 = -c) (ht : v.2.2.2.2 = 1) :
    itoGen (obs γ r z Qp Dp) p v = 0 := by
  have hx1 : ‖x‖ < 1 := by rw [← hx, norm_pt']; exact h
  rw [itoGen, partialFst_obs h, partialSndSnd_obs h, hx, hζ, hQ, hD, hα, hβ, ht]
  exact drift_obs hγ hx1 hV hV1 hc

theorem itoGen_add {F G : St × ℝ → ℝ} {p : St × ℝ} (hF : ContDiffAt ℝ 2 F p) (hG : ContDiffAt ℝ 2 G p) (v : St) :
    itoGen (fun q => F q + G q) p v = itoGen F p v + itoGen G p v := by
  have h1 := hF.differentiableAt (by norm_num)
  have h2 := hG.differentiableAt (by norm_num)
  have hline : ContinuousAt (fun y : ℝ => ((p.1, y) : St × ℝ)) p.2 := (continuous_const.prodMk continuous_id).continuousAt
  have hev {F : St × ℝ → ℝ} (hF : ContDiffAt ℝ 2 F p) : ∀ᶠ y in 𝓝 p.2, DifferentiableAt ℝ F (p.1, y) :=
    hline.eventually ((hF.eventually (by simp)).mono fun q hq => hq.differentiableAt (by norm_num))
  have h3 : partialSndSnd (fun q => F q + G q) p = partialSndSnd F p + partialSndSnd G p := by
    refine partialSndSnd_eq_of_hasDerivAt (hF.add hG) (g := fun y => partialSnd F (p.1, y) + partialSnd G (p.1, y)) ?_
      ((hasDerivAt_partialSnd hF).add (hasDerivAt_partialSnd hG))
    filter_upwards [hev hF, hev hG] with y a b
    simp only [partialSnd, fderiv_fun_add a b, add_apply]
  have h4 : partialFst (fun q => F q + G q) p v = partialFst F p v + partialFst G p v := by
    simp only [partialFst_apply, fderiv_fun_add h1 h2, add_apply]
  rw [itoGen, h3, h4, itoGen, itoGen]; ring

theorem gen_prod (hγ : γ ≠ 0) {Q₁ D₁ Q₂ D₂ : St →L[ℝ] ℂ} {p : St × ℝ} {v : St} {x y : ℂ}
    (hQ₁ : Q₁ p.1 = p.1.1.1) (hQ₂ : Q₂ p.1 = p.1.1.2.1)
    (h : ‖z‖ * Real.exp (p.1.1.1).re < 1) (h' : ‖z'‖ * Real.exp (p.1.1.2.1).re < 1)
    (hx : pt' z (p.1.1.1) (p.1.2.2.1 + γ * p.2) = x) (hy : pt' z' (p.1.1.2.1) (p.1.2.2.1 + γ * p.2) = y)
    (g₁ : itoGen (obs γ r z Q₁ D₁) p v = 0) (g₂ : itoGen (obs γ r z' Q₂ D₂) p v = 0)
    (e₁ : v.1.1 = -EE x 0) (e₂ : v.1.2.1 = -EE y 0) (e₃ : v.1.2.2 = -EE x y) (ht : v.2.2.2.2 = 1) :
    itoGen (fun q => obs γ r z Q₁ D₁ q * obs γ r z' Q₂ D₂ q + cov z z' q) p v = 0 := by
  have h1 : ‖z‖ * Real.exp (Q₁ p.1).re < 1 := by rwa [hQ₁]
  have h2 : ‖z'‖ * Real.exp (Q₂ p.1).re < 1 := by rwa [hQ₂]
  have hx1 : ‖x‖ < 1 := by rw [← hx, norm_pt']; exact h
  have hy1 : ‖y‖ < 1 := by rw [← hy, norm_pt']; exact h'
  have hw : z * star z' * Complex.exp (p.1.1.1 + star p.1.1.2.1) = x * star y := by
    rw [← hx, ← hy]
    have e : star (Complex.exp (p.1.1.2.1 - ((p.1.2.2.1 + γ * p.2 : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (star p.1.1.2.1 + ((p.1.2.2.1 + γ * p.2 : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.star_def]; ring
    rw [pt', pt', star_mul', e]
    rw [show z * Complex.exp (p.1.1.1 - ((p.1.2.2.1 + γ * p.2 : ℝ) : ℂ) * Complex.I) *
      (star z' * Complex.exp (star p.1.1.2.1 + ((p.1.2.2.1 + γ * p.2 : ℝ) : ℂ) * Complex.I)) = z * star z' *
      (Complex.exp (p.1.1.1 - ((p.1.2.2.1 + γ * p.2 : ℝ) : ℂ) * Complex.I) *
      Complex.exp (star p.1.1.2.1 + ((p.1.2.2.1 + γ * p.2 : ℝ) : ℂ) * Complex.I)) by ring, ← Complex.exp_add]
    congr 2; ring
  have g3 : itoGen (cov z z') p v = -(JJ x * JJ y) := by
    rw [itoGen, partialFst_cov h h', partialSndSnd_cov h h', hw, e₁, e₂, e₃, ht, mul_zero, add_zero]
    exact drift_cov hx1 hy1
  rw [itoGen_add ((contDiffAt_obs h1).mul (contDiffAt_obs h2)) (contDiffAt_cov h h'), itoGen_mul (contDiffAt_obs h1) (contDiffAt_obs h2),
    g₁, g₂, g3, partialSnd_obs h1, partialSnd_obs h2, hQ₁, hQ₂, hx, hy, noise_obs hγ, noise_obs hγ]
  ring

end Generator

/-! ## The observables along a path -/

/-- The mean without its fixed singularity. -/
def mmR (γ r : ℝ) (u : ℝ → ℝ) (b : ℝ) (t : ℝ) (z : ℂ) : ℝ :=
  2 / γ * Real.log ‖1 - xr u t z‖ - r / γ * Real.log ‖1 - fl u t z * cis (-b)‖ - al γ r * (lq u t z 0).re + Q γ * (lq u t z z).re -
    (1 - r / 2) / γ * t

/-- The kernel without its fixed singularity. -/
def nnR (u : ℝ → ℝ) (t : ℝ) (z z' : ℂ) : ℝ :=
  -(lq u t z z').re - Real.log ‖1 - fl u t z * star (fl u t z')‖ + (lq u t z 0).re + (lq u t z' 0).re + t

variable {u : ℝ → ℝ}

theorem fl_cis (hu : Continuous u) {z : ℂ} (hz : z ∈ D) {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) : fl u t z * cis (-θ) = pt' z (lq u t z 0) θ := by
  rw [fl_eq hu hz ht, pt', cis, mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

theorem fl_star (hu : Continuous u) {z z' : ℂ} (hz : z ∈ D) (hz' : z' ∈ D) {t : ℝ} (ht : 0 ≤ t) :
    fl u t z * star (fl u t z') = z * star z' * Complex.exp (lq u t z 0 + star (lq u t z' 0)) := by
  have e (a : ℂ) : star (Complex.exp a) = Complex.exp (star a) := (Complex.exp_conj a).symm
  rw [fl_eq hu hz ht, fl_eq hu hz' ht, star_mul', Complex.exp_add, e]
  ring

theorem abs_log_le {x : ℂ} {ρ : ℝ} (hρ : ρ < 1) (hx : ‖x‖ ≤ ρ) : |Real.log ‖1 - x‖| ≤ -Real.log (1 - ρ) := by
  have h0 : 0 < 1 - ρ := by linarith
  have h1 := one_sub_bound hx
  have h2 : ‖1 - x‖ ≤ 1 + ρ := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have h3 := Real.log_le_sub_one_of_pos h0
  have h4 := Real.log_le_sub_one_of_pos (h0.trans_le h1)
  exact abs_le.2 ⟨by rw [neg_neg]; exact Real.log_le_log h0 h1, by linarith⟩

theorem norm_fl_mul_le (hu : Continuous u) {z a : ℂ} {ρ : ℝ} (hρ : ρ < 1) (hz : ‖z‖ ≤ ρ) (ha : ‖a‖ ≤ 1) (t : ℝ) : ‖fl u t z * a‖ ≤ ρ := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) ha).trans ((fl_mem hu (mem_D.2 (hz.trans_lt hρ)) t).2.trans hz)

/-- One bound for `mmR` on `‖z‖ ≤ ρ`, `0 ≤ t ≤ L`. -/
def Km (γ r ρ L : ℝ) : ℝ := |2 / γ| * (-Real.log (1 - ρ)) + |r / γ| * (-Real.log (1 - ρ)) + |al γ r| * ((2 / ((1 - ρ) * (1 - ρ)) + 1) * L) +
  |Q γ| * ((2 / ((1 - ρ) * (1 - ρ)) + 1) * L) + |(1 - r / 2) / γ| * L

theorem abs_mmR_le (hu : Continuous u) {γ r ρ : ℝ} (hρ : ρ < 1) {z : ℂ} (hz : ‖z‖ ≤ ρ) (b : ℝ) {t L : ℝ} (ht : 0 ≤ t) (htL : t ≤ L) :
    |mmR γ r u b t z| ≤ Km γ r ρ L := by
  have hC : 0 ≤ 2 / ((1 - ρ) * (1 - ρ)) + 1 := by have := mul_self_nonneg (1 - ρ); positivity
  have h0 : ‖(0 : ℂ)‖ ≤ ρ := by simpa using (norm_nonneg z).trans hz
  have hl {a b : ℂ} (ha : ‖a‖ ≤ ρ) (hb : ‖b‖ ≤ ρ) : |(lq u t a b).re| ≤ (2 / ((1 - ρ) * (1 - ρ)) + 1) * L := by
    have h1 := norm_lq_le hu hρ ha hb t
    rw [abs_of_nonneg ht] at h1
    exact (Complex.abs_re_le_norm _).trans (h1.trans (by gcongr))
  have a1 : |Real.log ‖1 - xr u t z‖| ≤ _ := abs_log_le hρ ((norm_xr_le hu (mem_D.2 (hz.trans_lt hρ)) t).trans hz)
  have a2 : |Real.log ‖1 - fl u t z * cis (-b)‖| ≤ _ := abs_log_le hρ (norm_fl_mul_le hu hρ hz (Lib.norm_cis _).le t)
  have a3 : |t| ≤ L := by rwa [abs_of_nonneg ht]
  have m {a x y : ℝ} (h : |x| ≤ y) : |a * x| ≤ |a| * y := by rw [abs_mul]; gcongr
  have b1 := m (a := 2 / γ) a1
  have b2 := m (a := r / γ) a2
  have b3 := m (a := al γ r) (hl hz h0)
  have b4 := m (a := Q γ) (hl hz hz)
  have b5 := m (a := (1 - r / 2) / γ) a3
  unfold mmR Km
  rw [abs_le] at *
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, b5.1, b5.2]

theorem nnR_deriv (hu : Continuous u) {z z' : ℂ} (hz : z ∈ D) (hz' : z' ∈ D) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun t => nnR u t z z') (-(JJ (xr u t z) * JJ (xr u t z'))) (Ici 0) t := by
  have h0 : (0 : ℂ) ∈ D := mem_D.2 (by simp)
  have hre {f : ℝ → ℂ} {f' : ℂ} (hf : HasDerivAt f f' t) : HasDerivAt (fun t => (f t).re) f'.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ hf
  have h1 := lq_deriv hu hz hz' t
  have h2 := lq_deriv hu hz h0 t
  have h3 := lq_deriv hu hz' h0 t
  have hx := (norm_xr_le hu hz t).trans_lt (mem_D.1 hz)
  have hy := (norm_xr_le hu hz' t).trans_lt (mem_D.1 hz')
  have hw : z * star z' * Complex.exp (lq u t z 0 + star (lq u t z' 0)) = xr u t z * star (xr u t z') := by
    rw [← fl_star hu hz hz' ht, xr, xr, star_mul']
    have : cis (-u t) * star (cis (-u t)) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Lib.norm_cis]; simp
    linear_combination (-(fl u t z * star (fl u t z'))) * this
  have h4 : HasDerivAt (fun t => z * star z' * Complex.exp (lq u t z 0 + star (lq u t z' 0)))
      (z * star z' * Complex.exp (lq u t z 0 + star (lq u t z' 0)) *
        (-EE (xr u t z) (xr u t 0) + star (-EE (xr u t z') (xr u t 0)))) t :=
    ((h2.add (hasDerivAt_star h3)).cexp.const_mul (z * star z')).congr_deriv (by simp only [Pi.add_apply]; ring)
  have hne : 1 - z * star z' * Complex.exp (lq u t z 0 + star (lq u t z' 0)) ≠ 0 := by
    rw [hw]; refine one_sub_ne ?_
    rw [norm_mul, norm_star]; nlinarith [norm_nonneg (xr u t z), norm_nonneg (xr u t z')]
  have h5 := (((((hre h1).neg.sub (hasDerivAt_log_one_sub h4 hne)).add (hre h2)).add (hre h3)).add (hasDerivAt_id t)).hasDerivWithinAt
    (s := Ici 0)
  have hc : xr u t 0 = 0 := by rw [xr, fl_center hu, zero_mul]
  rw [hw, hc] at h5
  have h6 := h5.congr_deriv (drift_cov hx hy)
  refine h6.congr (fun s hs => ?_) ?_
  · simp only [nnR, fl_star hu hz hz' hs]; rfl
  · simp only [nnR, fl_star hu hz hz' ht]; rfl

theorem nnR_lip (hu : Continuous u) {ρ : ℝ} (hρ : ρ < 1) {z z' : ℂ} (hz : ‖z‖ ≤ ρ) (hz' : ‖z'‖ ≤ ρ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |nnR u t z z' - nnR u s z z'| ≤ 2 / (1 - ρ) * (2 / (1 - ρ)) * |t - s| := by
  have hzD := mem_D.2 (hz.trans_lt hρ)
  have hzD' := mem_D.2 (hz'.trans_lt hρ)
  have h := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => nnR u t z z')
    (f' := fun t => -(JJ (xr u t z) * JJ (xr u t z'))) (C := 2 / (1 - ρ) * (2 / (1 - ρ))) (fun t ht => nnR_deriv hu hzD hzD' ht)
    (fun t _ => by
      rw [norm_neg, norm_mul]
      have h0 : 0 < 1 - ρ := by linarith
      exact mul_le_mul (abs_JJ_le hρ ((norm_xr_le hu hzD t).trans hz)) (abs_JJ_le hρ ((norm_xr_le hu hzD' t).trans hz')) (norm_nonneg _)
        (by positivity)) hs ht
  exact h

def Kn (ρ L : ℝ) : ℝ := -Real.log (1 - ρ) + 2 / (1 - ρ) * (2 / (1 - ρ)) * L

theorem abs_nnR_le (hu : Continuous u) {ρ : ℝ} (hρ : ρ < 1) {z z' : ℂ} (hz : ‖z‖ ≤ ρ) (hz' : ‖z'‖ ≤ ρ) {t L : ℝ} (ht : 0 ≤ t) (htL : t ≤ L) :
    |nnR u t z z'| ≤ Kn ρ L := by
  have h1 := nnR_lip hu hρ hz hz' le_rfl ht
  have h2 : |nnR u 0 z z'| ≤ -Real.log (1 - ρ) := by
    have hzD := mem_D.2 (hz.trans_lt hρ)
    have hzD' := mem_D.2 (hz'.trans_lt hρ)
    have e : nnR u 0 z z' = -Real.log ‖1 - z * star z'‖ := by simp [nnR, lq_zero, fl_zero hu hzD, fl_zero hu hzD']
    rw [e, abs_neg]
    refine abs_log_le hρ ?_
    rw [norm_mul, norm_star]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hz'.trans hρ.le)).trans hz
  rw [sub_zero, abs_of_nonneg ht] at h1
  have h0 : 0 < 1 - ρ := by linarith
  have h3 : 2 / (1 - ρ) * (2 / (1 - ρ)) * t ≤ 2 / (1 - ρ) * (2 / (1 - ρ)) * L := by gcongr
  have h4 := abs_sub_abs_le_abs_sub (nnR u t z z') (nnR u 0 z z')
  unfold Kn; linarith

end MoT.S07H
