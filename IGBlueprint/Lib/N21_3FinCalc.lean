import IGBlueprint.Lib.N21_3FinData

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

/-! # Node 21.3: calculus of functions of the leading coefficient

`rr y = (d² - |y|²)/(4 c u)` equals `sin² (X/2)` along the ray. The first two directional
derivatives of `affine × φ ∘ rr` are computed, and evaluated along the ray. -/

namespace IGBlueprint.Lib.N21_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.Semimart

/-- `4 c u`. -/
def kap (p : Seed) : ℝ := 4 * cco p * uco p

/-- The squared half-gap as a function of the leading coefficient. -/
def rr (p : Seed) (y : Fin 2 → ℝ) : ℝ := (dco p ^ 2 - (y 0 ^ 2 + y 1 ^ 2)) / kap p

/-- An affine function on the plane. -/
def aff (a : ℝ) (γ : Fin 2 → ℝ) (y : Fin 2 → ℝ) : ℝ := a + (γ 0 * y 0 + γ 1 * y 1)

/-- The block `affine × φ ∘ rr`. -/
def blk (p : Seed) (a : ℝ) (γ : Fin 2 → ℝ) (φ : ℝ → ℝ) (y : Fin 2 → ℝ) : ℝ :=
  aff a γ y * φ (rr p y)

theorem contDiff_rr (p : Seed) : ContDiff ℝ 3 (rr p) := by unfold rr; fun_prop

theorem contDiff_blk (p : Seed) (a : ℝ) (γ : Fin 2 → ℝ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 3 φ) :
    ContDiff ℝ 3 (blk p a γ φ) := by
  have h1 : ContDiff ℝ 3 (aff a γ) := by unfold aff; fun_prop
  exact h1.mul (hφ.comp (contDiff_rr p))

/-- The inner product of the plane. -/
def dt2 (y v : Fin 2 → ℝ) : ℝ := y 0 * v 0 + y 1 * v 1

/-- **Directional derivatives of a block.** -/
theorem fderiv_blk (p : Seed) (a : ℝ) (γ : Fin 2 → ℝ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 3 φ)
    (y v : Fin 2 → ℝ) :
    fderiv ℝ (blk p a γ φ) y v = dt2 γ v * φ (rr p y) +
        aff a γ y * (deriv φ (rr p y) * (-2 * dt2 y v / kap p)) ∧
      fderiv ℝ (fderiv ℝ (blk p a γ φ)) y v v =
        2 * (dt2 γ v * (deriv φ (rr p y) * (-2 * dt2 y v / kap p))) +
        aff a γ y * (deriv (deriv φ) (rr p y) * (-2 * dt2 y v / kap p) ^ 2 +
          deriv φ (rr p y) * (-2 * dt2 v v / kap p)) := by
  have hd : ∀ r, HasDerivAt φ (deriv φ r) r := fun r =>
    (hφ.differentiable (by norm_num) r).hasDerivAt
  have hd2 : ∀ r, HasDerivAt (deriv φ) (deriv (deriv φ) r) r := fun r => by
    have h : ContDiff ℝ 2 (deriv φ) := by
      have := hφ.iterate_deriv' 2 1
      simpa using this
    exact (h.differentiable (by norm_num) r).hasDerivAt
  -- the two inner curves
  let R : ℝ → ℝ := fun t => rr p (y + t • v)
  let R' : ℝ → ℝ := fun t => (-2 * dt2 y v - 2 * t * dt2 v v) / kap p
  have hRe : ∀ t, R t = (dco p ^ 2 - ((y 0 + t * v 0) ^ 2 + (y 1 + t * v 1) ^ 2)) / kap p :=
    fun t => rfl
  have hR : ∀ t, HasDerivAt R (R' t) t := fun t => by
    have h0 : ∀ i, HasDerivAt (fun t : ℝ => (y i + t * v i) ^ 2) (2 * (y i + t * v i) * v i) t :=
      fun i => by
        have h := (((hasDerivAt_id t).mul_const (v i)).const_add (y i)).pow 2
        exact h.congr_deriv (by simp)
    have h := (((h0 0).add (h0 1)).const_sub (dco p ^ 2)).div_const (kap p)
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    · simp only [R', dt2]; ring
    · rw [hRe]; simp only [Pi.add_apply]
  have hR'd : HasDerivAt R' (-2 * dt2 v v / kap p) 0 := by
    have h := ((((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (dt2 v v)).const_sub
      (-2 * dt2 y v)).div_const (kap p)
    refine (h.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp only [R', id]
  let A : ℝ → ℝ := fun t => aff a γ (y + t • v)
  have hA : ∀ t, HasDerivAt A (dt2 γ v) t := fun t => by
    have h := ((hasDerivAt_id t).mul_const (dt2 γ v)).const_add (aff a γ y)
    refine (h.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp only [A, aff, dt2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, id]; ring
  have h1 : ∀ t, HasDerivAt (fun t : ℝ => blk p a γ φ (y + t • v))
      (dt2 γ v * φ (R t) + A t * (deriv φ (R t) * R' t)) t := fun t =>
    (hA t).mul ((hd (R t)).comp t (hR t))
  have h2 : HasDerivAt (fun t : ℝ => dt2 γ v * φ (R t) + A t * (deriv φ (R t) * R' t))
      (dt2 γ v * (deriv φ (R 0) * R' 0) + (dt2 γ v * (deriv φ (R 0) * R' 0) +
        A 0 * (deriv (deriv φ) (R 0) * R' 0 * R' 0 + deriv φ (R 0) * (-2 * dt2 v v / kap p)))) 0 :=
    (((hd (R 0)).comp 0 (hR 0)).const_mul (dt2 γ v)).add
      ((hA 0).mul (((hd2 (R 0)).comp 0 (hR 0)).mul hR'd))
  have h := fderiv_of_line (contDiff_blk p a γ hφ) (Eventually.of_forall h1) h2
  have eR : R 0 = rr p y := by simp only [R, zero_smul, add_zero]
  have eA : A 0 = aff a γ y := by simp only [A, zero_smul, add_zero]
  have eR' : R' 0 = -2 * dt2 y v / kap p := by simp [R']
  rw [eR, eA, eR'] at h
  refine ⟨h.1, h.2.trans (by ring)⟩

/-- The drift of `sin² (X/2)`. -/
def bet (p : Seed) (t : ℝ) (e : PlaneRay) : ℝ :=
  (-2 * dt2 (Yv p t e) (dY p t e) - 1) / kap p

/-- **The generator of a block along the ray.** -/
def gb (p : Seed) (a : ℝ) (γ : Fin 2 → ℝ) (φ0 φ1 φ2 : ℝ) (t : ℝ) (e : PlaneRay) : ℝ :=
  dt2 γ (dY p t e) * φ0 + aff a γ (Yv p t e) *
    (φ1 * bet p t e + (1 / 2) * φ2 * (Real.sin (rX t e) / (2 * cco p)) ^ 2) -
      dt2 γ (uY t e) * φ1 * (Real.sin (rX t e) / (2 * cco p))

/-- **The derivative of a block in the bracket direction along the ray.** -/
def db (p : Seed) (a : ℝ) (γ : Fin 2 → ℝ) (φ0 φ1 : ℝ) (t : ℝ) (e : PlaneRay) : ℝ :=
  dt2 γ (uY t e) * φ0 - aff a γ (Yv p t e) * φ1 * (Real.sin (rX t e) / (2 * cco p))

section Along

variable (p : Seed) (t : ℝ) (e : PlaneRay)

theorem Yv_zero : Yv p t e 0 = cco p * Real.cos (rU t e) + uco p * Real.cos (rU t e + rX t e) := by
  have hr : ∀ w : ℝ, (cis w).re = Real.cos w := fun w => Complex.exp_ofReal_mul_I_re w
  show (sg p t e).re = _
  rw [sg, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hr, hr]

theorem Yv_one : Yv p t e 1 = cco p * Real.sin (rU t e) + uco p * Real.sin (rU t e + rX t e) := by
  have hr : ∀ w : ℝ, (cis w).im = Real.sin w := fun w => Complex.exp_ofReal_mul_I_im w
  show (sg p t e).im = _
  rw [sg, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, hr, hr]

theorem dco_eq : dco p = cco p + uco p := by unfold dco cco uco; ring

theorem normSq_Yv : Yv p t e 0 ^ 2 + Yv p t e 1 ^ 2 =
    dco p ^ 2 - kap p * Real.sin (rX t e / 2) ^ 2 := by
  have h2 : Real.sin (rX t e / 2) ^ 2 = (1 - Real.cos (rX t e)) / 2 := by
    have := Real.cos_sq (rX t e / 2)
    rw [show 2 * (rX t e / 2) = rX t e by ring] at this
    have h1 := Real.sin_sq_add_cos_sq (rX t e / 2)
    linarith
  rw [Yv_zero, Yv_one, h2, dco_eq, kap, Real.cos_add, Real.sin_add]
  have h1 := Real.sin_sq_add_cos_sq (rU t e)
  have h3 := Real.sin_sq_add_cos_sq (rX t e)
  set s := Real.sin (rU t e); set c := Real.cos (rU t e)
  set s' := Real.sin (rX t e); set c' := Real.cos (rX t e)
  linear_combination (cco p ^ 2 + 2 * cco p * uco p * c' + uco p ^ 2 * (s' ^ 2 + c' ^ 2)) * h1 +
    uco p ^ 2 * h3

variable {p}

theorem rr_Yv (hk : kap p ≠ 0) : rr p (Yv p t e) = Real.sin (rX t e / 2) ^ 2 := by
  rw [rr, normSq_Yv]; field_simp; ring

theorem dt2_uY : dt2 (Yv p t e) (uY t e) = uco p * Real.sin (rX t e) := by
  have h1 := Real.sin_sq_add_cos_sq (rU t e)
  show Yv p t e 0 * -Real.sin (rU t e) + Yv p t e 1 * Real.cos (rU t e) = _
  rw [Yv_zero, Yv_one, Real.cos_add, Real.sin_add]
  linear_combination uco p * Real.sin (rX t e) * h1

theorem dt2_uu : dt2 (uY t e) (uY t e) = 1 := by
  have h1 := Real.sin_sq_add_cos_sq (rU t e)
  show -Real.sin (rU t e) * -Real.sin (rU t e) + Real.cos (rU t e) * Real.cos (rU t e) = 1
  linear_combination h1

theorem dir_eq (hk : kap p ≠ 0) : -2 * dt2 (Yv p t e) (uY t e) / kap p =
    -(Real.sin (rX t e) / (2 * cco p)) := by
  have hc : cco p ≠ 0 := by
    intro h; exact hk (by simp [kap, h])
  have hu : uco p ≠ 0 := by
    intro h; exact hk (by simp [kap, h])
  rw [dt2_uY, kap]; field_simp; ring

/-- **The generator and the bracket direction of a block along the ray.** -/
theorem blk_along (hk : kap p ≠ 0) (a : ℝ) (γ : Fin 2 → ℝ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 3 φ) :
    fderiv ℝ (blk p a γ φ) (Yv p t e) (uY t e) =
        db p a γ (φ (Real.sin (rX t e / 2) ^ 2)) (deriv φ (Real.sin (rX t e / 2) ^ 2)) t e ∧
      fderiv ℝ (blk p a γ φ) (Yv p t e) (dY p t e) + (1 / 2) *
        fderiv ℝ (fderiv ℝ (blk p a γ φ)) (Yv p t e) (uY t e) (uY t e) =
          gb p a γ (φ (Real.sin (rX t e / 2) ^ 2)) (deriv φ (Real.sin (rX t e / 2) ^ 2))
            (deriv (deriv φ) (Real.sin (rX t e / 2) ^ 2)) t e := by
  have h1 := fderiv_blk p a γ hφ (Yv p t e) (uY t e)
  have h2 := (fderiv_blk p a γ hφ (Yv p t e) (dY p t e)).1
  rw [dir_eq t e hk, dt2_uu, rr_Yv t e hk] at h1
  rw [rr_Yv t e hk] at h2
  constructor
  · rw [h1.1]; unfold db; ring
  · rw [h1.2, h2]; unfold gb bet; ring

end Along

end IGBlueprint.Lib.N21_3Fin
