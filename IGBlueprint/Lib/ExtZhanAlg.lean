import IGBlueprint.Lib.ExtZhanLam

/-! # Witt-algebra identities for the generator -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.ExtZhan

variable {ι : Type} [Fintype ι]

/-- The vector field with components `y_i ^ k`. -/
def pw (k : ℤ) (y : ι → ℝ) : ι → ℝ := fun i => y i ^ k

/-- The derivative along `pw k`. -/
def vf (k : ℤ) (g : (ι → ℝ) → ℝ) (y : ι → ℝ) : ℝ := fderiv ℝ g y (pw k y)

def dpw (k : ℤ) (y : ι → ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi fun i => ((k : ℝ) * y i ^ (k - 1)) • ContinuousLinearMap.proj i

theorem hasFDerivAt_pw (k : ℤ) {y : ι → ℝ} (hy : ∀ i, 0 < y i) :
    HasFDerivAt (pw k) (dpw k y) y := by
  refine hasFDerivAt_pi.2 fun i => ?_
  have h1 := hasDerivAt_zpow (𝕜 := ℝ) k (y i) (Or.inl (hy i).ne')
  exact h1.comp_hasFDerivAt y (hasFDerivAt_apply (𝕜 := ℝ) i y)

theorem contDiffAt_pw (k : ℤ) {n : WithTop ℕ∞} {y : ι → ℝ} (hy : ∀ i, 0 < y i) :
    ContDiffAt ℝ n (pw k) y := by
  refine contDiffAt_pi.2 fun i => ?_
  have h0 : ContDiffAt ℝ n (fun y : ι → ℝ => y i) y := (contDiff_apply ℝ ℝ i).contDiffAt
  cases k with
  | ofNat m => simpa [pw] using h0.pow m
  | negSucc m =>
    have := (h0.pow (m + 1)).inv (pow_ne_zero _ (hy i).ne')
    simp only [pw, zpow_negSucc]; exact this

variable {U : Set (ι → ℝ)} {f g : (ι → ℝ) → ℝ} {y : ι → ℝ}

theorem vf_smooth (hU : IsOpen U) (hp : ∀ y ∈ U, ∀ i, 0 < y i) {n : ℕ} (hg : ContDiffOn ℝ (n + 1 : ℕ) g U)
    (k : ℤ) : ContDiffOn ℝ n (vf k g) U := by
  have h1 : ContDiffOn ℝ n (fderiv ℝ g) U := hg.fderiv_of_isOpen hU (by norm_cast)
  exact h1.clm_apply fun y hy => (contDiffAt_pw k (hp y hy)).contDiffWithinAt

theorem vf_congr (hU : IsOpen U) (h : ∀ y ∈ U, f y = g y) (k : ℤ) : ∀ y ∈ U, vf k f y = vf k g y := by
  intro y hy
  have : f =ᶠ[𝓝 y] g := by filter_upwards [hU.mem_nhds hy] with z hz using h z hz
  rw [vf, vf, this.fderiv_eq]

theorem vf_mul (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) (k : ℤ) :
    vf k (fun z => f z * g z) y = f y * vf k g y + vf k f y * g y := by
  have h : fderiv ℝ (fun z => f z * g z) y = _ := (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  rw [vf, h]
  simp [vf]; ring

theorem vf_comb (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) (a b : ℝ) (k : ℤ) :
    vf k (fun z => a * f z + b * g z) y = a * vf k f y + b * vf k g y := by
  have h : fderiv ℝ (fun z => a * f z + b * g z) y = _ :=
    ((hf.hasFDerivAt.const_mul a).add (hg.hasFDerivAt.const_mul b)).fderiv
  rw [vf, h]
  simp [vf]

/-- **The Witt relation.** -/
theorem vf_comm (hy : ∀ i, 0 < y i) (hg : ContDiffAt ℝ 2 g y) (k l : ℤ) :
    vf k (vf l g) y = vf l (vf k g) y + ((l : ℝ) - k) * vf (k + l - 1) g y := by
  have hd : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) y) y :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hs : IsSymmSndFDerivAt ℝ g y := hg.isSymmSndFDerivAt (by simp)
  have e : ∀ l : ℤ, ∀ v, fderiv ℝ (vf l g) y v =
      fderiv ℝ (fderiv ℝ g) y v (pw l y) + fderiv ℝ g y (dpw l y v) := fun l v => by
    have h1 := hd.clm_apply (hasFDerivAt_pw l hy)
    have h2 : fderiv ℝ (vf l g) y = _ := h1.fderiv
    rw [h2]; simp [add_comm]
  rw [vf, vf, e, e, hs.eq (pw k y) (pw l y)]
  have h3 : dpw l y (pw k y) = dpw k y (pw l y) + ((l : ℝ) - k) • pw (k + l - 1) y := by
    funext i
    have hi := (hy i).ne'
    simp only [dpw, pw, ContinuousLinearMap.coe_pi', smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
    rw [mul_assoc, mul_assoc, ← zpow_add₀ hi, ← zpow_add₀ hi, show l - 1 + k = k + l - 1 by ring,
      show k - 1 + l = k + l - 1 by ring]
    ring
  rw [h3, map_add, map_smul, smul_eq_mul]
  simp only [vf]; ring

/-- The potential of the reflected generator. -/
def lamS (m : ι → ι → ℝ) (y : ι → ℝ) : ℝ := ∑ i, ∑ j, m i j * (2 * (y i - y j) ^ 2)

theorem vf_lamS (m : ι → ι → ℝ) (k : ℤ) (y : ι → ℝ) :
    vf k (lamS m) y = ∑ i, ∑ j, m i j * (4 * (y i - y j) * (y i ^ k - y j ^ k)) := by
  have h : HasFDerivAt (lamS m) (∑ i, ∑ j, (m i j * (4 * (y i - y j))) •
      ((ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ) - ContinuousLinearMap.proj j)) y := by
    refine HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => ?_
    have h1 := (((hasFDerivAt_apply (𝕜 := ℝ) i y).sub (hasFDerivAt_apply (𝕜 := ℝ) j y)).pow 2)
    refine ((h1.const_mul 2).const_mul (m i j)).congr_fderiv ?_
    ext v; simp; ring
  rw [vf, h.fderiv]
  simp [pw, mul_assoc]

theorem vf_lamR (m : ι → ι → ℝ) (k : ℤ) {y : ι → ℝ} (hy : ∀ i, 0 < y i) :
    vf k (lamR m) y = ∑ i, ∑ j, m i j * (4 * (1 / y i - 1 / y j) * (y j ^ (k - 2) - y i ^ (k - 2))) := by
  have hq : ∀ i, HasFDerivAt (fun y : ι → ℝ => 1 / y i)
      ((-(y i ^ 2)⁻¹) • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)) y := fun i => by
    have h1 := (hasDerivAt_inv (hy i).ne').comp_hasFDerivAt y (hasFDerivAt_apply (𝕜 := ℝ) i y)
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_))
    simp [one_div]
  have h : HasFDerivAt (lamR m) (∑ i, ∑ j, (m i j * (4 * (1 / y i - 1 / y j))) •
      ((-(y i ^ 2)⁻¹) • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ) -
        (-(y j ^ 2)⁻¹) • ContinuousLinearMap.proj j)) y := by
    refine HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => ?_
    refine (((((hq i).sub (hq j)).pow 2).const_mul 2).const_mul (m i j)).congr_fderiv ?_
    ext v; simp; ring
  rw [vf, h.fderiv]
  simp only [pw, sum_apply, smul_apply,
    sub_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [zpow_sub₀ (hy i).ne', zpow_sub₀ (hy j).ne']
  have := (hy i).ne'; have := (hy j).ne'
  simp only [zpow_ofNat]
  field_simp
  ring

theorem vf_zero_lamS (m : ι → ι → ℝ) (y : ι → ℝ) : vf 0 (lamS m) y = 0 := by
  rw [vf_lamS]; simp

theorem vf_two_lamR (m : ι → ι → ℝ) (hy : ∀ i, 0 < y i) : vf 2 (lamR m) y = 0 := by
  rw [vf_lamR m 2 hy]; simp

theorem vf_potentials (m : ι → ι → ℝ) (hy : ∀ i, 0 < y i) :
    vf 3 (lamR m) y + vf (-1) (lamS m) y = 0 := by
  rw [vf_lamR m 3 hy, vf_lamS, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  have := (hy i).ne'; have := (hy j).ne'
  rw [show (3 : ℤ) - 2 = 1 by norm_num, zpow_one, zpow_one, zpow_neg_one, zpow_neg_one]
  field_simp
  ring

end IGBlueprint.Lib.ExtZhan
