import IGBlueprint.Lib.N32_3FinSpC
import IGBlueprint.Lib.N26_1FinPlate
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N4_1Proj

/-!
# Node 34.5, the projection test in the plane: tests

`cov_quad`, `harmonic_dir`: the Green form and a harmonic mean in the direction `dirTest u`. For orthonormal tests `v`:
`T_cmb` (a combination of the coefficients is the value at one test), `T_p0` (the value of the remainder is the value at a test which
is orthogonal to `v`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Classical RealInnerProductSpace

namespace IGBlueprint.Lib.N34_5FinPrj
open IGBlueprint IGBlueprint.Lib.N25_1Fin LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
open QuantumZipper (zeroSpace)

/-- A test as an element of the Dirichlet space. -/
def dz (f : PlaneTest) : zsSub ((⊤ : Opens ℂ) : Set ℂ) := ⟨f, f.contDiff, f.hasCompactSupport, subset_univ _⟩

theorem dir_cm (f : PlaneTest) : dirTest f = cmTest f := N26_1Fin.asTest_negLap (dz f)

theorem dir_add (f g : PlaneTest) : dirTest (f + g) = dirTest f + dirTest g := by
  rw [dir_cm, dir_cm, dir_cm]; exact cmTest_add (dz f).2 (dz g).2 (dz (f + g)).2

theorem dir_smul (a : ℝ) (f : PlaneTest) : dirTest (a • f) = a • dirTest f := by
  rw [dir_cm, dir_cm]; exact cmTest_smul a (dz f).2 (dz (a • f)).2

/-- Dirichlet directions, as a linear map. -/
def dirL : PlaneTest →ₗ[ℝ] PlaneTest where
  toFun := dirTest
  map_add' := dir_add
  map_smul' := dir_smul

theorem int_dir (f g : PlaneTest) : ∫ z, f z * dirTest g z = ⟪gd (dz f), gd (dz g)⟫ := by
  rw [real_inner_comm, ← pr_lap (dz g), inner_pr_gd, dir_cm]
  exact integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)

theorem dirPair_eq (f g : PlaneTest) : dirPair (points ⊤) f g = ∫ z, f z * dirTest g z := by
  have he : ∀ f : PlaneTest, energy (points ⊤) f = ‖gd (dz f)‖ ^ 2 := fun f => by
    rw [norm_gd_sq]; exact (gradEnergy_eq_dirichletEnergyOn ⊤ (dz f).2).symm
  have hs : gd (dz (f + g)) = gd (dz f) + gd (dz g) := by rw [← map_add]; rfl
  have h1 : energy (points ⊤) ((f : ℂ → ℝ) + g) = energy (points ⊤) (f + g : PlaneTest) := rfl
  unfold dirPair
  rw [h1, he, he, he, hs, int_dir, norm_add_sq_real]
  ring

/-- **The Green form in a Dirichlet direction.** -/
theorem cov_quad {O : Window} (hO : ZBAdmissible O) {u : PlaneTest} (hu : tsupport (u : ℂ → ℝ) ⊆ points O) (φ : PlaneTest) :
    greenCov (points O) (φ + dirTest u : PlaneTest) (φ + dirTest u : PlaneTest) =
      greenCov (points O) φ φ + 2 * (∫ z, u z * φ z) + ∫ z, u z * dirTest u z := by
  let f : zsSub (O : Set ℂ) := ⟨u, u.contDiff, u.hasCompactSupport, hu⟩
  have h1 : rv O (dirTest u) = gd (up f) := by rw [dir_cm]; exact rv_lap hO f
  have h2 := norm_rv_sq hO (φ + dirTest u)
  rw [rv_add hO, h1, norm_add_sq_real, norm_rv_sq hO φ, inner_rv_gd hO φ f] at h2
  have h3 : ‖gd (up f)‖ ^ 2 = ∫ z, u z * dirTest u z := by
    rw [int_dir, real_inner_self_eq_norm_sq]; rfl
  rw [h3] at h2
  have h4 : ∫ z, u z * φ z = ∫ z, φ z * f.1 z := integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)
  rw [h4]; exact h2.symm

theorem tsupport_dir (u : PlaneTest) : tsupport (dirTest u : ℂ → ℝ) ⊆ tsupport (u : ℂ → ℝ) := by
  rw [dir_cm]; exact tsupport_cmTest_subset (dz u).2

/-- A distribution which is harmonic on `O` does not see the Dirichlet directions of `O`. -/
theorem harmonic_dir {M : PlaneField} {O : Set ℂ} (hO : IsOpen O) (hM : HarmonicDist M O) {u : PlaneTest}
    (hu : tsupport (u : ℂ → ℝ) ⊆ O) : M (dirTest u) = 0 := by
  obtain ⟨f, hf, hr⟩ := hM
  rw [hr _ ((tsupport_dir u).trans hu), dir_cm]
  exact LQGMetric.HarmLoc.integral_mul_cmTest_of_harmonic hO hf u hu

/-! ### Coefficients and remainder -/

theorem int_mul (φ : PlaneTest) {f : ℂ → ℝ} (hf : Continuous f) : Integrable fun z => f z * φ z :=
  (hf.mul φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left

theorem reg_test (w φ : PlaneTest) : regular ⊤ w φ = ∫ z, w z * φ z :=
  N25_2.regular_apply (w.continuous.continuousOn.locallyIntegrableOn (⊤ : Window).isOpen.measurableSet) φ

variable {n : ℕ} (v : Fin n → PlaneTest)

theorem coeff_eq (T : PlaneField) (i : Fin n) : coefficients v 0 T i = T (dirTest (v i)) := by
  have h : regular ⊤ (0 : ℂ → ℝ) = 0 := N25_2.regular_zero ⊤
  rw [coefficients, h, sub_zero]

theorem rem_eq (T : PlaneField) (φ : PlaneTest) :
    remainder v 0 T φ = T φ - ∑ i, T (dirTest (v i)) * ∫ z, v i z * φ z := by
  simp only [remainder, coeff_eq v]
  rw [_root_.sub_apply, _root_.sum_apply]
  simp only [_root_.smul_apply, smul_eq_mul, reg_test]

/-- The combination `Σ uᵢ vᵢ`. -/
def cmb (u : Fin n → ℝ) : PlaneTest := ∑ i, u i • v i

/-- The test whose value on the field is the remainder at `φ`. -/
def p0 (φ : PlaneTest) : PlaneTest := φ - ∑ i, (∫ z, v i z * φ z) • dirTest (v i)

theorem dir_cmb (u : Fin n → ℝ) : dirTest (cmb v u) = ∑ i, u i • dirTest (v i) := by
  show dirL (cmb v u) = _
  unfold cmb
  rw [map_sum]
  simp only [map_smul]; rfl

theorem T_p0 (T : PlaneField) (φ : PlaneTest) : T (p0 v φ) = remainder v 0 T φ := by
  rw [rem_eq v]
  simp only [p0, map_sub, map_sum, map_smul, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem T_cmb (T : PlaneField) (u : Fin n → ℝ) : T (dirTest (cmb v u)) = ∑ i, u i * coefficients v 0 T i := by
  rw [dir_cmb]
  simp only [map_sum, map_smul, smul_eq_mul, coeff_eq v]

theorem int_cmb (u : Fin n → ℝ) (χ : PlaneTest) : ∫ z, cmb v u z * χ z = ∑ i, u i * ∫ z, v i z * χ z := by
  have h : ∀ z, cmb v u z * χ z = ∑ i, u i * (v i z * χ z) := fun z => by
    have : cmb v u z = ∑ i, u i * v i z := by
      unfold cmb
      rw [_root_.sum_apply]; rfl
    rw [this, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
  simp only [h]
  rw [integral_finsetSum _ fun i _ => (int_mul χ (v i).continuous).const_mul _]
  simp only [integral_const_mul]

theorem int_lin (w : PlaneTest) (u : Fin n → ℝ) :
    ∫ z, w z * (∑ i, u i • dirTest (v i) : PlaneTest) z = ∑ i, u i * ∫ z, w z * dirTest (v i) z := by
  rw [← reg_test, map_sum]
  simp only [map_smul, smul_eq_mul, reg_test]

theorem cmb_sq (hv : OrthonormalTests v) (u : Fin n → ℝ) : ∫ z, cmb v u z * dirTest (cmb v u) z = ∑ i, u i ^ 2 := by
  have ho : ∀ i j, ∫ z, v i z * dirTest (v j) z = if i = j then 1 else 0 := fun i j => by
    rw [← dirPair_eq]; exact hv i j
  rw [int_cmb, dir_cmb]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [int_lin]
  simp only [ho, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

theorem p0_orth (hv : OrthonormalTests v) (φ : PlaneTest) (i : Fin n) : ∫ z, v i z * p0 v φ z = 0 := by
  have ho : ∀ i j, ∫ z, v i z * dirTest (v j) z = if i = j then 1 else 0 := fun i j => by
    rw [← dirPair_eq]; exact hv i j
  rw [← reg_test, p0, map_sub, reg_test, reg_test, int_lin]
  simp only [ho, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, sub_self]

theorem tsupport_cmb {A : Set ℂ} (u : Fin n → ℝ) (h : ∀ i, tsupport (v i : ℂ → ℝ) ⊆ A) : tsupport (cmb v u : ℂ → ℝ) ⊆ A := by
  have hc : IsClosed (⋃ i, tsupport (v i : ℂ → ℝ)) := isClosed_iUnion_of_finite fun i => isClosed_tsupport _
  refine (closure_minimal (fun z hz => ?_) hc).trans (iUnion_subset h)
  by_contra hne
  refine hz ?_
  unfold cmb
  rw [_root_.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  show u i * v i z = 0
  rw [image_eq_zero_of_notMem_tsupport fun h' => hne (mem_iUnion.2 ⟨i, h'⟩), mul_zero]

end IGBlueprint.Lib.N34_5FinPrj
