import IGBlueprint.Fields
import LQGMetric.Field.ZeroBoundaryLaw
import InteractingSLE.Spec.Sobolev.GFFRegularity

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Distributions

/-! # Node 21.3, step 1(b)(ii): the variance is continuous in the test

For an admissible window `V`, a compact `K ⊆ V` and a family `Φ : Θ → Test U` that is continuous
and supported in `K`, the map `y ↦ greenCov V (Φ y) (Φ y)` is continuous
(`continuous_greenCov_param`).

* The tests are read as tests of `V` (`onV`).
* `zbRiesz V` is linear (`zbRiesz_addV`, `zbRiesz_smulV`), so
  `‖zbRiesz (Φ y) - zbRiesz (Φ y₀)‖ ≤ ‖Φ y - Φ y₀‖_∞ √Var⟨χ⟩` for a cutoff `χ = 1` on `K`
  (`norm_zbRiesz_leV`). These three are the proofs of `N9_5.zbRiesz_add`, `N9_5.zbRiesz_smul` and
  `N9_5.norm_zbRiesz_le` (Lib/N9_5P.lean), repeated here on Leo's modules alone: the import
  closure of N9_5P contains S21Entrance, which would make a cycle with node 21.3.
* `greenCov V φ φ = ‖zbRiesz φ‖²`.

With `condExp_character_of_param` (N21_3Lim) this closes 1(b) up to the parametrisation of a
random test. -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint LQGMetric

theorem integrable_mul_testV {V : Window} (φ : Test V) {v : ℂ → ℝ}
    (hv : v ∈ QuantumZipper.zeroSpace (V : Set ℂ)) : Integrable (fun x => v x * φ x) :=
  (hv.1.continuous.mul φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left

theorem zbRiesz_addV {V : Window} (hadm : ZBAdmissible V) (φ ψ : Test V) :
    zbRiesz V (φ + ψ) = zbRiesz V φ + zbRiesz V ψ := by
  by_cases hpos : ∃ g ∈ QuantumZipper.zeroSpace (V : Set ℂ),
      0 < QuantumZipper.dirichletEnergyOn V g
  · refine eq_of_mem_gradClosure (zbRiesz_mem _) (add_mem (zbRiesz_mem _) (zbRiesz_mem _))
      fun v hv => ?_
    rw [inner_add_left, inner_zbRiesz_gradFeat hadm hpos _ hv, inner_zbRiesz_gradFeat hadm hpos _ hv,
      inner_zbRiesz_gradFeat hadm hpos _ hv,
      ← integral_add (integrable_mul_testV φ hv) (integrable_mul_testV ψ hv)]
    congr 1
    funext x
    show v x * (φ x + ψ x) = v x * φ x + v x * ψ x
    ring
  · rw [zbRiesz_eq_zero_of_nopos hpos, zbRiesz_eq_zero_of_nopos hpos,
      zbRiesz_eq_zero_of_nopos hpos, add_zero]

theorem zbRiesz_smulV {V : Window} (hadm : ZBAdmissible V) (c : ℝ) (φ : Test V) :
    zbRiesz V (c • φ) = c • zbRiesz V φ := by
  by_cases hpos : ∃ g ∈ QuantumZipper.zeroSpace (V : Set ℂ),
      0 < QuantumZipper.dirichletEnergyOn V g
  · refine eq_of_mem_gradClosure (zbRiesz_mem _) (Submodule.smul_mem _ c (zbRiesz_mem _))
      fun v hv => ?_
    rw [real_inner_smul_left, inner_zbRiesz_gradFeat hadm hpos _ hv,
      inner_zbRiesz_gradFeat hadm hpos _ hv, ← integral_const_mul]
    congr 1
    funext x
    show v x * (c * φ x) = c * (v x * φ x)
    ring
  · rw [zbRiesz_eq_zero_of_nopos hpos, zbRiesz_eq_zero_of_nopos hpos, smul_zero]

/-- `‖zbRiesz g‖ ≤ M √Var⟨χ⟩` when `|g| ≤ M χ`. -/
theorem norm_zbRiesz_leV {V : Window} (hadm : ZBAdmissible V) {g χ : Test V} (hχ : ∀ x, 0 ≤ χ x)
    {M : ℝ} (hM : 0 ≤ M) (hg : ∀ x, |g x| ≤ M * χ x) :
    ‖zbRiesz V g‖ ≤ M * √(QuantumZipper.zeroGFFTestCov V χ χ) := by
  have hC := zeroGFFTestCov_self_nonneg hadm χ
  have hle : QuantumZipper.zeroGFFTestCov V g g ≤ M ^ 2 * QuantumZipper.zeroGFFTestCov V χ χ := by
    refine InteractingSLE.Sobolev.zeroGFFTestCov_le_of_forall hadm
      (mul_nonneg (sq_nonneg M) hC) fun v hv => ?_
    have hE := QuantumZipper.K3.dirichletEnergyOn_nonneg_K3 (V : Set ℂ) v
    have hi1 : Integrable (fun x => |v x * g x|) := (integrable_mul_testV g hv).abs
    have hi2 : Integrable (fun x => |v x| * χ x) :=
      (hv.1.continuous.abs.mul χ.continuous).integrable_of_hasCompactSupport
        χ.hasCompactSupport.mul_left
    have h1 : |∫ x, v x * g x| ≤ M * (√(QuantumZipper.zeroGFFTestCov V χ χ) *
        √(QuantumZipper.dirichletEnergyOn V v)) := by
      calc |∫ x, v x * g x| ≤ ∫ x, |v x * g x| := abs_integral_le_integral_abs
        _ ≤ ∫ x, M * (|v x| * χ x) := by
            refine integral_mono hi1 (hi2.const_mul M) fun x => ?_
            rw [abs_mul]
            calc |v x| * |g x| ≤ |v x| * (M * χ x) :=
                  mul_le_mul_of_nonneg_left (hg x) (abs_nonneg _)
              _ = M * (|v x| * χ x) := by ring
        _ = M * ∫ x, |v x| * χ x := integral_const_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (InteractingSLE.Sobolev.integral_abs_mul_le hadm χ hχ hv) hM
    calc (∫ x, v x * g x) ^ 2 = |∫ x, v x * g x| ^ 2 := (sq_abs _).symm
      _ ≤ (M * (√(QuantumZipper.zeroGFFTestCov V χ χ) *
          √(QuantumZipper.dirichletEnergyOn V v))) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = M ^ 2 * QuantumZipper.zeroGFFTestCov V χ χ * QuantumZipper.dirichletEnergyOn V v := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hC, Real.sq_sqrt hE]
          ring
  rw [norm_eq_sqrt_real_inner, ← zeroGFFTestCov_eq_inner hadm]
  calc √(QuantumZipper.zeroGFFTestCov V g g)
      ≤ √(M ^ 2 * QuantumZipper.zeroGFFTestCov V χ χ) := Real.sqrt_le_sqrt hle
    _ = M * √(QuantumZipper.zeroGFFTestCov V χ χ) := by
        rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM]

/-- A test of `U` supported in `V`, read as a test of `V`. -/
def onV {U V : Window} (φ : Test U) (h : tsupport φ ⊆ V) : Test V where
  toFun := φ
  contDiff' := φ.contDiff
  hasCompactSupport' := φ.hasCompactSupport
  tsupport_subset' := h

@[simp] theorem onV_apply {U V : Window} (φ : Test U) (h : tsupport φ ⊆ V) (x : ℂ) :
    onV φ h x = φ x := rfl

theorem zbRiesz_sub {V : Window} (hadm : ZBAdmissible V) (a b : Test V) :
    zbRiesz V (a - b) = zbRiesz V a - zbRiesz V b := by
  have : a - b = a + (-1 : ℝ) • b := by rw [neg_one_smul, sub_eq_add_neg]
  rw [this, zbRiesz_addV hadm, zbRiesz_smulV hadm, neg_one_smul, sub_eq_add_neg]

/-- **1(b)(ii): the variance is continuous along a continuous family of tests.** -/
theorem continuous_greenCov_param {U V : Window} (hadm : ZBAdmissible V) {K : Set ℂ}
    (hK : IsCompact K) (hKV : K ⊆ V) {Θ : Type*} [TopologicalSpace Θ] {Φ : Θ → Test U}
    (hΦ : Continuous Φ) (hs : ∀ y, tsupport (Φ y) ⊆ K) :
    Continuous fun y => greenCov (points V) (Φ y) (Φ y) := by
  obtain ⟨χ, hχ, hχ1⟩ := InteractingSLE.Sobolev.exists_cutoff_testOn (D := V) hK hKV
  set c := √(QuantumZipper.zeroGFFTestCov V χ χ)
  set ψ : Θ → Test V := fun y => onV (Φ y) ((hs y).trans hKV) with hψ
  set T := TestFunction.toBoundedContinuousFunctionCLM ℝ (Ω := U) (F := ℝ) (n := ⊤)
  have hT : Continuous fun y => T (Φ y) := T.continuous.comp hΦ
  have hR : Continuous fun y => zbRiesz V (ψ y) := by
    rw [continuous_iff_continuousAt]
    intro y0
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hb : ∀ y, ‖zbRiesz V (ψ y) - zbRiesz V (ψ y0)‖ ≤ ‖T (Φ y) - T (Φ y0)‖ * c := by
      intro y
      rw [← zbRiesz_sub hadm]
      refine norm_zbRiesz_leV hadm (fun x => (hχ x).1) (norm_nonneg _) fun x => ?_
      have hx : (ψ y - ψ y0) x = Φ y x - Φ y0 x := rfl
      rw [hx]
      by_cases hxK : x ∈ K
      · rw [hχ1 hxK, Pi.one_apply, mul_one, ← Real.norm_eq_abs]
        have := BoundedContinuousFunction.norm_coe_le_norm (T (Φ y) - T (Φ y0)) x
        simpa [T] using this
      · have h1 : Φ y x = 0 := image_eq_zero_of_notMem_tsupport fun h => hxK (hs y h)
        have h2 : Φ y0 x = 0 := image_eq_zero_of_notMem_tsupport fun h => hxK (hs y0 h)
        rw [h1, h2, sub_zero, abs_zero]
        exact mul_nonneg (norm_nonneg _) (hχ x).1
    have ht : Tendsto (fun y => ‖T (Φ y) - T (Φ y0)‖ * c) (𝓝 y0) (𝓝 0) := by
      have := ((hT.tendsto y0).sub_const (T (Φ y0))).norm.mul_const c
      simpa using this
    exact squeeze_zero (fun _ => norm_nonneg _) hb ht
  have heq : (fun y => greenCov (points V) (Φ y) (Φ y)) =
      fun y => ⟪zbRiesz V (ψ y), zbRiesz V (ψ y)⟫ := by
    funext y
    exact zeroGFFTestCov_eq_inner hadm (ψ y) (ψ y)
  rw [heq]
  exact hR.inner hR

end IGBlueprint.Lib.N21_3
