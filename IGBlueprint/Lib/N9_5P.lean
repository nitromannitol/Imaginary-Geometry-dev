import IGBlueprint.Lib.N9_5
import LQGMetric.Field.ZeroBoundaryLaw
import InteractingSLE.Spec.Sobolev.GFFRegularity

/-!
# Node 9.5: existence of the Green potential

For an admissible window `U` and a test `f`, the map `g ↦ greenCov (points U) f g` is a
distribution (`exists_green`). This is the property chosen by `greenPotential f`.

* `zbRiesz` is additive and homogeneous (`zbRiesz_add`, `zbRiesz_smul`). Both sides lie in the
  closure and pair in the same way with every `gradFeat v` (`inner_zbRiesz_gradFeat`), so
  `g ↦ greenCov f g = ⟪zbRiesz f, zbRiesz g⟫` is linear (`linG`).
* For `|g| ≤ M χ` with a nonnegative cutoff `χ`, `Var⟨g⟩ ≤ M² Var⟨χ⟩`. This follows from the
  variational formula (`zeroGFFTestCov_le_of_forall`) and the L¹ Poincaré inequality
  (`integral_abs_mul_le`); see `cov_le_of_abs_le`. Hence on `𝓓_K` we get
  `|greenCov f g| ≤ ‖zbRiesz f‖ √Var⟨χ_K⟩ ‖g‖_∞` (`abs_linG_le`).
* The universal property of the test-function topology (`TestFunction.continuous_iff_continuous_comp`)
  then gives continuity.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Distributions

namespace IGBlueprint.Lib.N9_5

open IGBlueprint LQGMetric

variable {U : Window}

theorem integrable_mul_test (φ : Test U) {v : ℂ → ℝ} (hv : v ∈ QuantumZipper.zeroSpace (U : Set ℂ)) :
    Integrable (fun x => v x * φ x) :=
  (hv.1.continuous.mul φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left

theorem zbRiesz_add (hadm : ZBAdmissible U) (φ ψ : Test U) :
    zbRiesz U (φ + ψ) = zbRiesz U φ + zbRiesz U ψ := by
  by_cases hpos : ∃ g ∈ QuantumZipper.zeroSpace (U : Set ℂ),
      0 < QuantumZipper.dirichletEnergyOn U g
  · refine eq_of_mem_gradClosure (zbRiesz_mem _) (add_mem (zbRiesz_mem _) (zbRiesz_mem _))
      fun v hv => ?_
    rw [inner_add_left, inner_zbRiesz_gradFeat hadm hpos _ hv, inner_zbRiesz_gradFeat hadm hpos _ hv,
      inner_zbRiesz_gradFeat hadm hpos _ hv,
      ← integral_add (integrable_mul_test φ hv) (integrable_mul_test ψ hv)]
    congr 1
    funext x
    show v x * (φ x + ψ x) = v x * φ x + v x * ψ x
    ring
  · rw [zbRiesz_eq_zero_of_nopos hpos, zbRiesz_eq_zero_of_nopos hpos,
      zbRiesz_eq_zero_of_nopos hpos, add_zero]

theorem zbRiesz_smul (hadm : ZBAdmissible U) (c : ℝ) (φ : Test U) :
    zbRiesz U (c • φ) = c • zbRiesz U φ := by
  by_cases hpos : ∃ g ∈ QuantumZipper.zeroSpace (U : Set ℂ),
      0 < QuantumZipper.dirichletEnergyOn U g
  · refine eq_of_mem_gradClosure (zbRiesz_mem _) (Submodule.smul_mem _ c (zbRiesz_mem _))
      fun v hv => ?_
    rw [real_inner_smul_left, inner_zbRiesz_gradFeat hadm hpos _ hv,
      inner_zbRiesz_gradFeat hadm hpos _ hv, ← integral_const_mul]
    congr 1
    funext x
    show v x * (c * φ x) = c * (v x * φ x)
    ring
  · rw [zbRiesz_eq_zero_of_nopos hpos, zbRiesz_eq_zero_of_nopos hpos, smul_zero]

theorem gc_eq (hadm : ZBAdmissible U) (f g : Test U) :
    greenCov (points U) f g = ⟪zbRiesz U f, zbRiesz U g⟫ :=
  zeroGFFTestCov_eq_inner hadm f g

/-- `g ↦ greenCov (points U) f g` as a linear map. -/
def linG (hadm : ZBAdmissible U) (f : Test U) : Test U →ₗ[ℝ] ℝ where
  toFun g := greenCov (points U) f g
  map_add' g h := by
    simp only
    rw [gc_eq hadm, gc_eq hadm, gc_eq hadm, zbRiesz_add hadm, inner_add_right]
  map_smul' c g := by
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [gc_eq hadm, gc_eq hadm, zbRiesz_smul hadm, real_inner_smul_right]

theorem linG_apply (hadm : ZBAdmissible U) (f g : Test U) :
    linG hadm f g = greenCov (points U) f g := rfl

/-- `Var⟨g⟩ ≤ M² Var⟨χ⟩` when `|g| ≤ M χ`. -/
theorem cov_le_of_abs_le (hadm : ZBAdmissible U) {g χ : Test U} (hχ : ∀ x, 0 ≤ χ x) {M : ℝ}
    (hM : 0 ≤ M) (hg : ∀ x, |g x| ≤ M * χ x) :
    QuantumZipper.zeroGFFTestCov U g g ≤ M ^ 2 * QuantumZipper.zeroGFFTestCov U χ χ := by
  have hC := zeroGFFTestCov_self_nonneg hadm χ
  refine InteractingSLE.Sobolev.zeroGFFTestCov_le_of_forall hadm
    (mul_nonneg (sq_nonneg M) hC) fun v hv => ?_
  have hE := QuantumZipper.K3.dirichletEnergyOn_nonneg_K3 (U : Set ℂ) v
  have hvc : Continuous v := hv.1.continuous
  have hi1 : Integrable (fun x => |v x * g x|) := (integrable_mul_test g hv).abs
  have hi2 : Integrable (fun x => |v x| * χ x) :=
    (hvc.abs.mul χ.continuous).integrable_of_hasCompactSupport χ.hasCompactSupport.mul_left
  have h1 : |∫ x, v x * g x| ≤ M * (√(QuantumZipper.zeroGFFTestCov U χ χ) *
      √(QuantumZipper.dirichletEnergyOn U v)) := by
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
  have h2 : 0 ≤ M * (√(QuantumZipper.zeroGFFTestCov U χ χ) *
      √(QuantumZipper.dirichletEnergyOn U v)) := by positivity
  calc (∫ x, v x * g x) ^ 2 = |∫ x, v x * g x| ^ 2 := (sq_abs _).symm
    _ ≤ (M * (√(QuantumZipper.zeroGFFTestCov U χ χ) *
        √(QuantumZipper.dirichletEnergyOn U v))) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = M ^ 2 * QuantumZipper.zeroGFFTestCov U χ χ * QuantumZipper.dirichletEnergyOn U v := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hC, Real.sq_sqrt hE]
        ring

theorem norm_zbRiesz_le (hadm : ZBAdmissible U) {g χ : Test U} (hχ : ∀ x, 0 ≤ χ x) {M : ℝ}
    (hM : 0 ≤ M) (hg : ∀ x, |g x| ≤ M * χ x) :
    ‖zbRiesz U g‖ ≤ M * √(QuantumZipper.zeroGFFTestCov U χ χ) := by
  rw [norm_eq_sqrt_real_inner, ← zeroGFFTestCov_eq_inner hadm]
  calc √(QuantumZipper.zeroGFFTestCov U g g)
      ≤ √(M ^ 2 * QuantumZipper.zeroGFFTestCov U χ χ) :=
        Real.sqrt_le_sqrt (cov_le_of_abs_le hadm hχ hM hg)
    _ = M * √(QuantumZipper.zeroGFFTestCov U χ χ) := by
        rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM]

theorem abs_linG_le (hadm : ZBAdmissible U) (f : Test U) {g χ : Test U} (hχ : ∀ x, 0 ≤ χ x)
    {M : ℝ} (hM : 0 ≤ M) (hg : ∀ x, |g x| ≤ M * χ x) :
    |linG hadm f g| ≤ ‖zbRiesz U f‖ * √(QuantumZipper.zeroGFFTestCov U χ χ) * M := by
  rw [linG_apply, gc_eq hadm]
  calc |⟪zbRiesz U f, zbRiesz U g⟫| ≤ ‖zbRiesz U f‖ * ‖zbRiesz U g‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ ‖zbRiesz U f‖ * (M * √(QuantumZipper.zeroGFFTestCov U χ χ)) :=
        mul_le_mul_of_nonneg_left (norm_zbRiesz_le hadm hχ hM hg) (norm_nonneg _)
    _ = _ := by ring

theorem continuous_linG (hadm : ZBAdmissible U) (f : Test U) : Continuous (linG hadm f) := by
  rw [TestFunction.continuous_iff_continuous_comp]
  intro K hK
  obtain ⟨χ, hχ, hχ1⟩ := InteractingSLE.Sobolev.exists_cutoff_testOn (D := U) K.isCompact hK
  set A := ‖zbRiesz U f‖ * √(QuantumZipper.zeroGFFTestCov U χ χ) with hA
  let Ψ := (linG hadm f).comp (TestFunction.ofSupportedInCLM ℝ (n := ⊤) (F := ℝ) hK).toLinearMap
  have hΨ : (linG hadm f ∘ TestFunction.ofSupportedIn hK) = Ψ := rfl
  rw [hΨ]
  refine continuous_of_continuousAt_zero Ψ ?_
  have hbound : ∀ g, ‖Ψ g‖ ≤ A * ‖ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℝ g‖ := by
    intro g
    rw [Real.norm_eq_abs]
    refine abs_linG_le hadm f (fun x => (hχ x).1) (norm_nonneg _) fun x => ?_
    show |g x| ≤ _
    by_cases hx : x ∈ (K : Set ℂ)
    · rw [hχ1 hx, Pi.one_apply, mul_one, ← Real.norm_eq_abs]
      exact BoundedContinuousFunction.norm_coe_le_norm
        (ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℝ g) x
    · rw [g.zero_on_compl hx, Pi.zero_apply, abs_zero]
      exact mul_nonneg (norm_nonneg _) (hχ x).1
  have ht : Tendsto (fun g => A * ‖ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℝ g‖)
      (𝓝 0) (𝓝 0) := by
    have h1 := ((ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℝ (E := ℂ) (F := ℝ)
      (n := ⊤) (K := K)).continuous.tendsto 0).norm.const_mul A
    simpa using h1
  show Tendsto Ψ (𝓝 0) (𝓝 (Ψ 0))
  rw [map_zero]
  exact squeeze_zero_norm hbound ht

/-- **The Green potential exists.** -/
theorem exists_green (hadm : ZBAdmissible U) (f : Test U) :
    ∃ G : Fld U, ∀ g : Test U, G g = greenCov (points U) f g :=
  ⟨{ toFun := fun g => linG hadm f g
     map_add' := fun g h => map_add (linG hadm f) g h
     map_smul' := fun c g => map_smul (linG hadm f) c g
     cont := continuous_linG hadm f }, fun _ => rfl⟩

theorem exists_green_strip (f : Test strip) :
    ∃ G : Fld strip, ∀ g : Test strip, G g = greenCov (points strip) f g :=
  exists_green zbAdmissible_strip f

end IGBlueprint.Lib.N9_5
