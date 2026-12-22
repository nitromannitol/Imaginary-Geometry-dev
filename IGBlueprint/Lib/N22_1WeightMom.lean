import IGBlueprint.Lib.N25_2Var
import IGBlueprint.Lib.N25_2Plane
import IGBlueprint.Lib.N22_1WeightCut
import IGBlueprint.Lib.N28_3BoundaryFourier

/-!
# Node 22.1, finite weights: second moments of the harmonic parts

In a split `h = Z + K` on `W` with `Z` zero-boundary and independent of `K`, the second moment of
`K(φ)` is at most that of `h(φ)`. This is bounded uniformly over uniformly bounded tests supported
in one compact set: `plane_sq` (whole-plane field, tests of mass zero), `proper_unif` (proper
field). `probe_fin` integrates these bounds over a finite family of tests.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Weight

open IGBlueprint LQGMetric LQGMetric.MarkovZB InteractingSLE.GFF QuantumZipper
  IGBlueprint.Lib.N25_2

variable {U W : Window} {m : ℂ → ℝ}

section Moments

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z K : Ω → Fld W}

/-- the plane bound -/
def planeB (A R : ℝ) : ℝ := A * A * (π * R ^ 2) * (2 * R * (π * R ^ 2) + logBallConst)

theorem plane_sq {h : Ω → Fld ⊤} (hh : IsWholePlaneGFF h P) (hZ : IsZeroBoundaryGFF W Z P)
    (hind : IndepFun Z K P) (hdec : ∀ ω, restrictDist W (h ω) = Z ω + K ω) {φ : Test W}
    (hmass : mass φ = 0) {A R : ℝ} (hR : 0 ≤ R) (hA : ∀ x, |φ x| ≤ A)
    (hs : ∀ x, R < ‖x‖ → φ x = 0) :
    MemLp (fun ω => K ω φ) 2 P ∧ ∫ ω, K ω φ ^ 2 ∂P ≤ planeB A R := by
  set ψ : TestC := testIncl W ⊤ φ
  have hψ : ∀ x, ψ x = φ x := fun x => by
    show ((testIncl W ⊤ φ : Test ⊤) : ℂ → ℝ) x = _
    rw [coe_testIncl le_top]
  have hm0 : ∫ x, ψ x = 0 := by simp_rw [hψ]; exact hmass
  set ψ0 : TestC0 := ⟨ψ, hm0⟩
  have hXL : MemLp (fun ω => h ω ψ0.1) 2 P := (hh.gaussian.hasGaussianLaw_eval ψ0).memLp_two
  have hZL : MemLp (fun ω => Z ω φ) 2 P := (hZ.process.gaussian.hasGaussianLaw_eval φ).memLp_two
  have hdec' : ∀ᵐ ω ∂P, h ω ψ0.1 = K ω φ + Z ω φ := Eventually.of_forall fun ω => by
    have := congrArg (fun S : Fld W => S φ) (hdec ω)
    rw [restrictDist_apply] at this
    show h ω ψ = _
    rw [this, add_apply, add_comm]
  have hiKZ : IndepFun (fun ω => K ω φ) (fun ω => Z ω φ) P :=
    (hind.comp (measurable_distOn_apply φ) (measurable_distOn_apply φ)).symm
  obtain ⟨hYL, hY⟩ := integral_sq_le_of_indep hXL hZL (hZ.process.centered φ) hiKZ hdec'
  refine ⟨hYL, hY.trans ?_⟩
  have hXsq : ∫ ω, (h ω ψ0.1) ^ 2 ∂P = logCov ψ0.1 ψ0.1 := by
    rw [← hh.covariance_eq ψ0 ψ0, covariance_self hXL.aemeasurable,
      variance_of_integral_eq_zero hXL.aemeasurable (hh.centered ψ0)]
  rw [hXsq]
  have hb : ∀ x, |(ψ0.1 : ℂ → ℝ) x| ≤ A := fun x => by
    show |ψ x| ≤ _
    rw [hψ]; exact hA x
  have hs' : ∀ x, R < ‖x‖ → (ψ0.1 : ℂ → ℝ) x = 0 := fun x hx => by
    show ψ x = 0
    rw [hψ]; exact hs x hx
  exact (le_abs_self _).trans (abs_logCov_le hR hb hb hs' hs')

/-- **Uniform second moments, proper field.** -/
theorem proper_unif (hU : ZBAdmissible U) (hm : Harmonic (points U) m) (hWU : W ≤ U)
    {K' : Set ℂ} (hK' : IsCompact K') (hK'W : K' ⊆ points W) (M : ℝ) :
    ∃ C : ℝ, ∀ {Z K : Fld U → Fld W}, IsZeroBoundaryGFF W Z (gffLaw U m) →
      IndepFun Z K (gffLaw U m) → (∀ T, restrictField W T = Z T + K T) → ∀ φ : Test W,
      (∀ x, |φ x| ≤ M) → (∀ x ∉ K', φ x = 0) →
      MemLp (fun T => K T φ) 2 (gffLaw U m) ∧ ∫ T, K T φ ^ 2 ∂gffLaw U m ≤ C := by
  have hmc := continuousOn_of_harmonic hm
  have hml : LocallyIntegrableOn m (points U) :=
    hmc.locallyIntegrableOn U.isOpen.measurableSet
  have hK'U : K' ⊆ points U := hK'W.trans hWU
  have := isProbabilityMeasure_gffLaw hU hml
  obtain ⟨χ, hχ01, hχ1⟩ := InteractingSLE.Sobolev.exists_cutoff_testOn (D := U) hK' hK'U
  obtain ⟨Cm, hCm⟩ := hK'.exists_bound_of_continuousOn (hmc.mono hK'U)
  refine ⟨greenCov (points U) ((M • χ : Test U)) (M • χ : Test U) +
    (Cm * M * (volume K').toReal) ^ 2, fun {Z K} hZ hind hdec φ hφ hφ0 => ?_⟩
  have hM : 0 ≤ M := (abs_nonneg _).trans (hφ 0)
  set ψ : Test U := testIncl W U φ
  have hψ : ∀ x, ψ x = φ x := fun x => by
    show ((testIncl W U φ : Test U) : ℂ → ℝ) x = _
    rw [coe_testIncl hWU]
  obtain ⟨hXL, hXsq⟩ := proper_sq hU hml ψ
  have hZL : MemLp (fun T => Z T φ) 2 (gffLaw U m) :=
    (hZ.process.gaussian.hasGaussianLaw_eval φ).memLp_two
  have hdec' : ∀ᵐ T ∂(gffLaw U m), T ψ = K T φ + Z T φ := Eventually.of_forall fun T => by
    have := congrArg (fun S : Fld W => S φ) (hdec T)
    rw [restrictField_eq hWU, restrictDist_apply] at this
    rw [this, add_apply, add_comm]
  have hiKZ : IndepFun (fun T => K T φ) (fun T => Z T φ) (gffLaw U m) :=
    (hind.comp (measurable_distOn_apply φ) (measurable_distOn_apply φ)).symm
  obtain ⟨hYL, hY⟩ := integral_sq_le_of_indep hXL hZL (hZ.process.centered φ) hiKZ hdec'
  refine ⟨hYL, hY.trans ?_⟩
  rw [hXsq]
  refine add_le_add ?_ ?_
  · refine N28_3.greenCov_le_of_abs_test_le hU (φ := ψ) (ψ := M • χ)
      (fun z => mul_nonneg hM (hχ01 z).1) fun z => ?_
    show |ψ z| ≤ M * χ z
    rw [hψ]
    by_cases hz : z ∈ K'
    · have h1 : χ z = 1 := hχ1 hz
      rw [h1, mul_one]; exact hφ z
    · rw [hφ0 z hz, abs_zero]
      exact mul_nonneg hM (hχ01 z).1
  · have h1 : ∫ x, m x * ψ x = ∫ x in K', m x * ψ x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hψ, hφ0 x hx, mul_zero]).symm
    have h2 : ‖∫ x in K', m x * ψ x‖ ≤ Cm * M * (volume K').toReal := by
      refine norm_setIntegral_le_of_norm_le_const hK'.measure_lt_top fun x hx => ?_
      rw [norm_mul, hψ]
      exact mul_le_mul (hCm x hx) (hφ x) (norm_nonneg _) ((norm_nonneg _).trans (hCm x hx))
    rw [h1, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2

omit [IsProbabilityMeasure P] in
/-- Uniformly bounded second moments are integrable over a finite family. -/
theorem probe_fin [SFinite P] {X : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {F : Ω × X → ℝ} (hF : Measurable F) {C : ℝ}
    (h : ∀ x, MemLp (fun ω => F (ω, x)) 2 P ∧ ∫ ω, F (ω, x) ^ 2 ∂P ≤ C) :
    ∫⁻ ω, ∫⁻ x, ENNReal.ofReal (F (ω, x) ^ 2) ∂ν ∂P < ⊤ := by
  have hm : Measurable fun q : Ω × X => ENNReal.ofReal (F q ^ 2) :=
    ENNReal.measurable_ofReal.comp (hF.pow_const 2)
  rw [lintegral_lintegral_swap (f := fun ω x => ENNReal.ofReal (F (ω, x) ^ 2)) hm.aemeasurable]
  have h1 : ∀ x, ∫⁻ ω, ENNReal.ofReal (F (ω, x) ^ 2) ∂P ≤ ENNReal.ofReal C := fun x => by
    rw [← ofReal_integral_eq_lintegral_ofReal (h x).1.integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (h x).2
  refine (lintegral_mono h1).trans_lt ?_
  rw [lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

end Moments

end IGBlueprint.Lib.N22_1Weight
