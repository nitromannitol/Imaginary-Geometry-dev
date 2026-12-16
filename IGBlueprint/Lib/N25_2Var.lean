import IGBlueprint.Lib.N25_2Side

/-!
# Node 25.2, (R5): second moments of the bump increments

For `y ∈ B̄(z, 3r)` the test function `φ = ψ_y − ψ_z` (bumps of radius `δ`) has
`|φ| ≤ 3rL/δ`, support in `B̄(z, 3r + 1 + δ)` and mass zero. Hence the increments of the harmonic
part have second moments at most

* `propV`: `2π (3r)² ∫ψ² + (3rCL/δ · π(3r + 1 + δ)²)²` for a proper field with `|m| ≤ C`
  (`proper_var`, through `zeroGFFTestCov_translate_le`);
* `planeV`: `(3rL/δ)² πR² (2πR³ + c)` with `R = |z| + 3r + 1 + δ` for the whole-plane field
  (`plane_var`, through Leo's `abs_logCov_le`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Metric TopologicalSpace
open scoped ENNReal Real

namespace IGBlueprint.Lib.N25_2

open IGBlueprint LQGMetric LQGMetric.GM InteractingSLE.GFF QuantumZipper QuantumZipper.K3

variable {W : Window} {z : ℂ} {r δ : ℝ}

theorem prof_diff_le (hδ : 0 < δ) {L : ℝ}
    (hL : ∀ u v : ℂ, |radProf 1 u - radProf 1 v| ≤ L * ‖u - v‖)
    (hL0 : 0 ≤ L) {y : ℂ} (hy : y ∈ closedBall z (3 * r)) (x : ℂ) :
    |prof δ (x - y) - prof δ (x - z)| ≤ L / δ * (3 * r) := by
  refine (prof_lip hL hδ _ _).trans ?_
  rw [sub_sub_sub_cancel_left, ← dist_eq_norm, dist_comm]
  exact mul_le_mul_of_nonneg_left (mem_closedBall.1 hy) (div_nonneg hL0 hδ.le)

theorem prof_diff_zero (hδ : 0 < δ) {y : ℂ} (hy : y ∈ closedBall z (3 * r)) {x : ℂ}
    (hx : 3 * r + δ < ‖x - z‖) : prof δ (x - y) - prof δ (x - z) = 0 := by
  have h1 : δ ≤ ‖x - y‖ := by
    have h2 : ‖y - z‖ ≤ 3 * r := by rw [← dist_eq_norm]; exact mem_closedBall.1 hy
    have h3 : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := norm_sub_le_norm_sub_add_norm_sub x y z
    linarith
  have h4 : 0 ≤ 3 * r := dist_nonneg.trans (mem_closedBall.1 hy)
  rw [prof_eq_zero hδ h1, prof_eq_zero hδ (by linarith), sub_zero]

variable (hδ : 0 < δ) (hK : ((famK z (3 * r) δ : Compacts ℂ) : Set ℂ) ⊆ (W : Set ℂ))

theorem famT_sub_apply {y : ℂ} (hy : y ∈ closedBall z (3 * r)) (hr : 0 ≤ r) (x : ℂ) :
    ((famT z (3 * r) hδ hK y - famT z (3 * r) hδ hK z : Test W) : ℂ → ℝ) x =
      prof δ (x - y) - prof δ (x - z) := by
  show (famT z (3 * r) hδ hK y : ℂ → ℝ) x - (famT z (3 * r) hδ hK z : ℂ → ℝ) x = _
  rw [famT_apply, famT_apply, cutw_eq_one hy, cutw_eq_one (mem_closedBall_self (by linarith)),
    one_mul, one_mul]

/-! ### The proper side -/

/-- the second moment of a proper field -/
theorem proper_sq {U : Window} (hU : ZBAdmissible U) {m : ℂ → ℝ}
    (hml : LocallyIntegrableOn m (points U)) (ψ : Test U) :
    MemLp (fun T : Fld U => T ψ) 2 (gffLaw U m) ∧
      ∫ T, (T ψ) ^ 2 ∂(gffLaw U m) = zeroGFFTestCov U ψ ψ + (∫ x, m x * ψ x) ^ 2 := by
  haveI := isProbabilityMeasure_gffLaw hU hml
  have hA := isZeroBoundaryGFF_gffLaw hU hml
  set a := ∫ x, m x * ψ x
  have hXL : MemLp (fun T : Fld U => (T - regular U m) ψ) 2 (gffLaw U m) :=
    (hA.process.gaussian.hasGaussianLaw_eval ψ).memLp_two
  have hX0 : ∫ T, (T - regular U m) ψ ∂(gffLaw U m) = 0 := hA.process.centered ψ
  have hXsq : ∫ T, ((T - regular U m) ψ) ^ 2 ∂(gffLaw U m) = zeroGFFTestCov U ψ ψ := by
    rw [← hA.process.covariance_eq ψ ψ, covariance_self hXL.aemeasurable,
      variance_of_integral_eq_zero hXL.aemeasurable hX0]
  have e : ∀ T : Fld U, T ψ = (T - regular U m) ψ + a := by
    intro T
    show T ψ = T ψ - regular U m ψ + a
    rw [regular_apply hml]; ring
  have e1 : (fun T : Fld U => T ψ) = fun T => (T - regular U m) ψ + a := funext e
  have e2 : (fun T : Fld U => (T ψ) ^ 2) = fun T => ((T - regular U m) ψ + a) ^ 2 :=
    funext fun T => by rw [e T]
  rw [e1, e2]
  refine ⟨hXL.add (memLp_const a), ?_⟩
  have i1 := hXL.integrable_sq
  have i2 : Integrable (fun T : Fld U => 2 * a * (T - regular U m) ψ) (gffLaw U m) :=
    (hXL.integrable one_le_two).const_mul _
  have ex : (fun T : Fld U => ((T - regular U m) ψ + a) ^ 2) =
      fun T => ((T - regular U m) ψ) ^ 2 + 2 * a * (T - regular U m) ψ + a ^ 2 := by
    funext T; ring
  rw [show (fun T : Fld U => ((T - regular U m) ψ + a) ^ 2) = _ from ex]
  have f1 : ∫ T, (((T - regular U m) ψ) ^ 2 + 2 * a * (T - regular U m) ψ + a ^ 2) ∂(gffLaw U m)
      = ∫ T, (((T - regular U m) ψ) ^ 2 + 2 * a * (T - regular U m) ψ) ∂(gffLaw U m) +
        ∫ _T, a ^ 2 ∂(gffLaw U m) := integral_add (i1.add i2) (integrable_const _)
  have f2 : ∫ T, (((T - regular U m) ψ) ^ 2 + 2 * a * (T - regular U m) ψ) ∂(gffLaw U m)
      = ∫ T, ((T - regular U m) ψ) ^ 2 ∂(gffLaw U m) +
        ∫ T, 2 * a * (T - regular U m) ψ ∂(gffLaw U m) := integral_add i1 i2
  rw [f1, f2, integral_const_mul, hX0, hXsq, integral_const]
  simp

/-- the proper variance bound -/
def propV (r δ L C J : ℝ) : ℝ :=
  2 * π * (3 * r) ^ 2 * (δ ^ 2 * J) + (C * (L / δ * (3 * r)) * ((3 * r + 1 + δ) ^ 2 * π)) ^ 2

/-- **Proper side increments.** -/
theorem proper_var {U : Window} (hU : ZBAdmissible U) {m : ℂ → ℝ}
    (hm : Harmonic (points U) m) {C : ℝ} (hC : ∀ w ∈ points U, |m w| ≤ C) (hWU : W ≤ U)
    {L : ℝ} (hL : ∀ u v : ℂ, |radProf 1 u - radProf 1 v| ≤ L * ‖u - v‖) (hL0 : 0 ≤ L)
    (hr : 0 ≤ r) {Z K : Fld U → Fld W} (hZ : IsZeroBoundaryGFF W Z (gffLaw U m))
    (hind : IndepFun Z K (gffLaw U m)) (hdec : ∀ T, restrictField W T = Z T + K T)
    {y : ℂ} (hy : y ∈ closedBall z (3 * r)) :
    MemLp (fun T => K T (famT z (3 * r) hδ hK y) - K T (famT z (3 * r) hδ hK z)) 2
        (gffLaw U m) ∧
      ∫ T, (K T (famT z (3 * r) hδ hK y) - K T (famT z (3 * r) hδ hK z)) ^ 2 ∂(gffLaw U m) ≤
        propV r δ L C (∫ x, prof 1 x ^ 2) := by
  have hml : LocallyIntegrableOn m (points U) :=
    (continuousOn_of_harmonic hm).locallyIntegrableOn U.isOpen.measurableSet
  haveI := isProbabilityMeasure_gffLaw hU hml
  set φ : Test W := famT z (3 * r) hδ hK y - famT z (3 * r) hδ hK z
  set ψ : Test U := InteractingSLE.GFF.testIncl W U φ
  have hψ : ∀ x, ψ x = prof δ (x - y) - prof δ (x - z) := fun x => by
    show ((InteractingSLE.GFF.testIncl W U φ : Test U) : ℂ → ℝ) x = _
    rw [InteractingSLE.GFF.coe_testIncl hWU]
    exact famT_sub_apply hδ hK hy hr x
  have e : ∀ T, K T (famT z (3 * r) hδ hK y) - K T (famT z (3 * r) hδ hK z) = K T φ :=
    fun T => (map_sub (K T) _ _).symm
  simp_rw [e]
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
  -- the Dirichlet term
  have h1 : zeroGFFTestCov U ψ ψ ≤ 2 * π * (3 * r) ^ 2 * (δ ^ 2 * ∫ x, prof 1 x ^ 2) := by
    refine (zeroGFFTestCov_translate_le hU (continuous_prof δ) (hasCompactSupport_prof hδ)
      y z ψ hψ).trans ?_
    rw [integral_prof_sq hδ.le]
    have hyz : ‖y - z‖ ≤ 3 * r := by rw [← dist_eq_norm]; exact mem_closedBall.1 hy
    have hJ : 0 ≤ ∫ x, prof 1 x ^ 2 := integral_nonneg fun x => sq_nonneg _
    gcongr
  -- the mean term
  have hρ : 0 ≤ 3 * r + 1 + δ := by linarith
  have h2 : |∫ x, m x * ψ x| ≤ C * (L / δ * (3 * r)) * ((3 * r + 1 + δ) ^ 2 * π) := by
    have hbound : ∀ x, ‖m x * ψ x‖ ≤
        (closedBall z (3 * r + 1 + δ)).indicator (fun _ => C * (L / δ * (3 * r))) x := by
      intro x
      by_cases hx : x ∈ closedBall z (3 * r + 1 + δ)
      · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_mul, hψ]
        have hxU : x ∈ points U := hWU (hK hx)
        exact mul_le_mul (hC x hxU) (prof_diff_le hδ hL hL0 hy x) (abs_nonneg _)
          ((abs_nonneg _).trans (hC x hxU))
      · rw [indicator_of_notMem hx, hψ, prof_diff_zero hδ hy, mul_zero, norm_zero]
        rw [mem_closedBall, dist_eq_norm, not_le] at hx
        linarith
    have := norm_integral_le_of_norm_le
      ((integrable_indicator_iff measurableSet_closedBall).2
        (integrableOn_const (measure_closedBall_lt_top (μ := volume)).ne))
      (Eventually.of_forall hbound)
    rw [integral_indicator_const _ measurableSet_closedBall, Real.norm_eq_abs] at this
    refine this.trans (le_of_eq ?_)
    rw [smul_eq_mul, measureReal_def, Complex.volume_closedBall, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hρ]
    simp [mul_comm]
  have h3 : (∫ x, m x * ψ x) ^ 2 ≤ (C * (L / δ * (3 * r)) * ((3 * r + 1 + δ) ^ 2 * π)) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  unfold propV
  linarith

/-! ### The plane side -/

/-- the plane variance bound -/
def planeV (z : ℂ) (r δ L : ℝ) : ℝ :=
  (L / δ * (3 * r)) * (L / δ * (3 * r)) * (π * (‖z‖ + 3 * r + 1 + δ) ^ 2) *
    (2 * (‖z‖ + 3 * r + 1 + δ) * (π * (‖z‖ + 3 * r + 1 + δ) ^ 2) + logBallConst)

/-- **Plane side increments.** -/
theorem plane_var {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → Fld ⊤} (hh : IsWholePlaneGFF h P) {Z K : Ω → Fld W}
    (hZ : IsZeroBoundaryGFF W Z P) (hind : IndepFun Z K P)
    (hdec : ∀ ω, restrictDist W (h ω) = Z ω + K ω)
    {L : ℝ} (hL : ∀ u v : ℂ, |radProf 1 u - radProf 1 v| ≤ L * ‖u - v‖) (hL0 : 0 ≤ L)
    (hr : 0 ≤ r) {y : ℂ} (hy : y ∈ closedBall z (3 * r)) :
    MemLp (fun ω => K ω (famT z (3 * r) hδ hK y) - K ω (famT z (3 * r) hδ hK z)) 2 P ∧
      ∫ ω, (K ω (famT z (3 * r) hδ hK y) - K ω (famT z (3 * r) hδ hK z)) ^ 2 ∂P ≤
        planeV z r δ L := by
  set φ : Test W := famT z (3 * r) hδ hK y - famT z (3 * r) hδ hK z
  set ψ : TestC := InteractingSLE.GFF.testIncl W ⊤ φ
  have hψ : ∀ x, ψ x = prof δ (x - y) - prof δ (x - z) := fun x => by
    show ((InteractingSLE.GFF.testIncl W ⊤ φ : Test ⊤) : ℂ → ℝ) x = _
    rw [InteractingSLE.GFF.coe_testIncl le_top]
    exact famT_sub_apply hδ hK hy hr x
  have hmass : ∫ x, ψ x = 0 := by
    simp_rw [hψ]
    rw [integral_sub ((integrable_prof hδ).comp_sub_right y) ((integrable_prof hδ).comp_sub_right z),
      integral_sub_right_eq_self (fun x => prof δ x) y,
      integral_sub_right_eq_self (fun x => prof δ x) z, sub_self]
  set ψ0 : TestC0 := ⟨ψ, hmass⟩
  have e : ∀ ω, K ω (famT z (3 * r) hδ hK y) - K ω (famT z (3 * r) hδ hK z) = K ω φ :=
    fun ω => (map_sub (K ω) _ _).symm
  simp_rw [e]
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
  set R := ‖z‖ + 3 * r + 1 + δ
  have hR : 0 ≤ R := by positivity
  have hb : ∀ x, |(ψ0.1 : ℂ → ℝ) x| ≤ L / δ * (3 * r) := fun x => by
    show |ψ x| ≤ _
    rw [hψ]; exact prof_diff_le hδ hL hL0 hy x
  have hs : ∀ x, R < ‖x‖ → (ψ0.1 : ℂ → ℝ) x = 0 := fun x hx => by
    show ψ x = 0
    rw [hψ]
    apply prof_diff_zero hδ hy
    have := norm_sub_norm_le x z
    linarith
  exact (le_abs_self _).trans (abs_logCov_le hR hb hb hs hs)

end IGBlueprint.Lib.N25_2
