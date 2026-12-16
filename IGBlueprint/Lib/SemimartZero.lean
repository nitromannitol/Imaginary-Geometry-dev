import IGBlueprint.Lib.SemimartGen

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal

namespace IGBlueprint.Lib.Semimart

/-! # Zero occupation at a level with vanishing bracket

For a coordinate `Y = Xⁱ` of an `ItoData` process whose bracket density satisfies
`aⁱⁱ ≤ C |Y|`, Itô's formula for `ε φ(Y/ε)` (with `φ(y) = y` near `0`, `φ' = 0` off `[-2, 2]`)
gives, as `ε → 0`,
`E ∫₀ᵗ 1_{Y = 0} bⁱ du = 0` (`ItoData.integral_occupation_eq_zero`).
The bracket term `ε⁻¹ φ''(Y/ε) aⁱⁱ` is bounded by `C sup|φ''|` and vanishes pointwise, the
drift term `φ'(Y/ε) bⁱ` tends to `1_{Y=0} bⁱ`, and `ε φ(Y/ε) = O(ε)`. With `bⁱ ≥ 0` on
`{Y = 0}` this is zero occupation (`ItoData.ae_occupation_eq_zero`): the printed step
"Tanaka and the strictly positive drift at zero give zero occupation there". -/

/-! ### The cut-off identity -/

/-- A smooth bump on `ℝ`, one on `[-1, 1]` and zero off `(-2, 2)`. -/
def zχ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- `φ(y) = y χ(y)`. -/
def zφ (y : ℝ) : ℝ := y * zχ y

theorem contDiff_zφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) zφ :=
  contDiff_id.mul zχ.contDiff

theorem contDiff_deriv_zφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv zφ) :=
  (contDiff_infty_iff_deriv.1 contDiff_zφ).2

theorem differentiable_zφ : Differentiable ℝ zφ :=
  (contDiff_infty_iff_deriv.1 contDiff_zφ).1

theorem differentiable_deriv_zφ : Differentiable ℝ (deriv zφ) :=
  (contDiff_infty_iff_deriv.1 contDiff_deriv_zφ).1

theorem differentiable_deriv2_zφ : Differentiable ℝ (deriv (deriv zφ)) :=
  (contDiff_infty_iff_deriv.1 (contDiff_infty_iff_deriv.1 contDiff_deriv_zφ).2).1

theorem hasCompactSupport_zφ : HasCompactSupport zφ := by
  have : HasCompactSupport (id * ⇑zχ) := zχ.hasCompactSupport.mul_left
  exact this

theorem zφ_near {y : ℝ} (hy : |y| < 1) : zφ =ᶠ[𝓝 y] id := by
  have hmem : y ∈ Metric.ball (0 : ℝ) zχ.rIn := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; exact hy
  filter_upwards [zχ.eventuallyEq_one_of_mem_ball hmem] with z hz
  simp only [zφ, hz, Pi.one_apply, mul_one, id]

theorem zφ_far {y : ℝ} (hy : 2 < |y|) : zφ =ᶠ[𝓝 y] fun _ => 0 := by
  filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hy] with z hz
  have : zχ z = 0 := zχ.zero_of_le_dist (by
    rw [dist_zero_right, Real.norm_eq_abs]; exact (le_of_lt hz : (2 : ℝ) ≤ |z|))
  simp only [zφ, this, mul_zero]

theorem deriv_zφ_near {y : ℝ} (hy : |y| < 1) : deriv zφ y = 1 := by
  rw [(zφ_near hy).deriv_eq]; simp

theorem deriv2_zφ_near {y : ℝ} (hy : |y| < 1) : deriv (deriv zφ) y = 0 := by
  have h1 : deriv zφ =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
    filter_upwards [(zφ_near hy).deriv] with z hz
    rw [hz]; simp
  rw [h1.deriv_eq]; simp

theorem deriv_zφ_far {y : ℝ} (hy : 2 < |y|) : deriv zφ y = 0 := by
  rw [(zφ_far hy).deriv_eq]; simp

theorem deriv2_zφ_far {y : ℝ} (hy : 2 < |y|) : deriv (deriv zφ) y = 0 := by
  have h1 : deriv zφ =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
    filter_upwards [(zφ_far hy).deriv] with z hz
    rw [hz]; simp
  rw [h1.deriv_eq]; simp

theorem exists_bound_zφ : ∃ B, ∀ y, |zφ y| ≤ B := by
  obtain ⟨B, hB⟩ := hasCompactSupport_zφ.exists_bound_of_continuous contDiff_zφ.continuous
  exact ⟨B, fun y => by rw [← Real.norm_eq_abs]; exact hB y⟩

theorem exists_bound_deriv_zφ : ∃ B, ∀ y, |deriv zφ y| ≤ B := by
  obtain ⟨B, hB⟩ := hasCompactSupport_zφ.deriv.exists_bound_of_continuous
    contDiff_deriv_zφ.continuous
  exact ⟨B, fun y => by rw [← Real.norm_eq_abs]; exact hB y⟩

theorem exists_bound_deriv2_zφ : ∃ B, ∀ y, |deriv (deriv zφ) y| ≤ B := by
  obtain ⟨B, hB⟩ := hasCompactSupport_zφ.deriv.deriv.exists_bound_of_continuous
    differentiable_deriv2_zφ.continuous
  exact ⟨B, fun y => by rw [← Real.norm_eq_abs]; exact hB y⟩

/-- Derivative of `c f(d y)`. -/
theorem deriv_scale {f : ℝ → ℝ} (hf : Differentiable ℝ f) (c d : ℝ) :
    deriv (fun y => c * f (d * y)) = fun y => (c * d) * deriv f (d * y) := by
  funext y
  have h1 : HasDerivAt (fun y => d * y) d y := by
    simpa using (hasDerivAt_id y).const_mul d
  have := ((hf (d * y)).hasDerivAt.comp y h1).const_mul c
  exact this.deriv.trans (by ring)

/-! ### The test functions -/

/-- `ε_n = 1/(n+1)`. -/
def zEps (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem zEps_pos (n : ℕ) : 0 < zEps n := by unfold zEps; positivity

theorem zEps_inv (n : ℕ) : (zEps n)⁻¹ = (n : ℝ) + 1 := by unfold zEps; simp

/-- The one-dimensional profile `g_n(y) = ε_n φ(y / ε_n)`. -/
def zg (n : ℕ) (y : ℝ) : ℝ := zEps n * zφ ((zEps n)⁻¹ * y)

theorem deriv_zg (n : ℕ) : deriv (zg n) = fun y => deriv zφ ((zEps n)⁻¹ * y) := by
  have := deriv_scale differentiable_zφ (zEps n) (zEps n)⁻¹
  unfold zg; rw [this]
  funext y; rw [mul_inv_cancel₀ (zEps_pos n).ne', one_mul]

theorem deriv2_zg (n : ℕ) :
    deriv (deriv (zg n)) = fun y => (zEps n)⁻¹ * deriv (deriv zφ) ((zEps n)⁻¹ * y) := by
  rw [deriv_zg]
  have := deriv_scale differentiable_deriv_zφ 1 (zEps n)⁻¹
  simp only [one_mul] at this
  rw [this]

theorem differentiable_zg (n : ℕ) : Differentiable ℝ (zg n) := by
  unfold zg
  exact (differentiable_const _).mul (differentiable_zφ.comp ((differentiable_const _).mul
    differentiable_id))

theorem differentiable_deriv_zg (n : ℕ) : Differentiable ℝ (deriv (zg n)) := by
  rw [deriv_zg]
  exact differentiable_deriv_zφ.comp ((differentiable_const _).mul differentiable_id)

theorem contDiff_zg (n : ℕ) : ContDiff ℝ 3 (zg n) := by
  unfold zg
  have h3 : ContDiff ℝ 3 zφ := by simpa using contDiff_infty.1 contDiff_zφ 3
  exact contDiff_const.mul (h3.comp (contDiff_const.mul contDiff_id))

/-- The occupation integrand at stage `n`. -/
def zInt (n : ℕ) (y β α : ℝ) : ℝ :=
  deriv zφ ((zEps n)⁻¹ * y) * β + (1 / 2) * ((zEps n)⁻¹ * deriv (deriv zφ) ((zEps n)⁻¹ * y)) * α

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem itoGen_zg (n : ℕ) (i : ι) (x β : ι → ℝ) (α : ι → ι → ℝ) :
    itoGen (fun y => zg n (y i)) x β α = zInt n (x i) (β i) (α i i) := by
  rw [itoGen_coord (differentiable_zg n) (differentiable_deriv_zg n), deriv2_zg, deriv_zg]
  rfl

theorem abs_zInt_le {B1 B2 C : ℝ} (hB1 : ∀ y, |deriv zφ y| ≤ B1)
    (hB2 : ∀ y, |deriv (deriv zφ) y| ≤ B2) (n : ℕ) {y β α K : ℝ} (hβ : |β| ≤ K)
    (hα0 : 0 ≤ α) (hα : α ≤ C * |y|) : |zInt n y β α| ≤ B1 * K + B2 * |C| := by
  have hε := zEps_pos n
  have hB2' : 0 ≤ B2 := (abs_nonneg _).trans (hB2 0)
  unfold zInt
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul (hB1 _) hβ (abs_nonneg _) ((abs_nonneg _).trans (hB1 0))
  · by_cases hy : 2 < |(zEps n)⁻¹ * y|
    · rw [deriv2_zφ_far hy]; simp [mul_nonneg hB2' (abs_nonneg C)]
    · push Not at hy
      have hyε : |y| ≤ 2 * zEps n := by
        rw [abs_mul, abs_of_pos (inv_pos.2 hε)] at hy
        rwa [inv_mul_le_iff₀ hε, mul_comm] at hy
      have hα' : α ≤ |C| * (2 * zEps n) :=
        hα.trans (mul_le_mul (le_abs_self C) hyε (abs_nonneg y) (abs_nonneg C))
      rw [abs_mul, abs_mul, abs_of_nonneg hα0, abs_mul, abs_of_pos (inv_pos.2 hε),
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      calc 1 / 2 * ((zEps n)⁻¹ * |deriv (deriv zφ) ((zEps n)⁻¹ * y)|) * α
          ≤ 1 / 2 * ((zEps n)⁻¹ * B2) * (|C| * (2 * zEps n)) := by
            gcongr
            · exact hB2 _
        _ = B2 * |C| := by field_simp

theorem tendsto_zInt (y β α : ℝ) :
    Tendsto (fun n => zInt n y β α) atTop (𝓝 (if y = 0 then β else 0)) := by
  by_cases hy : y = 0
  · subst hy
    simp only [mul_zero, if_true]
    have : ∀ n, zInt n 0 β α = β := fun n => by
      unfold zInt
      rw [mul_zero, deriv_zφ_near (by simp), deriv2_zφ_near (by simp)]; ring
    simp only [this]
    exact tendsto_const_nhds
  · rw [if_neg hy]
    have hlim : Tendsto (fun n : ℕ => |(zEps n)⁻¹ * y|) atTop atTop := by
      simp only [zEps_inv, abs_mul]
      refine Tendsto.atTop_mul_const (abs_pos.2 hy) ?_
      refine tendsto_atTop_mono (fun n => le_abs_self _) ?_
      exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hlim.eventually_gt_atTop 2] with n hn
    unfold zInt
    rw [deriv_zφ_far hn, deriv2_zφ_far hn]; ring

/-! ### Zero occupation -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ}

namespace ItoData

variable {X : ℝ≥0 → Ω → ι → ℝ} {M : ι → ℝ≥0 → Ω → ℝ} {b : ι → ℝ → Ω → ℝ}
  {a : ι → ι → ℝ → Ω → ℝ} {K : ℝ} (h : ItoData P 𝓕 X M b a K)
include h

/-- The occupation integral `∫₀ᵗ 1_{Xⁱ = 0} bⁱ du`. -/
def occ (X : ℝ≥0 → Ω → ι → ℝ) (b : ι → ℝ → Ω → ℝ) (i : ι) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ u in (0 : ℝ)..t, if X u.toNNReal ω i = 0 then b i u ω else 0

theorem genInt_zg (n : ℕ) (i : ι) (t : ℝ≥0) (ω : Ω) :
    genInt (fun y => zg n (y i)) X b a 0 t ω =
      ∫ u in (0 : ℝ)..t, zInt n (X u.toNNReal ω i) (b i u ω) (a i i u ω) := by
  unfold genInt
  simp only [NNReal.coe_zero, itoGen_zg]

theorem tendsto_genInt_zg {i : ι} {C : ℝ} {t : ℝ≥0}
    (ha : ∀ u ∈ Icc (0 : ℝ) t, ∀ ω, a i i u ω ≤ C * |X u.toNNReal ω i|) (ω : Ω) :
    Tendsto (fun n => genInt (fun y => zg n (y i)) X b a 0 t ω) atTop
      (𝓝 (occ X b i t ω)) := by
  obtain ⟨B1, hB1⟩ := exists_bound_deriv_zφ
  obtain ⟨B2, hB2⟩ := exists_bound_deriv2_zφ
  simp only [h.genInt_zg]
  unfold occ
  have hXc : Continuous fun u : ℝ => X u.toNNReal ω i :=
    (continuous_apply i).comp (h.continuous_X_real ω)
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => B1 * K + B2 * |C|) (.of_forall fun n => ?_) (.of_forall fun n => ?_)
    intervalIntegrable_const ?_
  · refine (Measurable.aestronglyMeasurable ?_)
    unfold zInt
    refine ((contDiff_deriv_zφ.continuous.comp (continuous_const.mul hXc)).measurable.mul
      (h.b_meas i ω)).add (Measurable.mul ?_ (h.a_meas i i ω))
    exact measurable_const.mul (measurable_const.mul
      (differentiable_deriv2_zφ.continuous.comp (continuous_const.mul hXc)).measurable)
  · refine .of_forall fun u hu => ?_
    rw [uIoc_of_le (NNReal.coe_nonneg t)] at hu
    rw [Real.norm_eq_abs]
    exact abs_zInt_le hB1 hB2 n (h.b_bdd i u ω) (h.a_nonneg i u ω)
      (ha u ⟨hu.1.le, hu.2⟩ ω)
  · exact .of_forall fun u _ => tendsto_zInt _ _ _

theorem abs_genInt_zg_le {i : ι} {C : ℝ} {t : ℝ≥0}
    (ha : ∀ u ∈ Icc (0 : ℝ) t, ∀ ω, a i i u ω ≤ C * |X u.toNNReal ω i|) {B1 B2 : ℝ}
    (hB1 : ∀ y, |deriv zφ y| ≤ B1) (hB2 : ∀ y, |deriv (deriv zφ) y| ≤ B2) (n : ℕ) (ω : Ω) :
    |genInt (fun y => zg n (y i)) X b a 0 t ω| ≤ (B1 * K + B2 * |C|) * t := by
  rw [h.genInt_zg]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (t : ℝ))
    (C := B1 * K + B2 * |C|)
    (f := fun u => zInt n (X u.toNNReal ω i) (b i u ω) (a i i u ω)) (fun u hu => by
      rw [uIoc_of_le (NNReal.coe_nonneg t)] at hu
      rw [Real.norm_eq_abs]
      exact abs_zInt_le hB1 hB2 n (h.b_bdd i u ω) (h.a_nonneg i u ω) (ha u ⟨hu.1.le, hu.2⟩ ω))
  rwa [Real.norm_eq_abs, sub_zero, abs_of_nonneg (NNReal.coe_nonneg t)] at this

theorem measurable_occ {i : ι} {C : ℝ} {t : ℝ≥0}
    (ha : ∀ u ∈ Icc (0 : ℝ) t, ∀ ω, a i i u ω ≤ C * |X u.toNNReal ω i|) :
    Measurable (occ X b i t) :=
  measurable_of_tendsto_metrizable
    (fun n => h.measurable_genInt (contDiff_zg n |>.comp (contDiff_apply ℝ ℝ i))
      (bot_le : (0 : ℝ≥0) ≤ t))
    (tendsto_pi_nhds.2 fun ω => h.tendsto_genInt_zg ha ω)

/-- **Zero occupation, in mean.** If `aⁱⁱ ≤ C |Xⁱ|` on `[0, t]`, then
`E ∫₀ᵗ 1_{Xⁱ = 0} bⁱ du = 0`. -/
theorem integral_occ_eq_zero {i : ι} {C : ℝ} {t : ℝ≥0}
    (ha : ∀ u ∈ Icc (0 : ℝ) t, ∀ ω, a i i u ω ≤ C * |X u.toNNReal ω i|) :
    ∫ ω, occ X b i t ω ∂P = 0 := by
  obtain ⟨B0, hB0⟩ := exists_bound_zφ
  obtain ⟨B1, hB1⟩ := exists_bound_deriv_zφ
  obtain ⟨B2, hB2⟩ := exists_bound_deriv2_zφ
  set F : ℕ → (ι → ℝ) → ℝ := fun n y => zg n (y i) with hF
  have hFc : ∀ n, ContDiff ℝ 3 (F n) := fun n => (contDiff_zg n).comp (contDiff_apply ℝ ℝ i)
  have hFb : ∀ n x, |F n x| ≤ zEps n * B0 := fun n x => by
    simp only [hF, zg, abs_mul, abs_of_pos (zEps_pos n)]
    exact mul_le_mul_of_nonneg_left (hB0 _) (zEps_pos n).le
  -- the expectation of the generator integral is the expectation of the increment
  have hIto : ∀ n, ∫ ω, genInt (F n) X b a 0 t ω ∂P =
      ∫ ω, (F n (X t ω) - F n (X 0 ω)) ∂P := by
    intro n
    have key := h.integral_mul_ito_eq_zero_smooth (hFc n) (bot_le : (0 : ℝ≥0) ≤ t)
      (ξ := fun _ => (1 : ℝ)) stronglyMeasurable_const (fun _ => by simp)
    simp only [one_mul] at key
    have hi1 : Integrable (fun ω => F n (X t ω) - F n (X 0 ω)) P :=
      integrable_of_abs_le (((hFc n).continuous.measurable.comp (h.measurable_X t)).sub
        ((hFc n).continuous.measurable.comp (h.measurable_X 0)))
        (fun ω => (abs_sub _ _).trans (add_le_add (hFb n _) (hFb n _)))
    have hi2 : Integrable (genInt (F n) X b a 0 t) P :=
      integrable_of_abs_le (h.measurable_genInt (hFc n) (bot_le : (0 : ℝ≥0) ≤ t))
        (fun ω => h.abs_genInt_zg_le ha hB1 hB2 n ω)
    have : ∫ ω, (F n (X t ω) - F n (X 0 ω) - genInt (F n) X b a 0 t ω) ∂P = 0 := by
      simpa [genInt] using key
    rw [integral_sub hi1 hi2, sub_eq_zero] at this
    exact this.symm
  -- the increments vanish
  have hlim0 : Tendsto (fun n => ∫ ω, genInt (F n) X b a 0 t ω ∂P) atTop (𝓝 0) := by
    simp only [hIto]
    have hε : Tendsto (fun n => 2 * (zEps n * B0)) atTop (𝓝 0) := by
      have : Tendsto zEps atTop (𝓝 0) := by
        unfold zEps; exact tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (this.mul_const B0).const_mul 2
    refine squeeze_zero_norm (fun n => ?_) hε
    refine (norm_integral_le_of_norm_le_const (C := 2 * (zEps n * B0))
      (.of_forall fun ω => ?_)).trans (by simp)
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by linarith [hFb n (X t ω), hFb n (X 0 ω)])
  -- dominated convergence in ω
  have hlim : Tendsto (fun n => ∫ ω, genInt (F n) X b a 0 t ω ∂P) atTop
      (𝓝 (∫ ω, occ X b i t ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (B1 * K + B2 * |C|) * t)
      (fun n => (h.measurable_genInt (hFc n) (bot_le : (0 : ℝ≥0) ≤ t)).aestronglyMeasurable)
      (integrable_const _) (fun n => .of_forall fun ω => ?_)
      (.of_forall fun ω => h.tendsto_genInt_zg ha ω)
    rw [Real.norm_eq_abs]
    exact h.abs_genInt_zg_le ha hB1 hB2 n ω
  exact tendsto_nhds_unique hlim hlim0

/-- **Zero occupation.** If `aⁱⁱ ≤ C |Xⁱ|` on `[0, t]` and `bⁱ ≥ 0` whenever `Xⁱ = 0`, then
almost surely `∫₀ᵗ 1_{Xⁱ = 0} bⁱ du = 0`. -/
theorem ae_occ_eq_zero {i : ι} {C : ℝ} {t : ℝ≥0}
    (ha : ∀ u ∈ Icc (0 : ℝ) t, ∀ ω, a i i u ω ≤ C * |X u.toNNReal ω i|)
    (hb : ∀ u ∈ Icc (0 : ℝ) t, ∀ ω, X u.toNNReal ω i = 0 → 0 ≤ b i u ω) :
    ∀ᵐ ω ∂P, occ X b i t ω = 0 := by
  have hnn : ∀ ω, 0 ≤ occ X b i t ω := fun ω => by
    unfold occ
    refine intervalIntegral.integral_nonneg (NNReal.coe_nonneg t) fun u hu => ?_
    split_ifs with h0
    · exact hb u hu ω h0
    · exact le_rfl
  have hint : Integrable (occ X b i t) P := by
    refine integrable_of_abs_le (h.measurable_occ ha) (B := K * t) fun ω => ?_
    unfold occ
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (t : ℝ))
      (C := K) (f := fun u => if X u.toNNReal ω i = 0 then b i u ω else 0) (fun u _ => by
        rw [Real.norm_eq_abs]
        split_ifs
        · exact h.b_bdd i u ω
        · simpa using h.K_nonneg)
    rwa [Real.norm_eq_abs, sub_zero, abs_of_nonneg (NNReal.coe_nonneg t)] at this
  exact (integral_eq_zero_iff_of_nonneg (fun ω => hnn ω) hint).1 (h.integral_occ_eq_zero ha)

end ItoData

end IGBlueprint.Lib.Semimart
