import IGBlueprint.Lib.ExtZhanSuper

/-! # Monomials of the positions, and the two-point supermartingale lemma -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open QuantumZipper (IsForwardSol fwdMap drive)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtZhan

variable {ι : Type} [Fintype ι] {κ : ℝ}

/-- Computation of the generator from the first derivative on an open set. -/
theorem gen_of {F : (ι → ℝ) → ℝ} {U : Set (ι → ℝ)} (hU : IsOpen U) (hF : ContDiffOn ℝ 3 F U)
    {A : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ} (h1 : ∀ y ∈ U, HasFDerivAt F (A y) y) {y : ι → ℝ} (hy : y ∈ U)
    {A2 : (ι → ℝ) →L[ℝ] ℝ} (h2 : HasFDerivAt (fun z => A z fun _ => 1) A2 y) :
    gen κ F y = A y (fun i => 2 / y i) + κ / 2 * A2 (fun _ => 1) := by
  have hd : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) y) y :=
    (((hF.contDiffAt (hU.mem_nhds hy)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt
  have ha : HasFDerivAt (fun z => fderiv ℝ F z fun _ => 1)
      ((fderiv ℝ (fderiv ℝ F) y).flip fun _ => 1) y := by
    simpa using hd.clm_apply (hasFDerivAt_const (fun _ : ι => (1 : ℝ)) y)
  have hb := (ha.congr_of_eventuallyEq (f₁ := fun z => A z fun _ => 1) (by
    filter_upwards [hU.mem_nhds hy] with z hz
    rw [(h1 z hz).fderiv])).unique h2
  have hc := congrArg (fun T => T fun _ => 1) hb
  simp only [ContinuousLinearMap.flip_apply] at hc
  rw [gen, (h1 y hy).fderiv, hc]

/-- The monomial `∏ y_i ^ r_i`. -/
def mono (r : ι → ℝ) (y : ι → ℝ) : ℝ := Real.exp (∑ i, r i * Real.log (y i))

theorem mono_pos (r y : ι → ℝ) : 0 < mono r y := Real.exp_pos _

theorem contDiffOn_mono (r : ι → ℝ) {n : ℕ∞} : ContDiffOn ℝ n (mono r) {y | ∀ i, 0 < y i} := by
  unfold mono
  refine Real.contDiff_exp.comp_contDiffOn (ContDiffOn.sum fun i _ => contDiffOn_const.mul ?_)
  exact (contDiff_apply ℝ ℝ i).contDiffOn.log fun y hy => (hy i).ne'

/-- The derivative of the logarithm of a monomial. -/
def lgr (r y : ι → ℝ) : (ι → ℝ) →L[ℝ] ℝ :=
  ∑ i, (r i / y i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i

theorem lgr_apply (r y v : ι → ℝ) : lgr r y v = ∑ i, r i / y i * v i := by
  simp [lgr]

theorem hasFDerivAt_mono (r : ι → ℝ) {y : ι → ℝ} (hy : ∀ i, 0 < y i) :
    HasFDerivAt (mono r) (mono r y • lgr r y) y := by
  refine HasFDerivAt.exp ?_
  unfold lgr
  refine HasFDerivAt.fun_sum fun i _ => ?_
  have h1 := ((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : ι => ℝ) i y).log (hy i).ne').const_mul (r i)
  refine h1.congr_fderiv ?_
  rw [smul_smul, div_eq_mul_inv]

theorem gen_mono (r : ι → ℝ) {y : ι → ℝ} (hy : ∀ i, 0 < y i) :
    gen κ (mono r) y = mono r y * ((2 - κ / 2) * ∑ i, r i / y i ^ 2 +
      κ / 2 * (∑ i, r i / y i) ^ 2) := by
  have hs : HasFDerivAt (fun z : ι → ℝ => ∑ i, r i / z i)
      (∑ i, (-(r i / y i ^ 2)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i) y := by
    refine HasFDerivAt.fun_sum fun i _ => ?_
    have h1 := ((hasDerivAt_inv (hy i).ne').const_mul (r i)).comp_hasFDerivAt y
      (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : ι => ℝ) i y)
    refine (h1.congr_fderiv (g' := (-(r i / y i ^ 2)) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i) ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun z => by simp [div_eq_mul_inv])
    congr 1
    rw [div_eq_mul_inv]; ring
  have h2 : HasFDerivAt (fun z => (mono r z • lgr r z) fun _ => 1)
      (mono r y • (∑ i, (-(r i / y i ^ 2)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i) +
        (∑ i, r i / y i) • (mono r y • lgr r y)) y := by
    have := (hasFDerivAt_mono r hy).mul hs
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    simp [lgr_apply]
  rw [gen_of isOpen_pos (contDiffOn_mono r (n := 3)) (fun z hz => hasFDerivAt_mono r hz) hy h2]
  simp only [add_apply, smul_apply, lgr_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    mul_one]
  have e1 : ∑ i, r i / y i * (2 / y i) = 2 * ∑ i, r i / y i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by have := (hy i).ne'; field_simp
  have e2 : ∑ i, -(r i / y i ^ 2) = -∑ i, r i / y i ^ 2 := Finset.sum_neg_distrib _
  rw [e1, e2]
  ring

/-- The rate of a two-point observable: weight `m`, derivative powers `e`, `e'`, distance power `s`. -/
def rate2 (m e e' s : ℝ) (y : Fin 2 → ℝ) : ℝ :=
  2 * m * (1 / y 0 - 1 / y 1) ^ 2 + 2 * e * (1 / y 0) ^ 2 + 2 * e' * (1 / y 1) ^ 2 +
    2 * s * (1 / y 0 * (1 / y 1))

theorem contOn_rate2 (m e e' s : ℝ) : ContinuousOn (rate2 m e e' s) {y | ∀ i, 0 < y i} := by
  have h : ∀ i : Fin 2, ContinuousOn (fun y : Fin 2 → ℝ => 1 / y i) {y | ∀ i, 0 < y i} := fun i =>
    continuousOn_const.div (continuous_apply i).continuousOn fun y hy => (hy i).ne'
  unfold rate2
  fun_prop

theorem quad_neg {A Bq C : ℝ} (hA : A < 0) : ∃ M : ℝ, 0 ≤ M ∧ ∀ m ≥ M, ∀ p δ : ℝ,
    A * p ^ 2 + Bq * p * δ + C * δ ^ 2 - 2 * m * δ ^ 2 ≤ A / 2 * p ^ 2 := by
  refine ⟨|C| + Bq ^ 2 / (-A), add_nonneg (abs_nonneg _) (div_nonneg (sq_nonneg _) (by linarith)),
    fun m hm p δ => ?_⟩
  have hA' : 0 < -A := by linarith
  have hA0 : A ≠ 0 := hA.ne
  have h1 : Bq * p * δ ≤ -A / 2 * p ^ 2 + Bq ^ 2 / (-A) * δ ^ 2 := by
    have h2 : 0 ≤ (-A * p - Bq * δ) ^ 2 / (2 * -A) := by positivity
    have h3 : (-A * p - Bq * δ) ^ 2 / (2 * -A) = -A / 2 * p ^ 2 - Bq * p * δ +
        Bq ^ 2 / (-A) * δ ^ 2 / 2 := by field_simp; ring
    have h4 : 0 ≤ Bq ^ 2 / (-A) * δ ^ 2 := by positivity
    linarith
  have h5 : C * δ ^ 2 ≤ |C| * δ ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
  have h6 := mul_le_mul_of_nonneg_right hm (sq_nonneg δ)
  have h7 : 0 ≤ (|C| + Bq ^ 2 / (-A)) * δ ^ 2 := by positivity
  nlinarith

/-- The algebra of the two-point supermartingale lemma. -/
theorem rate2_neg {r r' e e' s : ℝ}
    (hneg : (2 - κ / 2) * (r + r') + κ / 2 * (r + r') ^ 2 - 2 * (e + e') - 2 * s < 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ c : ℝ, 0 < c ∧ ∀ m ≥ M, ∀ y : Fin 2 → ℝ, (∀ i, 0 < y i) →
      gen κ (mono ![r, r']) y - rate2 m e e' s y * mono ![r, r'] y ≤
        -(c * (1 / y 0) ^ 2 * mono ![r, r'] y) := by
  obtain ⟨M, hM, h⟩ := quad_neg (Bq := -(2 * (2 - κ / 2) * r') - κ * (r + r') * r' + 4 * e' + 2 * s)
    (C := (2 - κ / 2) * r' + κ / 2 * r' ^ 2 - 2 * e') hneg
  refine ⟨M, hM, _, half_pos (neg_pos.2 hneg), fun m hm y hy => ?_⟩
  rw [gen_mono _ hy]
  have h1 := h m hm (1 / y 0) (1 / y 0 - 1 / y 1)
  have h2 := mul_le_mul_of_nonneg_left h1 (mono_pos ![r, r'] y).le
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have e0 : r / y 0 ^ 2 = r * (1 / y 0) ^ 2 := by ring
  have e1 : r' / y 1 ^ 2 = r' * (1 / y 1) ^ 2 := by ring
  have e2 : r / y 0 = r * (1 / y 0) := by ring
  have e3 : r' / y 1 = r' * (1 / y 1) := by ring
  rw [e0, e1, e2, e3, rate2]
  generalize 1 / y 0 = p at *
  generalize 1 / y 1 = q at *
  linarith

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}

/-- The two-point observable. -/
def V2 (W : ℝ → ℝ) (u v m r r' e e' s t : ℝ) : ℝ :=
  disc W ![u, v] (rate2 m e e' s) (mono ![r, r']) t

/-- **The two-point supermartingale lemma.** -/
theorem sl {r r' e e' s : ℝ} (hκ : 0 < κ)
    (hneg : (2 - κ / 2) * (r + r') + κ / 2 * (r + r') ^ 2 - 2 * (e + e') - 2 * s < 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ c : ℝ, 0 < c ∧ ∀ m ≥ M, ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω}
      {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}, Frame κ P 𝓕 B →
      ∀ {u v : ℝ}, 0 < u → 0 < v → ∀ {T : ℝ≥0} {τ : Ω → ℝ≥0},
      (IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0)) → (∀ ω, τ ω ≤ T) →
      ∫⁻ ω, ENNReal.ofReal (V2 (drive κ B ω) u v m r r' e e' s (τ ω)) ∂P +
        ENNReal.ofReal c * ∫⁻ ω, ENNReal.ofReal (∫ t in (0 : ℝ)..τ ω,
          (1 / X (drive κ B ω) u t) ^ 2 * V2 (drive κ B ω) u v m r r' e e' s t) ∂P ≤
        ENNReal.ofReal (mono ![r, r'] ![u, v]) := by
  obtain ⟨M, hM, c, hc, h⟩ := rate2_neg hneg
  refine ⟨M, hM, c, hc, fun m hm Ω mΩ P 𝓕 B fr u v hu hv T τ hτ hτT => ?_⟩
  have hx : ∀ i, 0 < (![u, v] : Fin 2 → ℝ) i := fun i => by
    fin_cases i <;> simpa
  have hO : Ord ![u, v] ⊆ {y | ∀ i, 0 < y i} := fun y hy => hy.1
  have hq : ContinuousOn (fun y : Fin 2 → ℝ => 1 / y 0) (Ord ![u, v]) :=
    continuousOn_const.div (continuous_apply 0).continuousOn fun y hy => (hy.1 0).ne'
  have hmc : ContinuousOn (mono ![r, r']) (Ord ![u, v]) :=
    (contDiffOn_mono _ (n := 3)).continuousOn.mono hO
  have h1 := fr.super hκ hx (F := mono ![r, r']) (R := rate2 m e e' s)
    (G := fun y => c * (1 / y 0) ^ 2 * mono ![r, r'] y) ((contDiffOn_mono _ (n := 3)).mono hO)
    (contOn_rate2 _ _ _ _) (fun y _ => (mono_pos _ y).le)
    ((continuousOn_const.mul (hq.pow 2)).mul hmc)
    (fun y _ => by have := mono_pos ![r, r'] y; positivity) (fun y hy => h m hm y hy.1) hτ hτT
  refine le_trans (le_of_eq ?_) h1
  congr 1
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ω => ?_
  rw [← ENNReal.ofReal_mul hc.le, ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [V2, disc, Xv, Matrix.cons_val_zero]
  ring

end IGBlueprint.Lib.ExtZhan
