import IGBlueprint.Lib.MathlibAll

set_option autoImplicit false
noncomputable section

open Complex Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Real NNReal ENNReal

/-! # Node 21.3: the wrapped Gaussian on the circle

Analysis on `AddCircle r` for the real lift of the centre (IG.tex 9184-9187):

* `measure_eq_of_fourier`: Fourier coefficients determine a finite measure on the circle
  (density of trigonometric polynomials, `span_fourier_closure_eq_top`);
* `wrapped r v`: the centred Gaussian of variance `v` pushed to the circle, with Fourier
  coefficients `exp(−(2πn/r)² v/2)` (`integral_fourier_wrapped`);
* `circRep r`: the representative in `[−r/2, r/2)`, and the truncated character
  `repChar r λ z = exp(iλ circRep z)`;
* `tendsto_pow_integral_repChar`: `(∫ repChar dwrapped(c/m))^m → exp(−λ²c/2)`. The truncated
  character differs from `exp(iλx)` only on `|x| ≥ r/2`, a set of Gaussian mass `O(v²)` by the
  Chernoff bound (`gaussianReal_real_abs_ge`), and `m · (c/m)² → 0`. -/

namespace IGBlueprint.Lib.N21_3

section Fourier

variable {r : ℝ} [hr : Fact (0 < r)]

theorem integrable_continuousMap (μ : Measure (AddCircle r)) [IsFiniteMeasure μ]
    (g : C(AddCircle r, ℂ)) : Integrable (fun z => g z) μ :=
  Integrable.of_bound g.continuous.aestronglyMeasurable ‖g‖
    (Eventually.of_forall fun z => g.norm_coe_le_norm z)

theorem continuous_integral_continuousMap (μ : Measure (AddCircle r)) [IsFiniteMeasure μ] :
    Continuous fun g : C(AddCircle r, ℂ) => ∫ z, g z ∂μ := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨μ.real univ, measureReal_nonneg⟩)
    fun g h => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, ← integral_sub (integrable_continuousMap μ g)
    (integrable_continuousMap μ h)]
  refine (norm_integral_le_of_norm_le_const (Eventually.of_forall fun z => ?_)).trans
    (le_of_eq (mul_comm _ _))
  exact (g - h).norm_coe_le_norm z

/-- **Fourier coefficients determine a finite measure on the circle.** -/
theorem measure_eq_of_fourier {μ ν : Measure (AddCircle r)} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (h : ∀ n : ℤ, ∫ z, fourier n z ∂μ = ∫ z, fourier n z ∂ν) : μ = ν := by
  have hS : IsClosed {g : C(AddCircle r, ℂ) | ∫ z, g z ∂μ = ∫ z, g z ∂ν} :=
    isClosed_eq (continuous_integral_continuousMap μ) (continuous_integral_continuousMap ν)
  have hsp : ∀ g ∈ Submodule.span ℂ (range (@fourier r)), ∫ z, g z ∂μ = ∫ z, g z ∂ν := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx => obtain ⟨n, rfl⟩ := hx; exact h n
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [ContinuousMap.add_apply]
      rw [integral_add (integrable_continuousMap μ x) (integrable_continuousMap μ y),
        integral_add (integrable_continuousMap ν x) (integrable_continuousMap ν y), hx, hy]
    | smul a x _ hx =>
      simp only [ContinuousMap.smul_apply, smul_eq_mul]
      rw [integral_const_mul, integral_const_mul, hx]
  have hall : ∀ g : C(AddCircle r, ℂ), ∫ z, g z ∂μ = ∫ z, g z ∂ν := by
    intro g
    have hg : g ∈ closure (Submodule.span ℂ (range (@fourier r)) : Set C(AddCircle r, ℂ)) := by
      rw [← Submodule.topologicalClosure_coe, span_fourier_closure_eq_top]; trivial
    exact closure_minimal (fun g hg => hsp g hg) hS hg
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  have := hall ⟨fun z => (f z : ℂ), continuous_ofReal.comp f.continuous⟩
  simp only [ContinuousMap.coe_mk, integral_ofReal] at this
  exact_mod_cast this

end Fourier

section Wrapped

variable (r : ℝ) [hr : Fact (0 < r)]

/-- The centred Gaussian of variance `v` wrapped on the circle of length `r`. -/
def wrapped (v : ℝ≥0) : Measure (AddCircle r) := (gaussianReal 0 v).map (↑)

theorem isProbabilityMeasure_wrapped (v : ℝ≥0) : IsProbabilityMeasure (wrapped r v) :=
  (Measure.isProbabilityMeasure_map_iff AddCircle.measurable_mk'.aemeasurable).2 inferInstance

omit hr in
theorem integral_wrapped (v : ℝ≥0) {F : AddCircle r → ℂ} (hF : Measurable F) :
    ∫ z, F z ∂(wrapped r v) = ∫ x, F (x : AddCircle r) ∂(gaussianReal 0 v) :=
  integral_map AddCircle.measurable_mk'.aemeasurable hF.aestronglyMeasurable

omit hr in
theorem integral_fourier_wrapped (n : ℤ) (v : ℝ≥0) :
    ∫ z, fourier n z ∂(wrapped r v) = ((Real.exp (-((2 * π * n / r) ^ 2 * v) / 2) : ℝ) : ℂ) := by
  rw [integral_wrapped r v (fourier n).continuous.measurable]
  simp_rw [fourier_coe_apply]
  calc ∫ x, cexp (2 * π * I * n * x / r) ∂gaussianReal 0 v
      = ∫ x, cexp (((2 * π * n / r : ℝ) : ℂ) * x * I) ∂gaussianReal 0 v := by
        congr 1; ext x; congr 1; push_cast; ring
    _ = charFun (gaussianReal 0 v) (2 * π * n / r) := (charFun_apply_real _).symm
    _ = _ := by
        rw [charFun_gaussianReal]; push_cast; congr 1; ring

/-- The representative in `[−r/2, r/2)` of a point of the circle. -/
def circRep (z : AddCircle r) : ℝ := (AddCircle.measurableEquivIco r (-(r / 2)) z : ℝ)

theorem measurable_circRep : Measurable (circRep r) :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco r (-(r / 2))).measurable

theorem circRep_coe {x : ℝ} (hx : |x| < r / 2) : circRep r (x : AddCircle r) = x := by
  have hx' : x ∈ Ico (-(r / 2)) (-(r / 2) + r) := by
    rw [abs_lt] at hx; constructor <;> linarith
  exact AddCircle.equivIco_coe_of_mem hx'

/-- The truncated character `exp(iλ circRep z)`. -/
def repChar (l : ℝ) (z : AddCircle r) : ℂ := cexp (I * ((l * circRep r z : ℝ) : ℂ))

theorem measurable_repChar (l : ℝ) : Measurable (repChar r l) :=
  Complex.measurable_exp.comp (measurable_const.mul
    (Complex.measurable_ofReal.comp (measurable_const.mul (measurable_circRep r))))

theorem norm_repChar (l : ℝ) (z : AddCircle r) : ‖repChar r l z‖ = 1 := by
  rw [repChar, Complex.norm_exp]
  simp

end Wrapped

section Tail

/-- Chernoff bound for a signed centred Gaussian. -/
theorem gaussianReal_real_le_mul {v : ℝ≥0} (hv : 0 < v) {a : ℝ} (ha : 0 ≤ a) {s : ℝ}
    (hs : s ^ 2 = 1) :
    (gaussianReal 0 v).real {x | a ≤ s * x} ≤ Real.exp (-(a ^ 2 / (2 * v))) := by
  have hv' : (0 : ℝ) < v := hv
  set t : ℝ := max (a / v) 0
  have hint : Integrable (fun x => Real.exp (t * (s * x))) (gaussianReal 0 v) := by
    have := integrable_exp_mul_gaussianReal (μ := 0) (v := v) (t * s)
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only; ring_nf
  have hmgf : mgf (fun x => s * x) (gaussianReal 0 v) t = Real.exp (v * t ^ 2 / 2) := by
    have h1 : mgf (fun x => s * x) (gaussianReal 0 v) t = mgf id (gaussianReal 0 v) (t * s) := by
      simp only [mgf, id]; congr 1; ext x; ring_nf
    rw [h1, mgf_id_gaussianReal]
    show Real.exp (0 * (t * s) + v * (t * s) ^ 2 / 2) = _
    congr 1
    rw [mul_pow, hs]; ring
  have h := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 v) (X := fun x => s * x) a
    (le_max_right _ _) hint
  rw [hmgf, ← Real.exp_add] at h
  have ht : t = a / v := max_eq_left (div_nonneg ha hv'.le)
  have he : -(a / v) * a + v * (a / v) ^ 2 / 2 = -(a ^ 2 / (2 * v)) := by field_simp; ring
  simp only [ht, max_eq_left (div_nonneg ha hv'.le)] at h
  rw [he] at h
  exact h

theorem exp_neg_le_of_pos {y : ℝ} (hy : 0 < y) : Real.exp (-y) ≤ 2 / y ^ 2 := by
  have h := Real.quadratic_le_exp_of_nonneg hy.le
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos y) (by positivity)]
  nlinarith

/-- **Gaussian tail**: `γ_v(|x| ≥ a) ≤ 16 v²/a⁴`. -/
theorem gaussianReal_real_abs_ge (v : ℝ≥0) {a : ℝ} (ha : 0 < a) :
    (gaussianReal 0 v).real {x | a ≤ |x|} ≤ 16 * (v : ℝ) ^ 2 / a ^ 4 := by
  rcases eq_zero_or_pos v with hv | hv
  · rw [hv, gaussianReal_zero_var, measureReal_def, Measure.dirac_apply' _
      (measurableSet_le measurable_const measurable_abs)]
    simp [not_le.2 ha]
  have hsub : {x : ℝ | a ≤ |x|} ⊆ {x | a ≤ 1 * x} ∪ {x | a ≤ (-1) * x} := by
    intro x hx
    simp only [mem_ofPred_eq, mem_union] at hx ⊢
    rcases le_abs'.1 hx with h | h
    · right; linarith
    · left; linarith
  have hy : 0 < a ^ 2 / (2 * v) := by have : (0 : ℝ) < v := hv; positivity
  have he := exp_neg_le_of_pos hy
  have h2 : 2 / (a ^ 2 / (2 * (v : ℝ))) ^ 2 = 8 * (v : ℝ) ^ 2 / a ^ 4 := by
    have : (0 : ℝ) < v := hv
    field_simp; ring
  calc (gaussianReal 0 v).real {x | a ≤ |x|}
      ≤ (gaussianReal 0 v).real ({x | a ≤ 1 * x} ∪ {x | a ≤ (-1) * x}) :=
        measureReal_mono hsub
    _ ≤ (gaussianReal 0 v).real {x | a ≤ 1 * x} + (gaussianReal 0 v).real {x | a ≤ (-1) * x} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-(a ^ 2 / (2 * v))) + Real.exp (-(a ^ 2 / (2 * v))) :=
        add_le_add (gaussianReal_real_le_mul hv ha.le (by norm_num))
          (gaussianReal_real_le_mul hv ha.le (by norm_num))
    _ ≤ 16 * (v : ℝ) ^ 2 / a ^ 4 := by
        rw [h2] at he
        have : 16 * (v : ℝ) ^ 2 / a ^ 4 = 2 * (8 * (v : ℝ) ^ 2 / a ^ 4) := by ring
        linarith

end Tail

section Limit

variable (r : ℝ) [hr : Fact (0 < r)]

/-- The truncated character is close to the Gaussian character. -/
theorem norm_integral_repChar_sub (l : ℝ) (v : ℝ≥0) :
    ‖∫ z, repChar r l z ∂(wrapped r v) - ((Real.exp (-(l ^ 2 * v) / 2) : ℝ) : ℂ)‖ ≤
      32 * (v : ℝ) ^ 2 / (r / 2) ^ 4 := by
  have hr0 : 0 < r := hr.out
  have hch : ∫ x, cexp (I * ((l * x : ℝ) : ℂ)) ∂(gaussianReal 0 v) =
      ((Real.exp (-(l ^ 2 * v) / 2) : ℝ) : ℂ) := by
    have := charFun_gaussianReal (μ := 0) (v := v) l
    rw [charFun_apply_real] at this
    rw [show (fun x : ℝ => cexp (I * ((l * x : ℝ) : ℂ))) = fun x : ℝ => cexp (l * x * I) by
      ext x; push_cast; ring_nf, this]
    push_cast; congr 1; ring
  set S : Set ℝ := {x | r / 2 ≤ |x|}
  have hSm : MeasurableSet S := measurableSet_le measurable_const measurable_abs
  have hci : Integrable (fun x : ℝ => cexp (I * ((l * x : ℝ) : ℂ))) (gaussianReal 0 v) :=
    Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun x => by
      rw [Complex.norm_exp]; simp)
  have hri : Integrable (fun x : ℝ => repChar r l (x : AddCircle r)) (gaussianReal 0 v) :=
    Integrable.of_bound
      ((measurable_repChar r l).comp AddCircle.measurable_mk').aestronglyMeasurable 1
      (Eventually.of_forall fun x => (norm_repChar r l _).le)
  rw [integral_wrapped r v (measurable_repChar r l), ← hch, ← integral_sub hri hci]
  have hb : Integrable (S.indicator fun _ => (2 : ℝ)) (gaussianReal 0 v) :=
    (integrable_const _).indicator hSm
  refine (norm_integral_le_of_norm_le hb (Eventually.of_forall fun x => ?_)).trans ?_
  · by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_repChar, Complex.norm_exp]; simp; norm_num
    · rw [indicator_of_notMem hx]
      have hx' : |x| < r / 2 := not_le.1 hx
      simp [repChar, circRep_coe r hx']
  · rw [integral_indicator_const _ hSm, smul_eq_mul]
    have : (gaussianReal 0 v).real S ≤ 16 * (v : ℝ) ^ 2 / (r / 2) ^ 4 :=
      gaussianReal_real_abs_ge v (by positivity : 0 < r / 2)
    have h32 : 32 * (v : ℝ) ^ 2 / (r / 2) ^ 4 = 2 * (16 * (v : ℝ) ^ 2 / (r / 2) ^ 4) := by ring
    linarith

theorem norm_pow_sub_pow_le_of_le_one {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (m : ℕ) :
    ‖a ^ m - b ^ m‖ ≤ m * ‖a - b‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hbm : ‖b ^ m‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hb
    calc ‖a ^ (m + 1) - b ^ (m + 1)‖ = ‖a * (a ^ m - b ^ m) + (a - b) * b ^ m‖ := by
          congr 1; ring
      _ ≤ ‖a‖ * ‖a ^ m - b ^ m‖ + ‖a - b‖ * ‖b ^ m‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
      _ ≤ 1 * (m * ‖a - b‖) + ‖a - b‖ * 1 := by gcongr
      _ = _ := by push_cast; ring

/-- **The product of truncated characters over `m` steps tends to the Gaussian character.** -/
theorem tendsto_pow_integral_repChar (l : ℝ) (c : ℝ≥0) :
    Tendsto (fun m : ℕ => (∫ z, repChar r l z ∂(wrapped r (c / m))) ^ m) atTop
      (𝓝 ((Real.exp (-(l ^ 2 * c) / 2) : ℝ) : ℂ)) := by
  have hr0 : 0 < r := hr.out
  haveI := isProbabilityMeasure_wrapped r
  have hbound : ∀ m : ℕ, 0 < m → ‖(∫ z, repChar r l z ∂(wrapped r (c / m))) ^ m -
      ((Real.exp (-(l ^ 2 * c) / 2) : ℝ) : ℂ)‖ ≤ 32 * (c : ℝ) ^ 2 / (r / 2) ^ 4 / m := by
    intro m hm
    have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
    haveI := isProbabilityMeasure_wrapped r (c / m)
    have hpow : ((Real.exp (-(l ^ 2 * c) / 2) : ℝ) : ℂ) =
        ((Real.exp (-(l ^ 2 * ((c / m : ℝ≥0) : ℝ)) / 2) : ℝ) : ℂ) ^ m := by
      rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]
      congr 2; push_cast; field_simp
    rw [hpow]
    have ha : ‖∫ z, repChar r l z ∂(wrapped r (c / m))‖ ≤ 1 := by
      refine (norm_integral_le_of_norm_le_const (C := 1)
        (Eventually.of_forall fun z => (norm_repChar r l z).le)).trans ?_
      simp
    have hb : ‖((Real.exp (-(l ^ 2 * ((c / m : ℝ≥0) : ℝ)) / 2) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      have : (0 : ℝ) ≤ ((c / m : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
      have := mul_nonneg (sq_nonneg l) this
      linarith
    refine (norm_pow_sub_pow_le_of_le_one ha hb m).trans ?_
    refine (mul_le_mul_of_nonneg_left (norm_integral_repChar_sub r l (c / m)) hm'.le).trans
      (le_of_eq ?_)
    push_cast; field_simp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_const_nhds (x := 32 * (c : ℝ) ^ 2 / (r / 2) ^ 4)).div_atTop
      tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact hbound m hm

end Limit

end IGBlueprint.Lib.N21_3
