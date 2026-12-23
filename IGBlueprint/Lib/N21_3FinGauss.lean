import IGBlueprint.Lib.N21_3CenterBr

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Complex
open scoped Real

/-! # Node 21.3: two facts on mixed Gaussian characters

`second_moment`: the second moment from the characters of a mixture. `integral_bracket`: the
derivative at `ξ = 0` of a family of characters, with an unbounded mean. -/

namespace IGBlueprint.Lib.N21_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem re_charGaussian (m v : ℝ) :
    (charGaussian m v).re = Real.exp (-(v / 2)) * Real.cos m := by
  unfold charGaussian
  rw [Complex.exp_re]
  simp

/-- The second difference quotient of the character. -/
def quot2 (l m g : ℝ) : ℝ := (1 - (charGaussian (l * m) (l ^ 2 * g)).re) / (l ^ 2 / 2)

theorem quot2_nonneg {l m g : ℝ} (hg : 0 ≤ g) : 0 ≤ quot2 l m g := by
  unfold quot2
  refine div_nonneg ?_ (by positivity)
  rw [re_charGaussian]
  have h1 : Real.exp (-(l ^ 2 * g / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg l])
  have h2 := Real.cos_le_one (l * m)
  have h3 := Real.exp_pos (-(l ^ 2 * g / 2))
  nlinarith

theorem quot2_le {l m g : ℝ} (hl : l ≠ 0) (hg : 0 ≤ g) : quot2 l m g ≤ m ^ 2 + g := by
  unfold quot2
  rw [re_charGaussian, div_le_iff₀ (by positivity)]
  have h1 := Real.one_sub_sq_div_two_le_cos (x := l * m)
  have h2 := Real.add_one_le_exp (-(l ^ 2 * g / 2))
  have h3 : Real.exp (-(l ^ 2 * g / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg l])
  have h4 := Real.exp_pos (-(l ^ 2 * g / 2))
  have h5 := Real.cos_le_one (l * m)
  -- `1 - E c = (1 - c) E + (1 - E)`
  nlinarith [mul_le_mul_of_nonneg_right (show 1 - Real.cos (l * m) ≤ (l * m) ^ 2 / 2 by linarith) h4.le,
    mul_le_of_le_one_right (show (0 : ℝ) ≤ (l * m) ^ 2 / 2 by positivity) h3]

theorem quot2_eq {l m g : ℝ} (hl : l ≠ 0) : quot2 l m g =
    Real.exp (-(l ^ 2 * g / 2)) * ((l / 2)⁻¹ * Real.sin (l / 2 * m)) ^ 2 +
      (l ^ 2 / 2)⁻¹ * (1 - Real.exp (-(l ^ 2 / 2 * g))) := by
  unfold quot2
  rw [re_charGaussian, show l * m = 2 * (l / 2 * m) by ring, Real.cos_two_mul, Real.cos_sq',
    show l ^ 2 / 2 * g = l ^ 2 * g / 2 by ring]
  field_simp
  ring

theorem tendsto_quot2 (m g : ℝ) :
    Tendsto (fun n : ℕ => quot2 (1 / ((n : ℝ) + 1)) m g) atTop (𝓝 (m ^ 2 + g)) := by
  have hl : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => by simp only [mem_compl_iff, mem_singleton_iff]; positivity⟩
  have key : Tendsto (fun l : ℝ => Real.exp (-(l ^ 2 * g / 2)) *
      ((l / 2)⁻¹ * Real.sin (l / 2 * m)) ^ 2 +
        (l ^ 2 / 2)⁻¹ * (1 - Real.exp (-(l ^ 2 / 2 * g)))) (𝓝[≠] 0) (𝓝 (1 * m ^ 2 + g)) := by
    have t1 : Tendsto (fun l : ℝ => Real.exp (-(l ^ 2 * g / 2))) (𝓝[≠] 0) (𝓝 1) := by
      have h : Continuous fun l : ℝ => Real.exp (-(l ^ 2 * g / 2)) := by fun_prop
      have h1 := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      simpa using h1
    have d1 : HasDerivAt (fun t : ℝ => Real.sin (t * m)) m 0 := by
      have h : HasDerivAt (fun t : ℝ => Real.sin (t * m)) (Real.cos (0 * m) * (1 * m)) 0 :=
        HasDerivAt.comp (0 : ℝ) (h₂ := Real.sin) (h := fun t : ℝ => t * m)
          (Real.hasDerivAt_sin (0 * m)) ((hasDerivAt_id (0 : ℝ)).mul_const m)
      rwa [zero_mul, Real.cos_zero, one_mul, one_mul] at h
    have d2 : HasDerivAt (fun t : ℝ => -Real.exp (-(t * g))) g 0 := by
      have h : HasDerivAt (fun t : ℝ => -Real.exp (-(t * g)))
          (-(Real.exp (-(0 * g)) * -(1 * g))) 0 :=
        ((((hasDerivAt_id (0 : ℝ)).mul_const g).neg).exp).neg
      rwa [zero_mul, neg_zero, Real.exp_zero, one_mul, one_mul, neg_neg] at h
    have t2 : Tendsto (fun l : ℝ => (l / 2)⁻¹ * Real.sin (l / 2 * m)) (𝓝[≠] 0) (𝓝 m) := by
      have h := d1.tendsto_slope_zero
      simp only [zero_add, zero_mul, Real.sin_zero, sub_zero, smul_eq_mul] at h
      refine h.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have h1 : Continuous fun l : ℝ => l / 2 := by fun_prop
        have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
        simpa using h2
      · filter_upwards [self_mem_nhdsWithin] with l hl'
        simp only [mem_compl_iff, mem_singleton_iff] at hl' ⊢
        exact div_ne_zero hl' two_ne_zero
    have t3 : Tendsto (fun l : ℝ => (l ^ 2 / 2)⁻¹ * (1 - Real.exp (-(l ^ 2 / 2 * g)))) (𝓝[≠] 0)
        (𝓝 g) := by
      have h := d2.tendsto_slope_zero
      simp only [zero_add, zero_mul, neg_zero, Real.exp_zero, smul_eq_mul, sub_neg_eq_add] at h
      have h' : Tendsto (fun l : ℝ => l ^ 2 / 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h1 : Continuous fun l : ℝ => l ^ 2 / 2 := by fun_prop
          have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
          simpa using h2
        · filter_upwards [self_mem_nhdsWithin] with l hl'
          simp only [mem_compl_iff, mem_singleton_iff] at hl' ⊢
          positivity
      refine (h.comp h').congr fun l => ?_
      simp only [Function.comp_apply]; ring
    exact (t1.mul (t2.pow 2)).add t3
  rw [one_mul] at key
  refine (key.comp hl).congr fun n => ?_
  rw [Function.comp_apply, quot2_eq (by positivity)]

/-- **The second moment of a mixture.** -/
theorem second_moment {m g : Ω → ℝ} (hm : AEStronglyMeasurable m μ) (hg : AEStronglyMeasurable g μ)
    (hg0 : ∀ᵐ x ∂μ, 0 ≤ g x) {V : ℝ}
    (h : ∀ l : ℝ, ∫ x, charGaussian (l * m x) (l ^ 2 * g x) ∂μ = charGaussian 0 (l ^ 2 * V)) :
    Integrable (fun x => m x ^ 2) μ ∧ Integrable g μ ∧ (∫ x, m x ^ 2 ∂μ) + ∫ x, g x ∂μ = V := by
  have hcm : ∀ l : ℝ, AEStronglyMeasurable (fun x => charGaussian (l * m x) (l ^ 2 * g x)) μ := by
    intro l
    unfold charGaussian
    exact Complex.continuous_exp.comp_aestronglyMeasurable
      (((Complex.continuous_ofReal.comp_aestronglyMeasurable (hm.const_mul l)).const_mul I).sub
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable (hg.const_mul (l ^ 2))).mul_const _))
  let l : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hl : ∀ n, l n ≠ 0 := fun n => by positivity
  let q : ℕ → Ω → ℝ := fun n x => quot2 (l n) (m x) (g x)
  have hqm : ∀ n, AEStronglyMeasurable (q n) μ := fun n =>
    (((aestronglyMeasurable_const (b := (1 : ℝ))).sub
      (Complex.continuous_re.comp_aestronglyMeasurable (hcm (l n)))).aemeasurable.div_const
        _).aestronglyMeasurable
  have hci : ∀ n, Integrable (fun x => charGaussian (l n * m x) (l n ^ 2 * g x)) μ := fun n =>
    Integrable.of_bound (hcm (l n)) 1 (hg0.mono fun x hx => by
      rw [norm_charGaussian_cm]
      exact Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg (sq_nonneg (l n)) hx]))
  have hqi : ∀ n, Integrable (q n) μ := fun n =>
    ((integrable_const 1).sub (hci n).re).div_const _
  have hqint : ∀ n, ∫ x, q n x ∂μ = quot2 (l n) 0 V := fun n => by
    simp only [q, quot2]
    have h1 : ∫ x, (charGaussian (l n * m x) (l n ^ 2 * g x)).re ∂μ =
        (∫ x, charGaussian (l n * m x) (l n ^ 2 * g x) ∂μ).re := integral_re (𝕜 := ℂ) (hci n)
    have hre : Integrable (fun x => (charGaussian (l n * m x) (l n ^ 2 * g x)).re) μ := (hci n).re
    rw [integral_div, integral_sub (integrable_const 1) hre, h1, h (l n), mul_zero]
    simp
  have hlim : ∀ x, Tendsto (fun n => q n x) atTop (𝓝 (m x ^ 2 + g x)) := fun x =>
    tendsto_quot2 (m x) (g x)
  have hlimV : Tendsto (fun n => ∫ x, q n x ∂μ) atTop (𝓝 V) := by
    simp only [hqint]
    have h0 := tendsto_quot2 0 V
    rwa [zero_pow two_ne_zero, zero_add] at h0
  have hsm : AEStronglyMeasurable (fun x => m x ^ 2 + g x) μ := (hm.pow 2).add hg
  have hF : Integrable (fun x => m x ^ 2 + g x) μ := by
    refine ⟨hsm, ?_⟩
    have h1 : ∫⁻ x, ‖m x ^ 2 + g x‖ₑ ∂μ ≤ liminf (fun n => ∫⁻ x, ‖q n x‖ₑ ∂μ) atTop := by
      refine le_trans (lintegral_mono fun x => ?_)
        (lintegral_liminf_le' fun n => (hqm n).enorm)
      exact ((continuous_enorm.tendsto _).comp (hlim x)).liminf_eq.symm.le
    have h2 : ∀ n, ∫⁻ x, ‖q n x‖ₑ ∂μ = ENNReal.ofReal (∫ x, q n x ∂μ) := fun n => by
      have h0 : ∀ᵐ x ∂μ, 0 ≤ q n x := hg0.mono fun x hx => quot2_nonneg hx
      rw [ofReal_integral_eq_lintegral_ofReal (hqi n) h0]
      refine lintegral_congr_ae (h0.mono fun x hx => ?_)
      exact Real.enorm_eq_ofReal hx
    simp only [h2] at h1
    have h3 : liminf (fun n => ENNReal.ofReal (∫ x, q n x ∂μ)) atTop = ENNReal.ofReal V :=
      ((ENNReal.continuous_ofReal.tendsto V).comp hlimV).liminf_eq
    rw [h3] at h1
    exact h1.trans_lt ENNReal.ofReal_lt_top
  have hm2 : Integrable (fun x => m x ^ 2) μ := hF.mono (hm.pow 2) (hg0.mono fun x hx => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (by positivity)]
    linarith)
  have hgi : Integrable g μ := by
    exact (hF.sub hm2).congr (Eventually.of_forall fun x => by simp)
  refine ⟨hm2, hgi, ?_⟩
  rw [← integral_add hm2 hgi]
  refine tendsto_nhds_unique ?_ hlimV
  refine tendsto_integral_of_dominated_convergence (fun x => m x ^ 2 + g x) hqm hF
    (fun n => hg0.mono fun x hx => ?_) (Eventually.of_forall hlim)
  rw [Real.norm_eq_abs, abs_of_nonneg (quot2_nonneg hx)]
  exact quot2_le (hl n) hx

theorem norm_exp_sub_exp_le {a b : ℂ} (ha : a.re ≤ 0) (hb : b.re ≤ 0) :
    ‖Complex.exp a - Complex.exp b‖ ≤ ‖a - b‖ := by
  have hc : Convex ℝ {z : ℂ | z.re ≤ 0} := convex_halfSpace_re_le 0
  have h := hc.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := Complex.exp) (C := 1)
    (fun x _ => Complex.differentiableAt_exp) (fun x hx => by
      rw [Complex.deriv_exp, Complex.norm_exp]; exact Real.exp_le_one_iff.2 hx) hb ha
  rwa [one_mul] at h

/-- The derivative at `ξ = 0` of the joint character. -/
theorem pointwise_bracket (ω m g h P c : ℝ) :
    Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)⁻¹ *
        (charGaussian (1 / ((n : ℝ) + 1) * m + ω * c)
          ((1 / ((n : ℝ) + 1)) ^ 2 * g + 2 * (1 / ((n : ℝ) + 1)) * ω * h + ω ^ 2 * P) -
        charGaussian (0 * m + ω * c) (0 ^ 2 * g + 2 * 0 * ω * h + ω ^ 2 * P))) atTop
      (𝓝 (charGaussian (ω * c) (ω ^ 2 * P) * (I * m - (ω * h : ℝ)))) := by
  have hd : HasDerivAt (fun ξ : ℝ => charGaussian (ξ * m + ω * c) (ξ ^ 2 * g + 2 * ξ * ω * h + ω ^ 2 * P))
      (charGaussian (ω * c) (ω ^ 2 * P) * (I * m - (ω * h : ℝ))) 0 := by
    have hin : HasDerivAt (fun ξ : ℝ => I * ((ξ * m + ω * c : ℝ) : ℂ) -
        ((ξ ^ 2 * g + 2 * ξ * ω * h + ω ^ 2 * P : ℝ) : ℂ) / 2)
        (I * ((1 * m : ℝ) : ℂ) - (((2 : ℕ) * (0 : ℝ) ^ (2 - 1) * 1 * g + 2 * 1 * ω * h : ℝ) : ℂ) / 2)
        0 := by
      have a1 : HasDerivAt (fun ξ : ℝ => ξ * m + ω * c) (1 * m) 0 :=
        ((hasDerivAt_id (0 : ℝ)).mul_const _).add_const _
      have a2 : HasDerivAt (fun ξ : ℝ => ξ ^ 2 * g + 2 * ξ * ω * h + ω ^ 2 * P)
          ((2 : ℕ) * (0 : ℝ) ^ (2 - 1) * 1 * g + 2 * 1 * ω * h) 0 :=
        ((((hasDerivAt_id (0 : ℝ)).pow 2).mul_const _).add
          ((((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const ω).mul_const _)).add_const _
      exact (a1.ofReal_comp.const_mul I).sub (a2.ofReal_comp.div_const 2)
    have h1 := hin.cexp
    refine h1.congr_deriv ?_
    unfold charGaussian
    congr 1
    · congr 1; push_cast; ring
    · push_cast; ring
  have h2 := hd.tendsto_slope_zero
  have hlt : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)).ne'⟩
  refine (h2.comp hlt).congr fun n => ?_
  simp only [Function.comp_apply, zero_add, Complex.real_smul, Complex.ofReal_inv]

/-- The derivative at `ξ = 0` of the joint character, integrated over a set. -/
theorem tendsto_bracket {A : Set Ω} (ω : ℝ) {m g h P c : Ω → ℝ} {Z : ℝ → Ω → ℂ}
    (hZm : ∀ ξ, AEStronglyMeasurable (Z ξ) μ)
    (hZ : ∀ ξ, Z ξ =ᵐ[μ] fun x =>
      charGaussian (ξ * m x + ω * c x) (ξ ^ 2 * g x + 2 * ξ * ω * h x + ω ^ 2 * P x))
    (hm : Integrable m μ) (hg : Integrable g μ) (hh : Integrable h μ)
    (hg0 : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hQ : ∀ᵐ x ∂μ, ∀ ξ : ℝ, 0 ≤ ξ ^ 2 * g x + 2 * ξ * ω * h x + ω ^ 2 * P x) :
    Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)⁻¹ *
        ((∫ x in A, Z (1 / ((n : ℝ) + 1)) x ∂μ) - ∫ x in A, Z 0 x ∂μ)) atTop
      (𝓝 (∫ x in A, charGaussian (ω * c x) (ω ^ 2 * P x) * (I * m x - (ω * h x : ℝ)) ∂μ)) := by
  let G : ℝ → Ω → ℂ := fun ξ x =>
    charGaussian (ξ * m x + ω * c x) (ξ ^ 2 * g x + 2 * ξ * ω * h x + ω ^ 2 * P x)
  let l : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hl0 : ∀ n, 0 < l n := fun n => by positivity
  have hl1 : ∀ n, l n ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hGm : ∀ ξ, AEStronglyMeasurable (G ξ) μ := fun ξ => (hZm ξ).congr (hZ ξ)
  have hGb : ∀ ξ, ∀ᵐ x ∂μ, ‖G ξ x‖ ≤ 1 := fun ξ => hQ.mono fun x hx => by
    rw [norm_charGaussian_cm]; exact Real.exp_le_one_iff.2 (by linarith [hx ξ])
  have hGi : ∀ ξ, Integrable (G ξ) (μ.restrict A) := fun ξ =>
    (Integrable.of_bound (hGm ξ) 1 (hGb ξ)).integrableOn
  have e1 : ∀ ξ, ∫ x in A, Z ξ x ∂μ = ∫ x in A, G ξ x ∂μ := fun ξ =>
    integral_congr_ae (ae_restrict_of_ae (hZ ξ))
  have e2 : ∀ n : ℕ, ((l n : ℝ) : ℂ)⁻¹ * ((∫ x in A, Z (l n) x ∂μ) - ∫ x in A, Z 0 x ∂μ) =
      ∫ x in A, ((l n : ℝ) : ℂ)⁻¹ * (G (l n) x - G 0 x) ∂μ := fun n => by
    rw [e1, e1, integral_const_mul, integral_sub (hGi _) (hGi _)]
  refine Tendsto.congr (fun n => (e2 n).symm) ?_
  have hbound : Integrable (fun x => |m x| + |ω| * |h x| + g x / 2) (μ.restrict A) :=
    ((hm.abs.add (hh.abs.const_mul _)).add (hg.div_const 2)).integrableOn
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (((hGm _).sub (hGm _)).const_mul _).restrict) hbound (fun n => ?_)
    (Eventually.of_forall fun x => ?_)
  · refine ae_restrict_of_ae ?_
    filter_upwards [hQ, hg0] with x hx hgx
    have h1 : ‖G (l n) x - G 0 x‖ ≤ l n * (|m x| + |ω| * |h x| + g x / 2) := by
      have hre : ∀ ξ : ℝ, (I * ((ξ * m x + ω * c x : ℝ) : ℂ) -
          ((ξ ^ 2 * g x + 2 * ξ * ω * h x + ω ^ 2 * P x : ℝ) : ℂ) / 2).re ≤ 0 := fun ξ => by
        have : (I * ((ξ * m x + ω * c x : ℝ) : ℂ) -
          ((ξ ^ 2 * g x + 2 * ξ * ω * h x + ω ^ 2 * P x : ℝ) : ℂ) / 2).re =
            -(ξ ^ 2 * g x + 2 * ξ * ω * h x + ω ^ 2 * P x) / 2 := by
          rw [Complex.sub_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero, zero_sub,
            show (((ξ ^ 2 * g x + 2 * ξ * ω * h x + ω ^ 2 * P x : ℝ) : ℂ) / 2) =
              (((ξ ^ 2 * g x + 2 * ξ * ω * h x + ω ^ 2 * P x) / 2 : ℝ) : ℂ) by push_cast; ring,
            Complex.ofReal_re, neg_div]
        rw [this]; linarith [hx ξ]
      refine (norm_exp_sub_exp_le (hre (l n)) (hre 0)).trans ?_
      have e3 : (I * ((l n * m x + ω * c x : ℝ) : ℂ) -
          ((l n ^ 2 * g x + 2 * l n * ω * h x + ω ^ 2 * P x : ℝ) : ℂ) / 2) -
          (I * (((0 : ℝ) * m x + ω * c x : ℝ) : ℂ) -
          (((0 : ℝ) ^ 2 * g x + 2 * 0 * ω * h x + ω ^ 2 * P x : ℝ) : ℂ) / 2) =
          I * ((l n * m x : ℝ) : ℂ) + ((-(l n * ω * h x + l n ^ 2 * g x / 2) : ℝ) : ℂ) := by
        push_cast; ring
      rw [e3]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (hl0 n)]
      have h4 : |l n * ω * h x + l n ^ 2 * g x / 2| ≤ l n * (|ω| * |h x|) + l n * (g x / 2) := by
        refine (abs_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
        · rw [abs_mul, abs_mul, abs_of_pos (hl0 n)]; ring
        · rw [abs_of_nonneg (by positivity)]
          have := mul_le_mul_of_nonneg_left (hl1 n) (hl0 n).le
          nlinarith
      linarith
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hl0 n)]
    rw [inv_mul_le_iff₀ (hl0 n)]
    exact h1
  · exact pointwise_bracket ω (m x) (g x) (h x) (P x) (c x)

end IGBlueprint.Lib.N21_3Fin
