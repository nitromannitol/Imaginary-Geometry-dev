import IGBlueprint.Lib.N30_5FinMkNor
import IGBlueprint.Lib.N30_5FinMkMesh

/-!
# Node 30.5, `MarkedOn`: the means of normal variables

`NorM P G E Y V c`: on `E`, given `G`, `Y` is normal with variance `V` and mean `c`, which is read from `G`.

* `mean_add`: the mean of `X + Y` is the sum of the means if `X`, `Y` and `X + Y` are normal given `G`.
* `mean_eq`: two means of the same variable, given two σ-algebras `L ≤ H`, with the same variance, are equal.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_5FinMk

open IGBlueprint IGBlueprint.Lib.N30_5Fin

def NorM {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (G : MeasurableSpace Ω) (E : Set Ω) (Y V c : Ω → ℝ) : Prop :=
  Measurable[G] c ∧ ∀ t : ℝ, ∀ᵐ x ∂P, x ∈ E → condExp G P (fun y => cis (t * Y y)) x = charGaussian (t * c x) (t ^ 2 * V x)

theorem cis_im (x : ℝ) : (cis x).im = Real.sin x := by rw [cis, Complex.exp_ofReal_mul_I_im]

theorem cg_eq (m v : ℝ) : charGaussian m v = (Real.exp (-(v / 2)) : ℂ) * cis m := by
  rw [N30_2Ker.charGaussian_eq]
  congr 1
  unfold charGaussian
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- A number which is small at each small scale. -/
theorem eq_zero_of_small {δ A B : ℝ}
    (h : ∀ k : ℕ, Real.exp (-((1 / ((k : ℝ) + 1)) ^ 2 * B / 2)) * |Real.sin (1 / ((k : ℝ) + 1) * δ)| ≤
      (1 / ((k : ℝ) + 1)) ^ 2 * A) : δ = 0 := by
  set t : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with ht
  have ht0 : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have htp : ∀ k, 0 < t k := fun k => by simp only [ht]; positivity
  have h1 : HasDerivAt (fun s : ℝ => Real.sin (s * δ)) δ 0 := by
    have h2 := ((hasDerivAt_id (0 : ℝ)).mul_const δ).sin
    simpa using h2
  have h2 := (hasDerivAt_iff_tendsto_slope_zero.1 h1).comp
    (tendsto_nhdsWithin_iff.2 ⟨ht0, Eventually.of_forall fun k => (htp k).ne'⟩)
  have h3 : Tendsto (fun k => Real.exp (-(t k ^ 2 * B / 2)) * |(t k)⁻¹ * Real.sin (t k * δ)|) atTop (𝓝 (1 * |δ|)) := by
    refine Tendsto.mul ?_ ?_
    · have h4 : Continuous fun s : ℝ => Real.exp (-(s ^ 2 * B / 2)) := by fun_prop
      have h5 : Tendsto (fun k => Real.exp (-(t k ^ 2 * B / 2))) atTop (𝓝 (Real.exp (-((0 : ℝ) ^ 2 * B / 2)))) :=
        (h4.tendsto 0).comp ht0
      simpa using h5
    · refine (h2.abs).congr fun k => ?_
      simp
  have h4 : Tendsto (fun k => t k * A) atTop (𝓝 0) := by simpa using ht0.mul_const A
  have h5 : 1 * |δ| ≤ 0 := le_of_tendsto_of_tendsto' h3 h4 fun k => by
    have h6 := h k
    rw [abs_mul, abs_of_pos (inv_pos.2 (htp k)), mul_left_comm, inv_mul_le_iff₀ (htp k)]
    refine h6.trans (le_of_eq ?_)
    show t k ^ 2 * A = _
    ring
  exact abs_nonpos_iff.1 (by linarith)

variable {Ω : Type} {G L H : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {E : Set Ω}

/-- A known variable is subtracted, with the means. -/
theorem norM_sub {Y Y' V c κ : Ω → ℝ} (h : NorM P G E Y V c) (hY : AEMeasurable Y P) (hY' : AEMeasurable Y' P)
    (hκ : Measurable[G] κ) (he : ∀ᵐ x ∂P, Y x = Y' x + κ x) : NorM P G E Y' V fun x => c x - κ x := by
  obtain ⟨hc, h1⟩ := h
  refine ⟨hc.sub hκ, fun t => ?_⟩
  have e : (fun x => cis (t * Y' x)) =ᵐ[P] fun x => cis (-(t * κ x)) * cis (t * Y x) := by
    filter_upwards [he] with x hx
    rw [← N30_2Ker.cis_add, hx]
    congr 1; ring
  have hm : Measurable[G] fun x => cis (-(t * κ x)) := measurable_cis.comp (hκ.const_mul t).neg
  have h2 : condExp G P (fun x => cis (-(t * κ x)) * cis (t * Y x)) =ᵐ[P]
      fun x => cis (-(t * κ x)) * condExp G P (fun y => cis (t * Y y)) x :=
    condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hm.aestronglyMeasurable
      ((integrable_cis hY' t).congr e) (integrable_cis hY t)
  filter_upwards [condExp_congr_ae (m := G) e, h2, h1 t] with x a1 a2 a3 hx
  rw [a1]
  rw [a2, a3 hx, N30_2Ker.charGaussian_eq, N30_2Ker.charGaussian_eq (t * (c x - κ x)), mul_left_comm, ← N30_2Ker.cis_add]
  congr 2; ring

theorem condExp_comb (hG : G ≤ mΩ) {u v w : Ω → ℂ} (iu : Integrable u P) (iv : Integrable v P) (iw : Integrable w P)
    (A C : ℂ) : condExp G P (fun x => 2 + A * u x + A * v x + C * w x) =ᵐ[P]
      fun x => 2 + A * condExp G P u x + A * condExp G P v x + C * condExp G P w x := by
  have i2 : Integrable (fun _ : Ω => (2 : ℂ)) P := integrable_const _
  have h1 := condExp_add (m := G) ((i2.add (iu.smul A)).add (iv.smul A)) (iw.smul C)
  have h2 := condExp_add (m := G) (i2.add (iu.smul A)) (iv.smul A)
  have h3 := condExp_add (m := G) i2 (iu.smul A)
  have h4 : condExp G P (fun _ : Ω => (2 : ℂ)) = fun _ => 2 := condExp_const hG _
  filter_upwards [h1, h2, h3, condExp_smul (m := G) (μ := P) A u, condExp_smul (m := G) (μ := P) A v,
    condExp_smul (m := G) (μ := P) C w] with x a1 a2 a3 a4 a5 a6
  refine a1.trans ?_
  rw [Pi.add_apply, a2, Pi.add_apply, a3, Pi.add_apply, a4, a5, a6, h4]
  rfl

omit [IsProbabilityMeasure P] in
theorem re_condExp_nonneg {Z : Ω → ℂ} (hZ : Integrable Z P) (h : ∀ x, 0 ≤ (Z x).re) :
    ∀ᵐ x ∂P, 0 ≤ (condExp G P Z x).re := by
  have h1 := Complex.reCLM.comp_condExp_comm (m := G) hZ
  have h2 : 0 ≤ᵐ[P] condExp G P (Complex.reCLM ∘ Z) := condExp_nonneg (ae_of_all _ h)
  filter_upwards [h1, h2] with x a1 a2
  exact a2.trans (le_of_eq a1.symm)

/-- **The mean of a sum.** -/
theorem mean_add (hG : G ≤ mΩ) {X Y V₁ V₂ V₃ a b c : Ω → ℝ} (h1 : NorM P G E X V₁ a) (h2 : NorM P G E Y V₂ b)
    (h3 : NorM P G E (fun x => X x + Y x) V₃ c) (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    ∀ᵐ x ∂P, x ∈ E → c x = a x + b x := by
  have ha := h1.1.mono hG le_rfl
  have hb := h2.1.mono hG le_rfl
  have mX : AEMeasurable (fun x => X x - a x) P := hX.sub ha.aemeasurable
  have mY : AEMeasurable (fun x => Y x - b x) P := hY.sub hb.aemeasurable
  have k1 := norM_sub h1 hX mX h1.1 (ae_of_all _ fun x => by ring)
  have k2 := norM_sub h2 hY mY h2.1 (ae_of_all _ fun x => by ring)
  have k3 := norM_sub (Y' := fun x => (X x - a x) + (Y x - b x)) h3 (hX.add hY) (mX.add mY) (h1.1.add h2.1)
    (ae_of_all _ fun x => by show X x + Y x = _ + (a x + b x); ring)
  have key : ∀ (t s : ℝ), s = 1 ∨ s = -1 → ∀ᵐ x ∂P, x ∈ E →
      s * (Real.exp (-(t ^ 2 * V₃ x / 2)) * Real.sin (t * (c x - (a x + b x)))) ≤ t ^ 2 * ((V₁ x + V₂ x) / 2) := by
    intro t s hs
    have i1 := integrable_cis mX t
    have i2 := integrable_cis mY t
    have i3 : Integrable (fun x => cis (t * ((X x - a x) + (Y x - b x)))) P := integrable_cis (mX.add mY) t
    let A : ℂ := -1 - s * Complex.I
    let C : ℂ := s * Complex.I
    have hc := condExp_comb hG i1 i2 i3 A C
    have hZ : Integrable (fun x => 2 + A * cis (t * (X x - a x)) + A * cis (t * (Y x - b x)) +
        C * cis (t * ((X x - a x) + (Y x - b x)))) P :=
      (((integrable_const _).add (i1.const_mul A)).add (i2.const_mul A)).add (i3.const_mul C)
    have hp := re_condExp_nonneg (G := G) hZ fun x => by
      set α := t * (X x - a x)
      set β := t * (Y x - b x)
      have e : t * ((X x - a x) + (Y x - b x)) = α + β := by simp only [α, β]; ring
      rw [e]
      simp only [A, C, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
        Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_im,
        Complex.re_ofNat, cis_re, cis_im, Real.sin_add]
      have c1 := Real.cos_le_one α
      have c2 := Real.cos_le_one β
      have c3 := Real.neg_one_le_sin α
      have c4 := Real.sin_le_one α
      have c5 := Real.neg_one_le_sin β
      have c6 := Real.sin_le_one β
      rcases hs with rfl | rfl
      · nlinarith [mul_nonneg (sub_nonneg.2 c4) (sub_nonneg.2 c2), mul_nonneg (sub_nonneg.2 c6) (sub_nonneg.2 c1),
          mul_nonneg (by linarith : 0 ≤ 1 + Real.sin α) (sub_nonneg.2 c2),
          mul_nonneg (by linarith : 0 ≤ 1 + Real.sin β) (sub_nonneg.2 c1)]
      · nlinarith [mul_nonneg (sub_nonneg.2 c4) (sub_nonneg.2 c2), mul_nonneg (sub_nonneg.2 c6) (sub_nonneg.2 c1),
          mul_nonneg (by linarith : 0 ≤ 1 + Real.sin α) (sub_nonneg.2 c2),
          mul_nonneg (by linarith : 0 ≤ 1 + Real.sin β) (sub_nonneg.2 c1)]
    filter_upwards [hc, hp, k1.2 t, k2.2 t, k3.2 t] with x b1 b2 b3 b4 b5 hx
    rw [b1, b3 hx, b4 hx, b5 hx, cg_eq, cg_eq, cg_eq] at b2
    simp only [A, C, sub_self, mul_zero, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.mul_im, Complex.re_ofNat, cis_re, cis_im, Real.cos_zero, Real.sin_zero] at b2
    have b6 := Real.add_one_le_exp (-(t ^ 2 * V₁ x / 2))
    have b7 := Real.add_one_le_exp (-(t ^ 2 * V₂ x / 2))
    have e : t * (c x - (a x + b x)) = t * (c x - (a + b) x) := rfl
    rw [e]
    nlinarith
  have k4 := ae_all_iff.2 fun k : ℕ => key (1 / ((k : ℝ) + 1)) 1 (Or.inl rfl)
  have k5 := ae_all_iff.2 fun k : ℕ => key (1 / ((k : ℝ) + 1)) (-1) (Or.inr rfl)
  filter_upwards [k4, k5] with x b1 b2 hx
  have h := eq_zero_of_small (δ := c x - (a x + b x)) (A := (V₁ x + V₂ x) / 2) (B := V₃ x) fun k => by
    have b3 := b1 k hx
    have b4 := b2 k hx
    refine le_trans (le_of_eq ?_) (?_ : |Real.exp (-((1 / ((k : ℝ) + 1)) ^ 2 * V₃ x / 2)) *
      Real.sin (1 / ((k : ℝ) + 1) * (c x - (a x + b x)))| ≤ _)
    · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  linarith

/-- **The mean does not depend on the σ-algebra** if the variance is the same. -/
theorem mean_eq (hLH : L ≤ H) (hH : H ≤ mΩ) (hE : MeasurableSet[L] E) {Y V a b : Ω → ℝ} (hY : AEMeasurable Y P)
    (h1 : NorM P L E Y V a) (h2 : NorM P H E Y V b) (hV : Measurable[L] V) : ∀ᵐ x ∂P, x ∈ E → b x = a x := by
  have hd : Measurable fun x => b x - a x := (h2.1.mono hH le_rfl).sub (h1.1.mono (hLH.trans hH) le_rfl)
  have key : ∀ (Λ k : ℕ), ∀ᵐ x ∂P, x ∈ E ∩ {x | V x ≤ Λ} → Real.cos (1 / ((k : ℝ) + 1) * (b x - a x)) = 1 := by
    intro Λ k
    set t : ℝ := 1 / ((k : ℝ) + 1)
    set C : Set Ω := E ∩ {x | V x ≤ Λ}
    have hC : MeasurableSet[L] C := MeasurableSet.inter hE (hV measurableSet_Iic)
    have hCm : MeasurableSet C := hH _ (hLH _ hC)
    have h3 := integral_cis_diff hLH hH hC hY h1.1 hV (w := V) (b := b) (Λ := Λ) t (ae_of_all _ fun x hx => hx.2)
      ((h1.2 t).mono fun x hx hxC => hx hxC.1) ((h2.2 t).mono fun x hx hxC => hx hxC.1)
    simp only [sub_self, mul_zero, zero_div, Real.exp_zero, Complex.ofReal_one, mul_one] at h3
    have i1 : Integrable (fun x => cis (t * (b x - a x))) (P.restrict C) := (integrable_cis hd.aemeasurable t).restrict
    have h4 : ∫ x in C, Real.cos (t * (b x - a x)) ∂P = P.real C := by
      have h5 := Complex.reCLM.integral_comp_comm i1
      rw [h3] at h5
      simp only [Complex.reCLM_apply, cis_re, Complex.ofReal_re] at h5
      exact h5
    have i2 : Integrable (fun x => Real.cos (t * (b x - a x))) (P.restrict C) := by
      have := i1.re
      refine this.congr (ae_of_all _ fun x => ?_)
      exact cis_re _
    have h5 : ∫ x in C, (1 - Real.cos (t * (b x - a x))) ∂P = 0 := by
      rw [integral_sub (integrable_const _) i2, h4, setIntegral_const, smul_eq_mul, mul_one, sub_self]
    have h6 := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x => sub_nonneg.2 (Real.cos_le_one _))
      ((integrable_const _).sub i2)).1 h5
    filter_upwards [(ae_restrict_iff' hCm).1 h6] with x hx hxC
    have := hx hxC
    simp only [Pi.zero_apply] at this
    linarith
  filter_upwards [ae_all_iff.2 fun Λ => ae_all_iff.2 (key Λ)] with x hx hxE
  obtain ⟨Λ, hΛ⟩ := exists_nat_ge (V x)
  obtain ⟨k, hk⟩ := exists_nat_gt |b x - a x|
  have h3 := hx Λ k ⟨hxE, hΛ⟩
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h4 : |1 / ((k : ℝ) + 1) * (b x - a x)| < 1 := by
    rw [abs_mul, abs_of_pos (by positivity), one_div, inv_mul_lt_iff₀ hk1]
    linarith
  have h5 := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [(abs_lt.1 h4).1, Real.pi_gt_three])
    (by linarith [(abs_lt.1 h4).2, Real.pi_gt_three])).1 h3
  rcases mul_eq_zero.1 h5 with h6 | h6
  · exact absurd h6 (by positivity)
  · linarith

end IGBlueprint.Lib.N30_5FinMk
