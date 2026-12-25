import Mathlib

/-!
# Weighting by the exponential of a conditionally Gaussian variable

If `(X, Y)` is Gaussian given `G`, then under the measure with density `exp (Y - a)` the variable
`X` is Gaussian given `G` with the same variance, and its mean is moved by the covariance.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Complex
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV.R4A

/-- A measure on the plane with a Gaussian characteristic function has the expected exponential
moments. -/
theorem integral_exp_of_charFun_gauss (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    {M1 M2 V11 V12 V22 : ℝ}
    (hcf : ∀ s t : ℝ, ∫ p, cexp (I * (s * p.1 + t * p.2)) ∂μ
      = cexp (I * (s * M1 + t * M2) - (s ^ 2 * V11 + 2 * s * t * V12 + t ^ 2 * V22 : ℝ) / 2)) :
    ∫ p, cexp (I * p.1 + p.2) ∂μ = cexp (I * (M1 + V12) - V11 / 2) * cexp (M2 + V22 / 2) := by
  have hq : ∀ s t : ℝ, 0 ≤ s ^ 2 * V11 + 2 * s * t * V12 + t ^ 2 * V22 := fun s t => by
    have h1 : ‖∫ p, cexp (I * (s * p.1 + t * p.2)) ∂μ‖ ≤ 1 := by
      refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun p => ?_)).trans
        (by simp)
      rw [show I * (s * p.1 + t * p.2 : ℂ) = ((s * p.1 + t * p.2 : ℝ) : ℂ) * I by
        push_cast; ring, norm_exp_ofReal_mul_I]
    rw [hcf, norm_exp] at h1
    have h2 := Real.exp_le_one_iff.1 h1
    have h3 : (I * (s * M1 + t * M2) - (s ^ 2 * V11 + 2 * s * t * V12 + t ^ 2 * V22 : ℝ) / 2 : ℂ).re
        = -(s ^ 2 * V11 + 2 * s * t * V12 + t ^ 2 * V22) / 2 := by
      simp [← ofReal_pow]
      ring
    rw [h3] at h2
    linarith
  have h11 : 0 ≤ V11 := by simpa using hq 1 0
  set a := Real.sqrt V11 with ha
  have ha2 : a ^ 2 = V11 := Real.sq_sqrt h11
  set b := V12 / a with hb
  have hab : a * b = V12 := by
    rcases eq_or_ne a 0 with h | h
    · have hV : V11 = 0 := by rw [← ha2, h]; ring
      have h12 : V12 = 0 := by
        by_contra hne
        have := hq (-(V22 + 1) / (2 * V12)) 1
        rw [hV] at this
        have e : 2 * (-(V22 + 1) / (2 * V12)) * 1 * V12 = -(V22 + 1) := by field_simp
        rw [e] at this
        linarith
      rw [h, h12, zero_mul]
    · rw [hb]; field_simp
  have hc0 : 0 ≤ V22 - b ^ 2 := by
    rcases eq_or_ne a 0 with h | h
    · have : b = 0 := by rw [hb, h, div_zero]
      have h22 : 0 ≤ V22 := by simpa using hq 0 1
      simpa [this] using h22
    · have h1 := hq (-b / a) 1
      have e : (-b / a) ^ 2 * V11 + 2 * (-b / a) * 1 * V12 + 1 ^ 2 * V22 = V22 - b ^ 2 := by
        rw [← ha2, ← hab]; field_simp; ring
      linarith
  set c := Real.sqrt (V22 - b ^ 2) with hc
  have hc2 : c ^ 2 = V22 - b ^ 2 := Real.sq_sqrt hc0
  set γ : Measure ℝ := gaussianReal 0 1 with hγ
  set T : ℝ × ℝ → ℝ × ℝ := fun q => (M1 + a * q.1, M2 + b * q.1 + c * q.2) with hT
  have hTm : Measurable T := by fun_prop
  have hgauss : ∀ z : ℂ, ∫ x : ℝ, cexp (z * x) ∂γ = cexp (z ^ 2 / 2) := fun z => by
    have := complexMGF_id_gaussianReal (μ := 0) (v := 1) z
    simpa [complexMGF, hγ] using this
  have hmap : ∀ u v : ℂ, ∫ p, cexp (u * p.1 + v * p.2) ∂((γ.prod γ).map T)
      = cexp (u * M1 + v * M2) * (cexp ((u * a + v * b) ^ 2 / 2) * cexp ((v * c) ^ 2 / 2)) := by
    intro u v
    rw [integral_map hTm.aemeasurable (by fun_prop)]
    have e : ∀ q : ℝ × ℝ, cexp (u * (T q).1 + v * (T q).2)
        = cexp (u * M1 + v * M2) * (cexp ((u * a + v * b) * q.1) * cexp ((v * c) * q.2)) := by
      intro q
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [hT]
      push_cast
      ring
    simp_rw [e]
    rw [integral_const_mul, integral_prod_mul (fun x : ℝ => cexp ((u * a + v * b) * x))
      (fun x : ℝ => cexp ((v * c) * x)), hgauss, hgauss]
  have hμ : μ = (γ.prod γ).map T := by
    set e := (MeasurableEquiv.toLp 2 (ℝ × ℝ)) with he
    have key : μ.map e = ((γ.prod γ).map T).map e := by
      refine Measure.ext_of_charFun (funext fun w => ?_)
      rw [charFun_apply, charFun_apply, integral_map_equiv, integral_map_equiv]
      have e1 : ∀ p : ℝ × ℝ, cexp ((inner ℝ (e p) w : ℂ) * I)
          = cexp (I * w.ofLp.1 * p.1 + I * w.ofLp.2 * p.2) := by
        intro p
        congr 1
        rw [show inner ℝ (e p) w = p.1 * w.ofLp.1 + p.2 * w.ofLp.2 by
          simp [he, WithLp.prod_inner_apply, mul_comm]]
        push_cast
        ring
      simp_rw [e1]
      rw [hmap]
      have e2 : ∀ p : ℝ × ℝ, cexp (I * w.ofLp.1 * p.1 + I * w.ofLp.2 * p.2)
          = cexp (I * (w.ofLp.1 * p.1 + w.ofLp.2 * p.2)) := fun p => by
        congr 1; ring
      simp_rw [e2]
      rw [hcf, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have h1 : (a : ℂ) ^ 2 = V11 := by exact_mod_cast ha2
      have h2 : (a : ℂ) * b = V12 := by exact_mod_cast hab
      have h3 : (c : ℂ) ^ 2 = V22 - (b : ℂ) ^ 2 := by exact_mod_cast hc2
      push_cast
      linear_combination (w.ofLp.1 ^ 2 / 2 : ℂ) * h1 + (w.ofLp.1 * w.ofLp.2 : ℂ) * h2
        + (w.ofLp.2 ^ 2 / 2 : ℂ) * h3 - ((w.ofLp.1 * a + w.ofLp.2 * b) ^ 2 / 2
          + (w.ofLp.2 * c) ^ 2 / 2 : ℂ) * I_sq
    have := congrArg (fun ν => ν.map e.symm) key
    simpa [MeasurableEquiv.map_symm_map] using this
  rw [hμ, show (fun p : ℝ × ℝ => cexp (I * p.1 + p.2)) = fun p => cexp (I * p.1 + 1 * p.2) by
    simp, hmap, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have h1 : (a : ℂ) ^ 2 = V11 := by exact_mod_cast ha2
  have h2 : (a : ℂ) * b = V12 := by exact_mod_cast hab
  have h3 : (c : ℂ) ^ 2 = V22 - (b : ℂ) ^ 2 := by exact_mod_cast hc2
  linear_combination (-1 / 2 : ℂ) * h1 + I * h2 + (1 / 2 : ℂ) * h3 + ((a : ℂ) ^ 2 / 2) * I_sq

/-- The joint exponential moment given `σ(D)`, from the joint characteristic function. -/
theorem condExp_exp_of_condCharFun {Ω β : Type*} [m0 : MeasurableSpace Ω] [mβ : MeasurableSpace β]
    (P : Measure Ω) [IsProbabilityMeasure P] {D : Ω → β} (hD : Measurable D)
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) {M1 M2 V11 V12 V22 : Ω → ℝ}
    (hcf : ∀ s t : ℝ,
      P[fun ω => cexp (I * (s * X ω + t * Y ω)) | mβ.comap D] =ᵐ[P] fun ω =>
        cexp (I * (s * M1 ω + t * M2 ω)
          - (s ^ 2 * V11 ω + 2 * s * t * V12 ω + t ^ 2 * V22 ω : ℝ) / 2))
    (hint : Integrable (fun ω => Real.exp (Y ω)) P) :
    P[fun ω => cexp (I * X ω + Y ω) | mβ.comap D] =ᵐ[P] fun ω =>
      cexp (I * (M1 ω + V12 ω) - V11 ω / 2) * cexp (M2 ω + V22 ω / 2) := by
  set Z : Ω → ℝ × ℝ := fun ω => (X ω, Y ω) with hZ
  have hZm : Measurable Z := hX.prodMk hY
  set κ := condDistrib Z D P with hκ
  have hch : ∀ᵐ ω ∂P, ∀ q : ℚ × ℚ,
      ∫ p, cexp (I * ((q.1 : ℝ) * p.1 + (q.2 : ℝ) * p.2)) ∂κ (D ω)
        = cexp (I * ((q.1 : ℝ) * M1 ω + (q.2 : ℝ) * M2 ω)
          - (((q.1 : ℝ)) ^ 2 * V11 ω + 2 * (q.1 : ℝ) * (q.2 : ℝ) * V12 ω
            + (q.2 : ℝ) ^ 2 * V22 ω : ℝ) / 2) := by
    refine ae_all_iff.2 fun q => ?_
    set f : ℝ × ℝ → ℂ := fun p => cexp (I * ((q.1 : ℝ) * p.1 + (q.2 : ℝ) * p.2)) with hf
    have hfc : Continuous f := by fun_prop
    have hfi : Integrable (fun ω => f (Z ω)) P := by
      refine Integrable.of_bound (hfc.measurable.comp hZm).aestronglyMeasurable 1
        (ae_of_all _ fun ω => ?_)
      rw [hf]
      dsimp only
      rw [show I * (((q.1 : ℝ) : ℂ) * ((Z ω).1 : ℂ) + ((q.2 : ℝ) : ℂ) * ((Z ω).2 : ℂ))
        = (((q.1 : ℝ) * (Z ω).1 + (q.2 : ℝ) * (Z ω).2 : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I]
    have h1 := condExp_ae_eq_integral_condDistrib hD hZm.aemeasurable
      hfc.stronglyMeasurable hfi
    filter_upwards [h1, hcf q.1 q.2] with ω h1 h2
    exact h1.symm.trans h2
  have hbig : Integrable (fun ω => cexp (I * X ω + Y ω)) P := by
    refine hint.mono' (by fun_prop) (ae_of_all _ fun ω => ?_)
    simp [Complex.norm_exp]
  set g : ℝ × ℝ → ℂ := fun p => cexp (I * p.1 + p.2) with hg
  have hgc : Continuous g := by fun_prop
  have h2 := condExp_ae_eq_integral_condDistrib hD hZm.aemeasurable hgc.stronglyMeasurable
    (show Integrable (fun ω => g (Z ω)) P from hbig)
  filter_upwards [hch, h2] with ω hω h2
  refine h2.trans ?_
  refine integral_exp_of_charFun_gauss (κ (D ω)) fun s t => ?_
  have hL : Continuous fun q : ℝ × ℝ => ∫ p, cexp (I * (q.1 * p.1 + q.2 * p.2)) ∂κ (D ω) := by
    refine continuous_of_dominated (bound := fun _ => 1) (fun q => by fun_prop)
      (fun q => ae_of_all _ fun p => ?_) (integrable_const _) (ae_of_all _ fun p => by fun_prop)
    rw [show I * (q.1 * p.1 + q.2 * p.2 : ℂ) = ((q.1 * p.1 + q.2 * p.2 : ℝ) : ℂ) * I by
      push_cast; ring, norm_exp_ofReal_mul_I]
  have hR : Continuous fun q : ℝ × ℝ => cexp (I * (q.1 * M1 ω + q.2 * M2 ω)
      - (q.1 ^ 2 * V11 ω + 2 * q.1 * q.2 * V12 ω + q.2 ^ 2 * V22 ω : ℝ) / 2) := by
    fun_prop
  have hd : DenseRange (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  exact congrFun (hd.equalizer hL hR (funext fun q => hω q)) (s, t)

/-- **Weighting by `exp Y`.** If `(X, Y)` is Gaussian given `σ(D)`, then under the density
`exp (Y - a)` the conditional characteristic value of `X` has its mean moved by the covariance. -/
theorem condExp_tilt_of_condCharFun {Ω β : Type*} [m0 : MeasurableSpace Ω]
    [mβ : MeasurableSpace β] (P : Measure Ω) [IsProbabilityMeasure P] {D : Ω → β}
    (hD : Measurable D) {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    {M1 M2 V11 V12 V22 : Ω → ℝ} (hM1 : Measurable[mβ.comap D] M1)
    (hV11 : Measurable[mβ.comap D] V11) (hV12 : Measurable[mβ.comap D] V12)
    (hcf : ∀ s t : ℝ,
      P[fun ω => cexp (I * (s * X ω + t * Y ω)) | mβ.comap D] =ᵐ[P] fun ω =>
        cexp (I * (s * M1 ω + t * M2 ω)
          - (s ^ 2 * V11 ω + 2 * s * t * V12 ω + t ^ 2 * V22 ω : ℝ) / 2))
    (hV : ∀ᵐ ω ∂P, 0 ≤ V11 ω)
    (hint : Integrable (fun ω => Real.exp (Y ω)) P) (a : ℝ)
    [IsFiniteMeasure (P.withDensity fun ω => ENNReal.ofReal (Real.exp (Y ω - a)))] :
    (P.withDensity fun ω => ENNReal.ofReal (Real.exp (Y ω - a)))[fun ω => cexp (I * X ω) |
        mβ.comap D] =ᵐ[P.withDensity fun ω => ENNReal.ofReal (Real.exp (Y ω - a))] fun ω =>
      cexp (I * (M1 ω + V12 ω) - V11 ω / 2) := by
  set Q := P.withDensity fun ω => ENNReal.ofReal (Real.exp (Y ω - a)) with hQ
  have hG : mβ.comap D ≤ m0 := hD.comap_le
  set c : Ω → ℂ := fun ω => cexp (I * (M1 ω + V12 ω) - V11 ω / 2) with hc
  have hcm : StronglyMeasurable[mβ.comap D] c := by
    refine Measurable.stronglyMeasurable ?_
    refine Complex.measurable_exp.comp ?_
    exact ((measurable_const.mul ((Complex.measurable_ofReal.comp hM1).add
      (Complex.measurable_ofReal.comp hV12))).sub
      ((Complex.measurable_ofReal.comp hV11).div_const _))
  have hcm0 : AEStronglyMeasurable c P := (hcm.mono hG).aestronglyMeasurable
  have hcb : ∀ᵐ ω ∂P, ‖c ω‖ ≤ 1 := by
    filter_upwards [hV] with ω hω
    rw [hc]
    dsimp only
    rw [Complex.norm_exp]
    refine Real.exp_le_one_iff.2 ?_
    simp
    linarith
  set e : Ω → ℂ := fun ω => cexp (Y ω) with he
  have hei : Integrable e P := by
    refine hint.mono' (by fun_prop) (ae_of_all _ fun ω => ?_)
    simp [he, Complex.norm_exp]
  have hcei : Integrable (fun ω => c ω * e ω) P := hei.bdd_mul hcm0 hcb
  have hXi : Integrable (fun ω => cexp (I * X ω + Y ω)) P := by
    refine hint.mono' (by fun_prop) (ae_of_all _ fun ω => ?_)
    simp [Complex.norm_exp]
  have hmain := condExp_exp_of_condCharFun P hD hX hY hcf hint
  -- the same with `X = 0`
  have h0 : P[e | mβ.comap D] =ᵐ[P] fun ω => cexp (M2 ω + V22 ω / 2) := by
    have h := condExp_exp_of_condCharFun P hD (X := fun _ => 0) measurable_const hY
      (M1 := 0) (M2 := M2) (V11 := 0) (V12 := 0) (V22 := V22) (fun s t => by
        have h := hcf 0 t
        simpa using h) hint
    simpa [he] using h
  have hpull : P[fun ω => c ω * e ω | mβ.comap D] =ᵐ[P] fun ω => c ω * P[e | mβ.comap D] ω :=
    condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ)
      hcm.aestronglyMeasurable hcei hei
  have hXQ : Integrable (fun ω => cexp (I * X ω)) Q := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun ω => ?_)
    rw [show I * (X ω : ℂ) = (X ω : ℂ) * I by ring, norm_exp_ofReal_mul_I]
  have hcQ : Integrable c Q := Integrable.of_bound ((hcm.mono hG).aestronglyMeasurable) 1
    ((withDensity_absolutelyContinuous _ _).ae_le hcb)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hG hXQ (fun s _ _ => hcQ.integrableOn)
    (fun A hA _ => ?_) hcm.aestronglyMeasurable).symm
  have hw : ∀ f : Ω → ℂ, ∫ ω in A, f ω ∂Q
      = (Real.exp (-a) : ℂ) * ∫ ω in A, f ω * e ω ∂P := by
    intro f
    rw [hQ, setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _ (hG _ hA), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), Complex.real_smul, Real.exp_sub,
      Real.exp_neg, he]
    push_cast
    ring
  rw [hw, hw]
  congr 1
  calc ∫ ω in A, c ω * e ω ∂P
      = ∫ ω in A, P[fun ω => c ω * e ω | mβ.comap D] ω ∂P := (setIntegral_condExp hG hcei hA).symm
    _ = ∫ ω in A, P[fun ω => cexp (I * X ω + Y ω) | mβ.comap D] ω ∂P := by
        refine setIntegral_congr_ae (hG _ hA) ?_
        filter_upwards [hpull, h0, hmain] with ω h1 h2 h3 _
        rw [h1, h2, h3]
    _ = ∫ ω in A, cexp (I * X ω + Y ω) ∂P := setIntegral_condExp hG hXi hA
    _ = ∫ ω in A, cexp (I * X ω) * e ω ∂P := by
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        simp only [he, Complex.exp_add]

end IGBlueprint.PrintedIV.R4A
