import IGBlueprint.Lib.N25_1FinGreen
import IGBlueprint.Lib.N26_1FinField
import IGBlueprint.Lib.N30_2FinProp

/-!
# Node 30.4: a Green field on a window is read from its restriction

The field `h` lives on `U`, its Green form is that of a smaller window `W`. `char_split`: how a character reacts to a
Laplacian supported in the domain. `char_null`: a bounded weight with conditional mean zero given the field on `W` is
orthogonal to all characters of `h`. `cond_eq`: the conditional means given `h` and given its restriction to `W` agree.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped Real RealInnerProductSpace ENNReal

namespace IGBlueprint.Lib.N30_4FinOwL

open IGBlueprint LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm LQGMetric.MarkovExt LQGMetric.MarkovGerm N25_1Fin

/-- A compactly supported smooth function of a smaller window. -/
def wide {A U : Window} (hA : A ≤ U) (f : zsSub (A : Set ℂ)) : zsSub (U : Set ℂ) :=
  ⟨f.1, f.2.1, f.2.2.1, f.2.2.2.trans hA⟩

/-- A character moved by a Laplacian which is supported in the domain. -/
theorem char_split {U A : Window} (hAU : A ≤ U) (hA : ZBAdmissible A) {M : Fld U}
    (hM : HarmonicDist M (points A)) {μ : Measure (Fld U)}
    (hc : ∀ φ : Test U, ∫ h, cis (h φ) ∂μ = charGaussian (M φ) (greenCov (points A) φ φ))
    (f : zsSub (A : Set ℂ)) (χ : Test U) :
    ∫ h, cis (h (χ + cmTestOn (wide hAU f))) ∂μ =
      ((Real.exp (-(‖gd (up f)‖ ^ 2 / 2) - ∫ z, χ z * f.1 z) : ℝ) : ℂ) * ∫ h, cis (h χ) ∂μ := by
  have h0 : M (cmTestOn (wide hAU f)) = 0 := N30_2Fin.HD.lap A.isOpen hM _ f.2.2.2
  have h1 : greenCov (points A) (χ + cmTestOn (wide hAU f) : Test U) (χ + cmTestOn (wide hAU f) : Test U) =
      greenCov (points A) χ χ + 2 * (∫ w, χ w * f.1 w) + ‖gd (up f)‖ ^ 2 := by
    have e1 : ((χ + cmTestOn (wide hAU f) : Test U) : ℂ → ℝ) = (extC U χ + cmTest (zsTest f.2) : TestC) :=
      funext fun w => by
        show χ w + cmTest (zsTest f.2) w = extC U χ w + cmTest (zsTest f.2) w
        rw [coe_extC]
    have e2 : (χ : ℂ → ℝ) = extC U χ := (coe_extC _).symm
    rw [e1, e2]
    exact greenCov_add_lap hA (extC U χ) f
  rw [hc, hc, h1, map_add, h0, charGaussian_split, cis_zero, one_mul]

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem norm_cis_sub_one_sq (x : ℝ) : ‖cis x - 1‖ ^ 2 = 2 - 2 * (cis x).re := by
  have h1 : (cis x).re ^ 2 + (cis x).im ^ 2 = 1 := by
    have := norm_cis x
    rw [← Complex.sq_norm_sub_sq_re (cis x), this]; ring
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  linarith

/-- A character with mean `exp (-v/2)` is close to one. -/
theorem int_cis_near {X : Ω → ℝ} (hX : Measurable X) {v ε : ℝ} (hε : 0 < ε)
    (hc : ∫ x, cis (X x) ∂P = egau v) :
    ∫ x, ‖cis (X x) - 1‖ ∂P ≤ ε + (2 - 2 * Real.exp (-(v / 2))) / ε := by
  have hi : Integrable (fun x => cis (X x)) P := integrable_cis hX.aemeasurable
  have hre : ∫ x, (cis (X x)).re ∂P = Real.exp (-(v / 2)) := by
    have h2 := integral_re hi
    rw [hc] at h2
    exact h2
  have i1 : Integrable (fun x => (cis (X x)).re) P := hi.re
  have i2 : Integrable (fun x => 2 - 2 * (cis (X x)).re) P := (integrable_const _).sub (i1.const_mul 2)
  have h1 : ∫ x, (ε + (2 - 2 * (cis (X x)).re) / ε) ∂P = ε + (2 - 2 * Real.exp (-(v / 2))) / ε := by
    rw [integral_add (integrable_const _) (i2.div_const _), integral_div, integral_sub (integrable_const _)
      (i1.const_mul 2), integral_const_mul, hre]
    simp
  rw [← h1]
  refine integral_mono (hi.sub (integrable_const _)).norm ((integrable_const _).add (i2.div_const _)) fun x => ?_
  show ‖cis (X x) - 1‖ ≤ ε + (2 - 2 * (cis (X x)).re) / ε
  rw [← norm_cis_sub_one_sq]
  set a := ‖cis (X x) - 1‖ with ha
  have ha0 : 0 ≤ a := norm_nonneg _
  rw [← sub_nonneg]
  have : ε + a ^ 2 / ε - a = ((ε - a) ^ 2 + ε * a) / ε := by field_simp; ring
  rw [this]; positivity

variable {U W : Window} {M₀ : Fld U} {h : Ω → Fld U}

/-- The Laplacian of a function of `W` is read by the restriction to `W`. -/
theorem restrict_wide (hWU : W ≤ U) (g : Fld U) (f : zsSub (W : Set ℂ)) :
    restrictField W g (cmTestOn f) = g (cmTestOn (wide hWU f)) := by
  have hs : tsupport (cmTest (zsTest f.2) : ℂ → ℝ) ⊆ points W := (tsupport_cmTest_subset f.2).trans f.2.2.2
  exact fld_apply_cut hWU g (cmTestOn (wide hWU f)) hs

/-- **Weights with mean zero given the field on `W` are orthogonal to the characters of the field.** -/
theorem char_null (hWU : W ≤ U) (hW : ZBAdmissible W) (hM : HarmonicDist M₀ (points W)) (hh : Measurable h)
    (hc : ∀ φ : Test U, ∫ x, cis (h x φ) ∂P = charGaussian (M₀ φ) (greenCov (points W) φ φ))
    {u : Ω → ℝ} (hu : Integrable u P) (hu2 : ∀ᵐ x ∂P, |u x| ≤ 2)
    (h0 : P[u | observed fun x => restrictField W (h x)] =ᵐ[P] 0) (φ : Test U) :
    ∫ x, (u x : ℂ) * cis (h x φ) ∂P = 0 := by
  have hh' : Measurable fun x => restrictField W (h x) := (N2_3R.measurable_restrictField hWU).comp hh
  have hev : ∀ φ : Test U, Measurable fun x => h x φ := fun φ => (measurable_distOn_apply φ).comp hh
  have huc : Integrable (fun x => (u x : ℂ)) P := hu.ofReal
  have hbd : ∀ F : Ω → ℝ, Measurable F → Integrable (fun x => (u x : ℂ) * cis (F x)) P := fun F hF => by
    simp_rw [mul_comm (_ : ℂ) (cis _)]
    exact huc.bdd_mul (measurable_cis.comp hF).aestronglyMeasurable (ae_of_all _ fun x => (norm_cis _).le)
  obtain ⟨g, hg⟩ := exists_seq_rg (rv_mem W (extC U φ))
  let ψ : ℕ → Test U := fun n => cmTestOn (wide hWU (g n))
  let v : ℕ → ℝ := fun n => ‖rv W (extC U φ) - gd (up (g n))‖ ^ 2
  have hv : Tendsto v atTop (𝓝 0) := by
    have h1 := ((tendsto_const_nhds (x := rv W (extC U φ))).sub hg).norm.pow 2
    simpa using h1
  -- the approximating characters are read on `W`
  have hz : ∀ n, ∫ x, (u x : ℂ) * cis (h x (ψ n)) ∂P = 0 := fun n => by
    have e1 : ∀ x, h x (ψ n) = restrictField W (h x) (cmTestOn (g n)) := fun x =>
      (restrict_wide hWU (h x) (g n)).symm
    have hme : Measurable[observed fun x => restrictField W (h x)] fun x => cis (h x (ψ n)) := by
      simp only [e1]
      exact measurable_cis.comp ((measurable_distOn_apply _).comp (comap_measurable _))
    have h1 := integral_mul_const_mean (P := P) (c := 0) hh'.comap_le hme.stronglyMeasurable.aestronglyMeasurable
      (C := 1) (fun x => (norm_cis _).le) huc fun B hB => by
        have h2 : ∫ x in B, u x ∂P = 0 := by
          refine (setIntegral_condExp hh'.comap_le hu hB).symm.trans
            ((integral_congr_ae (ae_restrict_of_ae h0)).trans ?_)
          simp
        have h3 : ∫ x in B, (u x : ℂ) ∂P = ((∫ x in B, u x ∂P : ℝ) : ℂ) := integral_ofReal
        rw [h3, h2]; simp
    rw [mul_zero] at h1
    rw [← h1]
    exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  -- the difference is close to its mean
  have hd : ∀ n, ∫ x, cis (h x (φ - ψ n) - M₀ φ) ∂P = egau (v n) := fun n => by
    have h1 : M₀ (φ - ψ n) = M₀ φ := by
      have : M₀ (ψ n) = 0 := N30_2Fin.HD.lap W.isOpen hM _ (g n).2.2.2
      rw [map_sub, this, sub_zero]
    have h2 : greenCov (points W) (φ - ψ n : Test U) (φ - ψ n : Test U) = v n := by
      have e2 : ((φ - ψ n : Test U) : ℂ → ℝ) = extC U (φ - ψ n) := (coe_extC _).symm
      have e3 : extC U (ψ n) = cmTest (zsTest (g n).2) := by ext z; rw [coe_extC]; rfl
      rw [e2]
      refine (norm_rv_sq hW _).symm.trans ?_
      rw [extC_sub, rv_sub hW, e3, rv_lap hW]
    have h3 : ∀ x, cis (h x (φ - ψ n) - M₀ φ) = cis (h x (φ - ψ n)) * cis (-M₀ φ) := fun x => by
      rw [sub_eq_add_neg, cis_add]
    simp_rw [h3]
    rw [integral_mul_const, hc, h1, h2]
    unfold charGaussian cis egau
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hle : ∀ ε : ℝ, 0 < ε → ∀ n, ‖∫ x, (u x : ℂ) * cis (h x φ) ∂P‖ ≤
      2 * (ε + (2 - 2 * Real.exp (-(v n / 2))) / ε) := fun ε hε n => by
    have hXm : Measurable fun x => h x (φ - ψ n) - M₀ φ := (hev _).sub_const _
    have h1 : ∫ x, (u x : ℂ) * cis (h x φ) ∂P =
        ∫ x, ((u x : ℂ) * cis (h x φ) - (u x : ℂ) * cis (h x (ψ n)) * cis (M₀ φ)) ∂P := by
      rw [integral_sub (hbd _ (hev _)) ((hbd _ (hev _)).mul_const _), integral_mul_const, hz, zero_mul, sub_zero]
    rw [h1]
    have i3 : Integrable (fun x => ‖cis (h x (φ - ψ n) - M₀ φ) - 1‖) P :=
      ((integrable_cis hXm.aemeasurable).sub (integrable_const _)).norm
    refine (norm_integral_le_of_norm_le (i3.const_mul 2) ?_).trans ?_
    · filter_upwards [hu2] with x hx
      have e1 : (u x : ℂ) * cis (h x φ) - (u x : ℂ) * cis (h x (ψ n)) * cis (M₀ φ) =
          (u x : ℂ) * ((cis (h x (ψ n)) * cis (M₀ φ)) * (cis (h x (φ - ψ n) - M₀ φ) - 1)) := by
        have e2 : cis (h x φ) = cis (h x (ψ n)) * cis (M₀ φ) * cis (h x (φ - ψ n) - M₀ φ) := by
          rw [← cis_add, ← cis_add, map_sub]; congr 1; ring
        rw [e2]; ring
      rw [e1, norm_mul, norm_mul, norm_mul, norm_cis, norm_cis, one_mul, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (int_cis_near hXm hε (hd n)) zero_le_two
  have hle2 : ∀ ε : ℝ, 0 < ε → ‖∫ x, (u x : ℂ) * cis (h x φ) ∂P‖ ≤ 2 * ε := fun ε hε => by
    have h1 : Tendsto (fun n => 2 * (ε + (2 - 2 * Real.exp (-(v n / 2))) / ε)) atTop
        (𝓝 (2 * (ε + (2 - 2 * Real.exp (-(0 / 2))) / ε))) := by
      refine (((tendsto_const_nhds.sub (((Real.continuous_exp.tendsto _).comp
        (hv.div_const 2).neg).const_mul 2)).div_const ε).const_add ε).const_mul 2
    refine (ge_of_tendsto' h1 (hle ε hε)).trans (le_of_eq ?_)
    simp
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  have := hle2 (ε / 2) (by positivity)
  linarith

section Cond

variable {Ω : Type} {G H : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The conditional probability given a smaller σ-algebra is the one given a larger one, if the difference is null. -/
theorem cp_eq (hGH : G ≤ H) (hH : H ≤ mΩ) {D : Set Ω} (hD : MeasurableSet D)
    (h : ∀ u : Ω → ℝ, Integrable u P → (∀ᵐ x ∂P, |u x| ≤ 2) → P[u | G] =ᵐ[P] 0 → P[u | H] =ᵐ[P] 0) :
    cp H P D =ᵐ[P] cp G P D := by
  have hDi : Integrable (D.indicator fun _ => (1 : ℝ)) P := ind_int hD
  have h1 : P[(D.indicator fun _ => (1 : ℝ)) - cp G P D | G] =ᵐ[P] 0 := by
    have a2 : P[cp G P D | G] = cp G P D :=
      condExp_of_stronglyMeasurable (hGH.trans hH) stronglyMeasurable_condExp (cp_int D)
    refine (condExp_sub hDi (cp_int (m := G) (P := P) D) G).trans (ae_of_all _ fun x => ?_)
    rw [Pi.sub_apply, a2]
    exact sub_self _
  have h2 := h _ (hDi.sub (cp_int (m := G) D)) (by
    filter_upwards [ind_bd (P := P) D, cp_bd (m := G) (P := P) D] with x a b
    exact (abs_sub _ _).trans (by linarith)) h1
  have a2 : P[cp G P D | H] = cp G P D :=
    condExp_of_stronglyMeasurable hH (stronglyMeasurable_condExp.mono hGH) (cp_int D)
  filter_upwards [h2, condExp_sub hDi (cp_int (m := G) (P := P) D) H] with x b1 b2
  rw [b1, Pi.sub_apply, a2] at b2
  exact (sub_eq_zero.1 b2.symm)

end Cond

/-- **The field on `W` is as good as the field.** -/
theorem cond_eq (hWU : W ≤ U) (hW : ZBAdmissible W) (hM : HarmonicDist M₀ (points W)) (hh : Measurable h)
    (hc : ∀ φ : Test U, ∫ x, cis (h x φ) ∂P = charGaussian (M₀ φ) (greenCov (points W) φ φ))
    {D : Set Ω} (hD : MeasurableSet D) :
    cp (observed h) P D =ᵐ[P] cp (observed fun x => restrictField W (h x)) P D := by
  refine cp_eq (measurable_iff_comap_le.1 ((N2_3R.measurable_restrictField hWU).comp (comap_measurable h)))
    hh.comap_le hD fun u hu hu2 h0 => ?_
  exact condExp_zero_of_char hh (fun (φ : Test U) g => cis (g φ))
    (fun φ => measurable_cis.comp (measurable_distOn_apply φ)) (fun φ g => (norm_cis _).le)
    (fun μ ν _ _ he => N21_2Fin.finite_law_fld he) hu fun φ => char_null hWU hW hM hh hc hu hu2 h0 φ

end IGBlueprint.Lib.N30_4FinOwL
