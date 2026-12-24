import IGBlueprint.Boundary

/-!
# Two facts on conditional expectations

A conditional mean is determined by the conditional characteristic function when the conditional variance does not
change between the two σ-algebras; and two maps which are functions of one another give the same conditional
expectations.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

open IGBlueprint

variable {Ω : Type*}

/-- The factor which turns a Gaussian characteristic function into one. -/
theorem integral_unit_of_condChar [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : MeasurableSpace Ω} (hG : G ≤ mΩ) {X m s : Ω → ℝ} (hX : Measurable[mΩ] X) (hm : Measurable[G] m)
    (hs : Measurable[G] s) {C : ℝ} (hC : ∀ ω, s ω ≤ C) (t : ℝ)
    (c : P[fun ω => cis (t * X ω)|G] =ᵐ[P] fun ω => charGaussian (t * m ω) (t ^ 2 * s ω)) :
    ∫ ω, Complex.exp (-(Complex.I * ((t * m ω : ℝ) : ℂ) - ((t ^ 2 * s ω : ℝ) : ℂ) / 2)) * cis (t * X ω) ∂P
      = 1 := by
  letI : MeasurableSpace Ω := mΩ
  set k : Ω → ℂ := fun ω => Complex.exp (-(Complex.I * ((t * m ω : ℝ) : ℂ) - ((t ^ 2 * s ω : ℝ) : ℂ) / 2))
    with hkdef
  have hk : Measurable[G] k :=
    Complex.measurable_exp.comp (((measurable_const.mul (Complex.measurable_ofReal.comp (hm.const_mul t))).sub
      ((Complex.measurable_ofReal.comp (hs.const_mul (t ^ 2))).div_const 2)).neg)
  have hkb : ∀ ω, ‖k ω‖ ≤ Real.exp (t ^ 2 * C / 2) := fun ω => by
    have hre : (-(Complex.I * ((t * m ω : ℝ) : ℂ) - ((t ^ 2 * s ω : ℝ) : ℂ) / 2)).re = t ^ 2 * s ω / 2 := by
      simp [Complex.mul_re, Complex.div_ofNat_re, ← Complex.ofReal_pow]
    rw [hkdef]
    simp only [Complex.norm_exp, hre]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left (hC ω) (sq_nonneg t)
    linarith
  have hcm : Measurable fun ω => cis (t * X ω) :=
    Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp (hX.const_mul t)).mul_const Complex.I)
  have hci : Integrable (fun ω => cis (t * X ω)) P :=
    Integrable.of_bound hcm.aestronglyMeasurable 1
      (Eventually.of_forall fun ω => (Complex.norm_exp_ofReal_mul_I _).le)
  have hksm : StronglyMeasurable[G] k := hk.stronglyMeasurable
  have hkc : Integrable (fun ω => k ω * cis (t * X ω)) P :=
    hci.bdd_mul (hksm.mono hG).aestronglyMeasurable (Eventually.of_forall hkb)
  have hpull := condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) (μ := P) (m := G)
    hksm (by simpa using hkc) hci
  have h1 : P[fun ω => k ω * cis (t * X ω)|G] =ᵐ[P] fun _ => 1 := by
    have h2 : P[fun ω => k ω * cis (t * X ω)|G] =ᵐ[P] fun ω => k ω * P[fun ω => cis (t * X ω)|G] ω := by
      simpa using hpull
    filter_upwards [h2, c] with ω a b
    rw [a, b, hkdef]
    simp only [charGaussian]
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  calc ∫ ω, k ω * cis (t * X ω) ∂P = ∫ ω, P[fun ω => k ω * cis (t * X ω)|G] ω ∂P :=
        (integral_condExp hG).symm
    _ = ∫ _, (1 : ℂ) ∂P := integral_congr_ae h1
    _ = 1 := by simp

/-- **The conditional mean is read from the conditional characteristic functions.**  If `X` is Gaussian with mean `m`
given the smaller σ-algebra and with mean `g` given the larger one, with the same variance, measurable for the
smaller one, then `g = m`. -/
theorem ae_eq_of_condChar [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G₁ G₂ : MeasurableSpace Ω} (h12 : G₁ ≤ G₂) (h2 : G₂ ≤ mΩ) {X g m s : Ω → ℝ}
    (hX : Measurable[mΩ] X) (hg : Measurable[G₂] g) (hm : Measurable[G₁] m) (hs : Measurable[G₁] s)
    {C : ℝ} (hC : ∀ ω, s ω ≤ C)
    (c1 : ∀ t : ℝ, P[fun ω => cis (t * X ω)|G₁] =ᵐ[P] fun ω => charGaussian (t * m ω) (t ^ 2 * s ω))
    (c2 : ∀ t : ℝ, P[fun ω => cis (t * X ω)|G₂] =ᵐ[P] fun ω => charGaussian (t * g ω) (t ^ 2 * s ω)) :
    g =ᵐ[P] m := by
  letI : MeasurableSpace Ω := mΩ
  have hm2 : Measurable[G₂] m := hm.mono h12 le_rfl
  have hs2 : Measurable[G₂] s := hs.mono h12 le_rfl
  have key : ∀ t : ℝ, ∀ᵐ ω ∂P, Real.cos (t * (g ω - m ω)) = 1 := fun t => by
    have e1 := integral_unit_of_condChar (h12.trans h2) hX hm hs hC t (c1 t)
    set k : Ω → ℂ := fun ω => Complex.exp (-(Complex.I * ((t * m ω : ℝ) : ℂ) - ((t ^ 2 * s ω : ℝ) : ℂ) / 2))
      with hkdef
    set u : Ω → ℂ := fun ω => cis (t * (g ω - m ω)) with hu
    have hgm : Measurable fun ω => g ω - m ω := (hg.mono h2 le_rfl).sub (hm2.mono h2 le_rfl)
    have hum : Measurable u :=
      Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp (hgm.const_mul t)).mul_const Complex.I)
    have hui : Integrable u P := Integrable.of_bound hum.aestronglyMeasurable 1
      (Eventually.of_forall fun ω => (Complex.norm_exp_ofReal_mul_I _).le)
    have hk2 : Measurable[G₂] k :=
      Complex.measurable_exp.comp (((measurable_const.mul (Complex.measurable_ofReal.comp (hm2.const_mul t))).sub
        ((Complex.measurable_ofReal.comp (hs2.const_mul (t ^ 2))).div_const 2)).neg)
    have hkb : ∀ ω, ‖k ω‖ ≤ Real.exp (t ^ 2 * C / 2) := fun ω => by
      have hre : (-(Complex.I * ((t * m ω : ℝ) : ℂ) - ((t ^ 2 * s ω : ℝ) : ℂ) / 2)).re = t ^ 2 * s ω / 2 := by
        simp [Complex.mul_re, Complex.div_ofNat_re, ← Complex.ofReal_pow]
      rw [hkdef]
      simp only [Complex.norm_exp, hre]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left (hC ω) (sq_nonneg t)
      linarith
    have hcm : Measurable fun ω => cis (t * X ω) :=
      Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp (hX.const_mul t)).mul_const Complex.I)
    have hci : Integrable (fun ω => cis (t * X ω)) P :=
      Integrable.of_bound hcm.aestronglyMeasurable 1
        (Eventually.of_forall fun ω => (Complex.norm_exp_ofReal_mul_I _).le)
    have hksm : StronglyMeasurable[G₂] k := hk2.stronglyMeasurable
    have hkc : Integrable (fun ω => k ω * cis (t * X ω)) P :=
      hci.bdd_mul (hksm.mono h2).aestronglyMeasurable (Eventually.of_forall hkb)
    have hpull := condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) (μ := P) (m := G₂)
      hksm (by simpa using hkc) hci
    have h3 : P[fun ω => k ω * cis (t * X ω)|G₂] =ᵐ[P] u := by
      have h4 : P[fun ω => k ω * cis (t * X ω)|G₂] =ᵐ[P] fun ω => k ω * P[fun ω => cis (t * X ω)|G₂] ω := by
        simpa using hpull
      filter_upwards [h4, c2 t] with ω a b
      rw [a, b, hkdef, hu]
      simp only [charGaussian, cis]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have e2 : ∫ ω, u ω ∂P = 1 := by
      rw [← integral_congr_ae h3, integral_condExp h2]
      exact e1
    have hre : ∫ ω, Real.cos (t * (g ω - m ω)) ∂P = 1 := by
      have h5 := integral_re hui
      have h6 : (fun ω => RCLike.re (u ω)) = fun ω => Real.cos (t * (g ω - m ω)) :=
        funext fun ω => Complex.exp_ofReal_mul_I_re _
      rw [h6, e2] at h5
      simpa using h5
    have hci' : Integrable (fun ω => Real.cos (t * (g ω - m ω))) P :=
      Integrable.of_bound (Real.measurable_cos.comp (hgm.const_mul t)).aestronglyMeasurable 1
        (Eventually.of_forall fun ω => Real.abs_cos_le_one _)
    have h0 : ∫ ω, (1 - Real.cos (t * (g ω - m ω))) ∂P = 0 := by
      rw [integral_sub (integrable_const _) hci', hre]
      simp
    have h7 := (integral_eq_zero_iff_of_nonneg (fun ω => sub_nonneg.2 (Real.cos_le_one _))
      ((integrable_const (1 : ℝ)).sub hci')).1 h0
    filter_upwards [h7] with ω hω
    have : 1 - Real.cos (t * (g ω - m ω)) = 0 := hω
    linarith
  have hall : ∀ᵐ ω ∂P, ∀ n : ℕ, Real.cos ((1 / ((n : ℝ) + 1)) * (g ω - m ω)) = 1 :=
    ae_all_iff.2 fun n => key _
  filter_upwards [hall] with ω hω
  obtain ⟨n, hn⟩ := exists_nat_gt |g ω - m ω|
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlt : |(1 / ((n : ℝ) + 1)) * (g ω - m ω)| < 1 := by
    rw [abs_mul, abs_of_pos (one_div_pos.2 hn1), one_div_mul_eq_div, div_lt_one hn1]
    linarith
  have hb := abs_lt.1 hlt
  have hpi := Real.two_le_pi
  have h0 := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).1 (hω n)
  have : g ω - m ω = 0 := by
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd h (one_div_pos.2 hn1).ne'
    · exact h
  linarith

/-- Two maps which are almost surely functions of one another give the same conditional expectations. -/
theorem condExp_comap_ae_eq [mΩ : MeasurableSpace Ω] {α β : Type*} {mα : MeasurableSpace α}
    {mβ : MeasurableSpace β} {P : Measure Ω} [IsFiniteMeasure P] {A : Ω → α} {Z : Ω → β}
    (hA : Measurable A) (hZ : Measurable Z) {φ : β → α} {ψ : α → β} (hφ : Measurable φ) (hψ : Measurable ψ)
    (hAZ : ∀ᵐ ω ∂P, A ω = φ (Z ω)) (hZA : ∀ᵐ ω ∂P, Z ω = ψ (A ω))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : Ω → E} (hf : Integrable f P) :
    P[f | mβ.comap Z] =ᵐ[P] P[f | mα.comap A] := by
  have hmZ : mβ.comap Z ≤ mΩ := hZ.comap_le
  have hmA : mα.comap A ≤ mΩ := hA.comap_le
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hmZ hf (fun s _ _ => integrable_condExp.integrableOn)
    (fun s hs _ => ?_) ?_
  · obtain ⟨t, ht, rfl⟩ := hs
    have hset : (Z ⁻¹' t : Set Ω) =ᵐ[P] (A ⁻¹' (ψ ⁻¹' t) : Set Ω) := by
      filter_upwards [hZA] with ω hω
      show (Z ω ∈ t) = (ψ (A ω) ∈ t)
      rw [hω]
    rw [setIntegral_congr_set hset, setIntegral_congr_set hset,
      setIntegral_condExp hmA hf ⟨_, hψ ht, rfl⟩]
  · have hsm : StronglyMeasurable[mα.comap A] (P[f | mα.comap A]) := stronglyMeasurable_condExp
    obtain ⟨g', hg', he⟩ : ∃ g' : α → E, StronglyMeasurable g' ∧ P[f | mα.comap A] = g' ∘ A :=
      hsm.exists_eq_measurable_comp
    refine ⟨g' ∘ φ ∘ Z, ?_, ?_⟩
    · exact hg'.comp_measurable (hφ.comp (comap_measurable Z))
    · rw [he]
      filter_upwards [hAZ] with ω hω
      show g' (A ω) = g' (φ (Z ω))
      rw [hω]

end IGBlueprint.PrintedIV
