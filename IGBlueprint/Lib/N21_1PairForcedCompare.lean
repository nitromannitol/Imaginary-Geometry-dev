import IGBlueprint.Lib.N21_1PairCompare

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real NNReal

namespace IGBlueprint.Lib.N21_1Pair

/-- A singular scalar gap responds to a change in its bounded forcing with a
Volterra Lipschitz estimate. The common continuous driving term cancels
exactly, including at admissible contacts. -/
theorem forced_gap_comparison {T : ℝ≥0} {p : ℝ} (hp : 0 ≤ p)
    {X₁ X₂ A₁ A₂ B : Angle} (hc₁ : Continuous X₁) (hc₂ : Continuous X₂)
    (hA₁ : Continuous A₁) (hA₂ : Continuous A₂)
    (hn₁ : noCollisionTime X₁ T) (hn₂ : noCollisionTime X₂ T)
    {z₁ z₂ : ℝ}
    (he₁ : ∀ t ≤ T, X₁ t = z₁ + B t + p * cotInt X₁ t + ∫ u in (0 : ℝ)..t, A₁ u.toNNReal)
    (he₂ : ∀ t ≤ T, X₂ t = z₂ + B t + p * cotInt X₂ t + ∫ u in (0 : ℝ)..t, A₂ u.toNNReal) :
    ∀ t ≤ T, |X₁ t - X₂ t| ≤ |z₁-z₂| + ∫ u in (0 : ℝ)..t, |A₁ u.toNNReal - A₂ u.toNNReal| := by
  let D (u : ℝ) := X₁ u.toNNReal - X₂ u.toNNReal
  let f (u : ℝ) := p * (Real.cot (X₁ u.toNNReal / 2) - Real.cot (X₂ u.toNNReal / 2))
  let g (u : ℝ) := A₁ u.toNNReal - A₂ u.toNNReal
  have hDc : Continuous D := (hc₁.comp continuous_real_toNNReal).sub (hc₂.comp continuous_real_toNNReal)
  have hI₁ := GapContraction.intervalIntegrable_cot hc₁ hn₁
  have hI₂ := GapContraction.intervalIntegrable_cot hc₂ hn₂
  have hf : IntervalIntegrable f volume 0 T := (hI₁.sub hI₂).const_mul _
  have hgc : Continuous g := (hA₁.comp continuous_real_toNNReal).sub (hA₂.comp continuous_real_toNNReal)
  have hg : IntervalIntegrable g volume 0 T := hgc.intervalIntegrable _ _
  have hD₀ : D 0 = z₁-z₂ := by
    simp only [D,Real.toNNReal_zero]
    rw [he₁ 0 bot_le, he₂ 0 bot_le]
    simp only [OneRad.cotInt_zero, NNReal.coe_zero, intervalIntegral.integral_same, mul_zero, add_zero]
    ring
  have hsub : ∀ t ∈ Icc 0 (T : ℝ), ∀ H : ℝ → ℝ, IntervalIntegrable H volume 0 T →
      IntervalIntegrable H volume 0 t :=
    fun t ht H hH => hH.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le (show 0 ≤ (T : ℝ) from T.2)]; exact Icc_subset_Icc_right ht.2)
  have hEq (t : ℝ) (ht : t ∈ Icc 0 (T : ℝ)) :
      D t = D 0 + ∫ u in (0 : ℝ)..t, (f u + g u) := by
    have ht' : t.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 ht.2
    rw [hD₀]
    dsimp only [D]
    rw [he₁ _ ht', he₂ _ ht']
    simp only [cotInt, Real.coe_toNNReal _ ht.1]
    rw [intervalIntegral.integral_add (hsub t ht _ hf) (hsub t ht _ hg)]
    unfold f g
    have ha₁ : IntervalIntegrable (fun u : ℝ => A₁ u.toNNReal) volume 0 t :=
      (hA₁.comp continuous_real_toNNReal).intervalIntegrable _ _
    have ha₂ : IntervalIntegrable (fun u : ℝ => A₂ u.toNNReal) volume 0 t :=
      (hA₂.comp continuous_real_toNNReal).intervalIntegrable _ _
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hsub t ht _ hI₁) (hsub t ht _ hI₂),
      intervalIntegral.integral_sub ha₁ ha₂]
    ring
  have hs : ∀ᵐ u ∂volume, u ∈ Icc 0 (T : ℝ) → D u * f u ≤ 0 := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 hn₁.1,
      (ae_restrict_iff' measurableSet_Icc).1 hn₂.1] with u h1 h2 hu
    change (X₁ u.toNNReal - X₂ u.toNNReal) *
      (p * (Real.cot (X₁ u.toNNReal / 2) - Real.cot (X₂ u.toNNReal / 2))) ≤ 0
    rcases le_total (X₁ u.toNNReal) (X₂ u.toNNReal) with h | h
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h)
        (mul_nonneg hp (sub_nonneg.2 (GapPath.antitoneOn_cot_half' (h1 hu) (h2 hu) h)))
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h)
        (mul_nonpos_of_nonneg_of_nonpos hp (sub_nonpos.2 (GapPath.antitoneOn_cot_half' (h2 hu) (h1 hu) h)))
  have h := abs_difference_integral_le T.2 hDc hf hg hEq hs
  intro t ht
  have hh := h t ⟨t.2, NNReal.coe_le_coe.2 ht⟩
  rw [hD₀] at hh
  simpa only [D,g,Real.toNNReal_coe] using hh

/-- The half-line counterpart of the forced gap comparison. -/
theorem forced_bessel_comparison {T : ℝ≥0} {p : ℝ} (hp : 0 ≤ p)
    {X₁ X₂ A₁ A₂ B : Angle} (hc₁ : Continuous X₁) (hc₂ : Continuous X₂)
    (hA₁ : Continuous A₁) (hA₂ : Continuous A₂)
    (hI₁ : IntervalIntegrable (fun u : ℝ => (X₁ u.toNNReal)⁻¹) volume 0 T)
    (hI₂ : IntervalIntegrable (fun u : ℝ => (X₂ u.toNNReal)⁻¹) volume 0 T)
    (hn₁ : ∀ᵐ u ∂volume.restrict (Icc 0 (T : ℝ)), 0 < X₁ u.toNNReal)
    (hn₂ : ∀ᵐ u ∂volume.restrict (Icc 0 (T : ℝ)), 0 < X₂ u.toNNReal)
    {z₁ z₂ : ℝ}
    (he₁ : ∀ t ≤ T, X₁ t = z₁ + B t + p * (∫ u in (0 : ℝ)..t, (X₁ u.toNNReal)⁻¹) + ∫ u in (0 : ℝ)..t, A₁ u.toNNReal)
    (he₂ : ∀ t ≤ T, X₂ t = z₂ + B t + p * (∫ u in (0 : ℝ)..t, (X₂ u.toNNReal)⁻¹) + ∫ u in (0 : ℝ)..t, A₂ u.toNNReal) :
    ∀ t ≤ T, |X₁ t - X₂ t| ≤ |z₁-z₂| + ∫ u in (0 : ℝ)..t, |A₁ u.toNNReal - A₂ u.toNNReal| := by
  let D (u : ℝ) := X₁ u.toNNReal - X₂ u.toNNReal
  let f (u : ℝ) := p * ((X₁ u.toNNReal)⁻¹ - (X₂ u.toNNReal)⁻¹)
  let g (u : ℝ) := A₁ u.toNNReal - A₂ u.toNNReal
  have hDc : Continuous D := (hc₁.comp continuous_real_toNNReal).sub (hc₂.comp continuous_real_toNNReal)
  have hf : IntervalIntegrable f volume 0 T := (hI₁.sub hI₂).const_mul _
  have hgc : Continuous g := (hA₁.comp continuous_real_toNNReal).sub (hA₂.comp continuous_real_toNNReal)
  have hg : IntervalIntegrable g volume 0 T := hgc.intervalIntegrable _ _
  have hD₀ : D 0 = z₁-z₂ := by
    simp only [D,Real.toNNReal_zero]
    rw [he₁ 0 bot_le, he₂ 0 bot_le]
    simp only [NNReal.coe_zero, intervalIntegral.integral_same, mul_zero, add_zero]
    ring
  have hsub : ∀ t ∈ Icc 0 (T : ℝ), ∀ H : ℝ → ℝ, IntervalIntegrable H volume 0 T →
      IntervalIntegrable H volume 0 t :=
    fun t ht H hH => hH.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le (show 0 ≤ (T : ℝ) from T.2)]; exact Icc_subset_Icc_right ht.2)
  have hEq (t : ℝ) (ht : t ∈ Icc 0 (T : ℝ)) :
      D t = D 0 + ∫ u in (0 : ℝ)..t, (f u + g u) := by
    have ht' : t.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 ht.2
    rw [hD₀]
    dsimp only [D]
    rw [he₁ _ ht', he₂ _ ht']
    simp only [Real.coe_toNNReal _ ht.1]
    rw [intervalIntegral.integral_add (hsub t ht _ hf) (hsub t ht _ hg)]
    unfold f g
    have ha₁ : IntervalIntegrable (fun u : ℝ => A₁ u.toNNReal) volume 0 t :=
      (hA₁.comp continuous_real_toNNReal).intervalIntegrable _ _
    have ha₂ : IntervalIntegrable (fun u : ℝ => A₂ u.toNNReal) volume 0 t :=
      (hA₂.comp continuous_real_toNNReal).intervalIntegrable _ _
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hsub t ht _ hI₁) (hsub t ht _ hI₂),
      intervalIntegral.integral_sub ha₁ ha₂]
    ring
  have hs : ∀ᵐ u ∂volume, u ∈ Icc 0 (T : ℝ) → D u * f u ≤ 0 := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 hn₁,
      (ae_restrict_iff' measurableSet_Icc).1 hn₂] with u h1 h2 hu
    change (X₁ u.toNNReal - X₂ u.toNNReal) *
      (p * ((X₁ u.toNNReal)⁻¹ - (X₂ u.toNNReal)⁻¹)) ≤ 0
    rcases le_total (X₁ u.toNNReal) (X₂ u.toNNReal) with h | h
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h)
        (mul_nonneg hp (sub_nonneg.2 (inv_anti₀ (h1 hu) h)))
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h)
        (mul_nonpos_of_nonneg_of_nonpos hp (sub_nonpos.2 (inv_anti₀ (h2 hu) h)))
  have h := abs_difference_integral_le T.2 hDc hf hg hEq hs
  intro t ht
  have hh := h t ⟨t.2, NNReal.coe_le_coe.2 ht⟩
  rw [hD₀] at hh
  simpa only [D,g,Real.toNNReal_coe] using hh

end IGBlueprint.Lib.N21_1Pair
