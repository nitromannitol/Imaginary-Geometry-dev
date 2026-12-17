import IGBlueprint.Lib.N21_3HadInt
import Mathlib.Analysis.Calculus.Deriv.Star

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory Function ComplexConjugate
open scoped NNReal Real

/-! # Node 21.3: the two-point Hadamard variation along the radial flow (IG.tex (green))

For two solutions `y₁, y₂` of the radial equation that stay apart, the disk Green function
`G(x, y) = log |1 − x ȳ| − log |x − y|` along the flow satisfies

  `G(y₁(T), y₂(T)) − G(y₁(0), y₂(0)) = −∫₀ᵀ P_u(y₁(u)) P_u(y₂(u)) du`

with the kernel `P_u(ζ) = Re radQ(ζ cis(−W_u))` (`green2_diskSol_sub`). This is IG.tex (green) in
the disk: "differentiate `log |(1 − g_t(z) conj g_t(u))/(g_t(z) − g_t(u))|`; the derivative is
`−P_t(z) P_t(u)`" (`green2_alg`, `hasDerivWithinAt_green2`). -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint IGBlueprint.Lib

/-- The disk Green function. -/
def green2 (x y : ℂ) : ℝ := Real.log ‖1 - x * star y‖ - Real.log ‖x - y‖

theorem conj_radQ (z : ℂ) : conj (radQ z) = radQ (conj z) := by
  unfold radQ; simp [map_div₀]

theorem one_sub_ne_zero_of_norm_lt {z : ℂ} (hz : ‖z‖ < 1) : (1 : ℂ) - z ≠ 0 := by
  intro h
  have : z = 1 := by linear_combination -h
  rw [this, norm_one] at hz
  exact lt_irrefl _ hz

theorem ofReal_sq_norm (z : ℂ) : ((‖z‖ : ℂ)) ^ 2 = z * conj z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring

set_option maxRecDepth 20000 in
/-- **The algebra of the two-point variation.** -/
theorem green2_alg {y₁ y₂ k : ℂ} (hk : ‖k‖ = 1) (h₁ : ‖y₁‖ < 1) (h₂ : ‖y₂‖ < 1) (hne : y₁ ≠ y₂) :
    (2 * ((-(y₁ * radQ (y₁ * k) * star y₂ + y₁ * star (y₂ * radQ (y₂ * k)))) *
          conj (1 - y₁ * star y₂)).re / ‖1 - y₁ * star y₂‖ ^ 2 -
        2 * ((y₁ * radQ (y₁ * k) - y₂ * radQ (y₂ * k)) * conj (y₁ - y₂)).re /
          ‖y₁ - y₂‖ ^ 2) / 2 =
      -((radQ (y₁ * k)).re * (radQ (y₂ * k)).re) := by
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk
  have hkc : conj k = k⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hk]; simp
  have hn1 : ‖y₁ * k‖ < 1 := by rw [norm_mul, hk, mul_one]; exact h₁
  have hn2 : ‖y₂ * k‖ < 1 := by rw [norm_mul, hk, mul_one]; exact h₂
  have hn1' : ‖conj y₁ * k⁻¹‖ < 1 := by
    rw [norm_mul, norm_inv, hk, inv_one, mul_one, Complex.norm_conj]; exact h₁
  have hn2' : ‖conj y₂ * k⁻¹‖ < 1 := by
    rw [norm_mul, norm_inv, hk, inv_one, mul_one, Complex.norm_conj]; exact h₂
  have hA : ‖y₁ * conj y₂‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    calc ‖y₁‖ * ‖y₂‖ ≤ ‖y₁‖ * 1 := mul_le_mul_of_nonneg_left h₂.le (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact h₁
  have hA' : ‖conj y₁ * y₂‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    calc ‖y₁‖ * ‖y₂‖ ≤ ‖y₁‖ * 1 := mul_le_mul_of_nonneg_left h₂.le (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact h₁
  have d1 := one_sub_ne_zero_of_norm_lt hn1
  have d2 := one_sub_ne_zero_of_norm_lt hn2
  have d3 := one_sub_ne_zero_of_norm_lt hn1'
  have d4 := one_sub_ne_zero_of_norm_lt hn2'
  have d5 := one_sub_ne_zero_of_norm_lt hA
  have d6 := one_sub_ne_zero_of_norm_lt hA'
  have d7 : y₁ - y₂ ≠ 0 := sub_ne_zero.2 hne
  have d8 : conj y₁ - conj y₂ ≠ 0 := by
    rw [← map_sub]; exact (map_ne_zero _).2 d7
  apply Complex.ofReal_injective
  push_cast
  rw [Complex.re_eq_add_conj, Complex.re_eq_add_conj, Complex.re_eq_add_conj,
    Complex.re_eq_add_conj, ofReal_sq_norm, ofReal_sq_norm]
  simp only [Complex.star_def]
  simp only [map_sub, map_mul, map_add, map_neg, map_one, Complex.conj_conj, conj_radQ, hkc,
    map_inv₀]
  generalize conj y₁ = Y₁ at *
  generalize conj y₂ = Y₂ at *
  have e1 : 1 - k * y₁ ≠ 0 := by rwa [mul_comm]
  have e2 : 1 - k * y₂ ≠ 0 := by rwa [mul_comm]
  have e3 : k - Y₁ ≠ 0 := fun h => d3 (by
    rw [show 1 - Y₁ * k⁻¹ = (k - Y₁) * k⁻¹ by field_simp, h, zero_mul])
  have e4 : k - Y₂ ≠ 0 := fun h => d4 (by
    rw [show 1 - Y₂ * k⁻¹ = (k - Y₂) * k⁻¹ by field_simp, h, zero_mul])
  have e3' : -Y₁ + k ≠ 0 := by rwa [neg_add_eq_sub]
  have e4' : -Y₂ + k ≠ 0 := by rwa [neg_add_eq_sub]
  unfold radQ
  field_simp
  ring

variable {W : Angle} {T : ℝ≥0}

/-- **The two-point Hadamard variation**, pointwise in time. -/
theorem hasDerivWithinAt_green2 {z₁ z₂ : ℂ} {y₁ y₂ : ℝ → ℂ} (h₁ : DiskSol W T z₁ y₁)
    (h₂ : DiskSol W T z₂ y₂) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) T) (hne : y₁ u ≠ y₂ u) :
    HasDerivWithinAt (fun t => green2 (y₁ t) (y₂ t))
      (-(hadK W u (y₁ u) * hadK W u (y₂ u))) (Icc 0 T) u := by
  have hy₁ : ‖y₁ u‖ < 1 := mem_ball_zero_iff.1 (h₁.2.1 hu)
  have hy₂ : ‖y₂ u‖ < 1 := mem_ball_zero_iff.1 (h₂.2.1 hu)
  set k := cis (-W u.toNNReal) with hk
  have hkn : ‖k‖ = 1 := norm_cis _
  have hd₁ := h₁.2.2 u hu
  have hd₂ := h₂.2.2 u hu
  have hA := (hasDerivWithinAt_const u (Icc (0 : ℝ) T) (1 : ℂ)).sub
    (hd₁.mul (HasDerivWithinAt.star hd₂))
  have hB := hd₁.sub hd₂
  have hAn : ‖1 - y₁ u * star (y₂ u)‖ ^ 2 ≠ 0 := by
    refine pow_ne_zero 2 (norm_ne_zero_iff.2 (one_sub_ne_zero_of_norm_lt ?_))
    rw [norm_mul, norm_star]
    calc ‖y₁ u‖ * ‖y₂ u‖ ≤ ‖y₁ u‖ * 1 := mul_le_mul_of_nonneg_left hy₂.le (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact hy₁
  have hBn : ‖y₁ u - y₂ u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hne))
  have h2 := ((hA.norm_sq.log hAn).sub (hB.norm_sq.log hBn)).div_const 2
  have hfe : ∀ t, green2 (y₁ t) (y₂ t) = (Real.log (‖1 - y₁ t * star (y₂ t)‖ ^ 2) -
      Real.log (‖y₁ t - y₂ t‖ ^ 2)) / 2 := by
    intro t; unfold green2; rw [Real.log_pow, Real.log_pow]; push_cast; ring
  refine (h2.congr (f₁ := fun t => green2 (y₁ t) (y₂ t)) (fun t _ => (hfe t).trans rfl)
    ((hfe u).trans rfl)).congr_deriv ?_
  rw [Complex.inner, Complex.inner]
  have e := green2_alg (y₁ := y₁ u) (y₂ := y₂ u) hkn hy₁ hy₂ hne
  unfold hadK
  rw [← e]
  congr 2
  congr 3
  simp only [Pi.sub_apply, Pi.mul_apply, hk]
  ring

/-- **The integrated two-point Hadamard formula** (IG.tex (green), in the disk). -/
theorem green2_diskSol_sub {z₁ z₂ : ℂ} {y₁ y₂ : ℝ → ℂ} (h₁ : DiskSol W T z₁ y₁)
    (h₂ : DiskSol W T z₂ y₂) (hne : ∀ u ∈ Icc (0 : ℝ) T, y₁ u ≠ y₂ u) :
    green2 z₁ z₂ - green2 (y₁ T) (y₂ T) =
      ∫ u in (0 : ℝ)..T, hadK W u (y₁ u) * hadK W u (y₂ u) := by
  have hd : ∀ x ∈ Icc (0 : ℝ) T, HasDerivWithinAt (fun t => -green2 (y₁ t) (y₂ t))
      (hadK W x (y₁ x) * hadK W x (y₂ x)) (Icc 0 T) x := fun x hx => by
    have h := (hasDerivWithinAt_green2 h₁ h₂ hx (hne x hx)).neg
    rw [neg_neg] at h
    exact h
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) T, HasDerivAt (fun t => -green2 (y₁ t) (y₂ t))
      (hadK W x (y₁ x) * hadK W x (y₂ x)) x :=
    fun x hx => (hd x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have hcont : ContinuousOn (fun t => -green2 (y₁ t) (y₂ t)) (Icc 0 (T : ℝ)) :=
    fun x hx => (hd x hx).continuousWithinAt
  have hpos : ∀ x ∈ Ioo (0 : ℝ) T, 0 ≤ hadK W x (y₁ x) * hadK W x (y₂ x) :=
    fun x hx => mul_nonneg (hadK_nonneg (h₁.2.1 (Ioo_subset_Icc_self hx)) x)
      (hadK_nonneg (h₂.2.1 (Ioo_subset_Icc_self hx)) x)
  have hint := intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv hpos
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le T.coe_nonneg hcont hderiv
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).2 hint), h₁.1, h₂.1]
  ring

/-- **The integrated two-point Hadamard formula against a test** (IG.tex (green)):
`∫∫ a(x) a(y) (G(x, y) − G(g_T x, g_T y)) = ∫₀ᵀ (∫ a P_u)² du`. -/
theorem integral_green2_radialMap
    (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ)))
    (hU : IsOpen (radialDomain W T)) (hg : ContinuousOn (radialMap W T) (radialDomain W T))
    {a : ℂ → ℝ} (ha : Continuous a) (hac : HasCompactSupport a)
    (has : tsupport a ⊆ radialDomain W T)
    (hinj : ∀ u ∈ Icc (0 : ℝ) T, InjOn (radialMap W u.toNNReal) (radialDomain W T)) :
    ∫ x, a x * ∫ y, a y * (green2 x y - green2 (radialMap W T x) (radialMap W T y)) =
      ∫ u in (0 : ℝ)..T, (∫ x, hadF W a (x, u)) ^ 2 := by
  have hc := continuousOn_hadF hW hU hg ha has
  have hz : ∀ x u, x ∉ tsupport a → hadF W a (x, u) = 0 := fun x u hx => by
    simp only [hadF, image_eq_zero_of_notMem_tsupport hx, zero_mul]
  -- the pointwise formula
  have hpt : ∀ x y, x ≠ y → a x * (a y * (green2 x y - green2 (radialMap W T x)
      (radialMap W T y))) = ∫ u in Ioc (0 : ℝ) T, hadF W a (x, u) * hadF W a (y, u) := by
    intro x y hxy
    rw [← intervalIntegral.integral_of_le T.coe_nonneg]
    by_cases hx : x ∈ tsupport a
    · by_cases hy : y ∈ tsupport a
      · obtain ⟨y₁, h₁⟩ := has hx
        obtain ⟨y₂, h₂⟩ := has hy
        have hne : ∀ u ∈ Icc (0 : ℝ) T, y₁ u ≠ y₂ u := fun u hu h => hxy (hinj u hu (has hx)
          (has hy) (by rw [radialMap_toNNReal h₁ hu, radialMap_toNNReal h₂ hu, h]))
        rw [radialMap_eq h₁, radialMap_eq h₂, green2_diskSol_sub h₁ h₂ hne,
          ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [uIcc_of_le T.coe_nonneg] at hu
        simp only [hadF, radialMap_toNNReal h₁ hu, radialMap_toNNReal h₂ hu]
        ring
      · simp [hz y _ hy, image_eq_zero_of_notMem_tsupport hy]
    · simp [hz x _ hx, image_eq_zero_of_notMem_tsupport hx]
  -- integrability
  have hμ : (volume : Measure ℂ).prod (volume.restrict (Ioc (0 : ℝ) T)) =
      ((volume : Measure ℂ).prod (volume : Measure ℝ)).restrict
        ((univ : Set ℂ) ×ˢ Ioc (0 : ℝ) T) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hint2 : ∀ x, Integrable (uncurry fun y u => hadF W a (x, u) * hadF W a (y, u))
      ((volume : Measure ℂ).prod (volume.restrict (Ioc (0 : ℝ) T))) := by
    intro x
    rw [hμ]
    have hcx : ContinuousOn (fun p : ℂ × ℝ => hadF W a (x, p.2) * hadF W a p)
        (univ ×ˢ Icc (0 : ℝ) T) :=
      (hc.comp (continuous_const.prodMk continuous_snd).continuousOn
        fun p hp => ⟨mem_univ _, hp.2⟩).mul hc
    have h1 := (hcx.mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
      (μ := (volume : Measure ℂ).prod (volume : Measure ℝ)) (hac.isCompact.prod isCompact_Icc)
    refine h1.of_forall_diff_eq_zero (MeasurableSet.univ.prod measurableSet_Ioc) ?_
    rintro ⟨y, u⟩ ⟨⟨-, hu⟩, hn⟩
    have hy : y ∉ tsupport a := fun h => hn ⟨h, Ioc_subset_Icc_self hu⟩
    simp only [uncurry_apply_pair, hz y u hy, mul_zero]
  have hint3 : Integrable (fun p : (ℂ × ℝ) × ℂ => hadF W a p.1 * hadF W a (p.2, p.1.2))
      (((volume : Measure ℂ).prod (volume.restrict (Ioc (0 : ℝ) T))).prod volume) := by
    have hμ3 : ((volume : Measure ℂ).prod (volume.restrict (Ioc (0 : ℝ) T))).prod
        (volume : Measure ℂ) =
        (((volume : Measure ℂ).prod (volume : Measure ℝ)).prod volume).restrict
          (((univ : Set ℂ) ×ˢ Ioc (0 : ℝ) T) ×ˢ univ) := by
      rw [← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_univ]
    rw [hμ3]
    have hcx : ContinuousOn (fun p : (ℂ × ℝ) × ℂ => hadF W a p.1 * hadF W a (p.2, p.1.2))
        ((univ ×ˢ Icc (0 : ℝ) T) ×ˢ univ) :=
      (hc.comp continuous_fst.continuousOn fun p hp => hp.1).mul
        (hc.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)).continuousOn
          fun p hp => ⟨mem_univ _, hp.1.2⟩)
    have h1 := (hcx.mono (prod_mono (prod_mono (subset_univ _) subset_rfl) (subset_univ _))
      ).integrableOn_compact
      (μ := ((volume : Measure ℂ).prod (volume : Measure ℝ)).prod (volume : Measure ℂ))
      ((hac.isCompact.prod isCompact_Icc).prod hac.isCompact)
    refine h1.of_forall_diff_eq_zero
      ((MeasurableSet.univ.prod measurableSet_Ioc).prod MeasurableSet.univ) ?_
    rintro ⟨⟨x, u⟩, y⟩ ⟨⟨⟨-, hu⟩, -⟩, hn⟩
    by_cases hx : x ∈ tsupport a
    · have hy : y ∉ tsupport a := fun h => hn ⟨⟨hx, Ioc_subset_Icc_self hu⟩, h⟩
      simp only [hz y u hy, mul_zero]
    · simp only [hz x u hx, zero_mul]
  have hG := hint3.integral_prod_left
  -- the computation
  have hne : ∀ x, ∀ᵐ y ∂(volume : Measure ℂ), y ≠ x := fun x => by
    have := measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := (volume : Measure ℂ)) x)
    filter_upwards [this] with y hy using hy
  have step1 : ∀ x, a x * ∫ y, a y * (green2 x y - green2 (radialMap W T x)
      (radialMap W T y)) = ∫ u in Ioc (0 : ℝ) T, hadF W a (x, u) * ∫ y : ℂ, hadF W a (y, u) := by
    intro x
    rw [← integral_const_mul, integral_congr_ae ((hne x).mono fun y hy => hpt x y hy.symm)]
    rw [integral_integral_swap (hint2 x)]
    congr 1; funext u
    rw [integral_const_mul]
  simp_rw [step1]
  have hG' : Integrable (uncurry fun x u => hadF W a (x, u) * ∫ y : ℂ, hadF W a (y, u))
      ((volume : Measure ℂ).prod (volume.restrict (Ioc (0 : ℝ) T))) := by
    refine hG.congr (Eventually.of_forall fun p => ?_)
    simp only [uncurry]
    rw [integral_const_mul]
  rw [integral_integral_swap hG', intervalIntegral.integral_of_le T.coe_nonneg]
  congr 1; funext u
  rw [integral_mul_const, sq]

end IGBlueprint.Lib.N21_3
