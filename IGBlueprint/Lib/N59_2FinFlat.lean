import IGBlueprint.Lib.N59_2FinSobT

/-!
# Node 59.2: supports of flat transports

`flat_region`: near a real point the flat conjugates `S_t = sq t⁻¹ ∘ G ∘ sq t` of a holomorphic `G`,
real and increasing on the reals, carry a compact subset of the upper half plane over a real
interval into one fixed compact subset over the image interval, for all small `t`.
`integral_sq`: the flattening scales area.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real ContDiff

namespace IGBlueprint.Lib.N59_2Fin

/-! ### Area -/

/-- The flattening as a linear map. -/
def sqL (t : ℝ) : ℂ →ₗ[ℝ] ℂ where
  toFun := sq t
  map_add' a b := by apply Complex.ext <;> simp [mul_add]
  map_smul' a b := by apply Complex.ext <;> simp; ring

theorem det_sqL (t : ℝ) : LinearMap.det (sqL t) = t := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr, sqL]

/-- The flattening as a homeomorphism. -/
def sqH {t : ℝ} (ht : t ≠ 0) : ℂ ≃ₜ ℂ where
  toFun := sq t
  invFun := sq t⁻¹
  left_inv := sq_sq ht
  right_inv := sq_sq' ht
  continuous_toFun := continuous_sq t
  continuous_invFun := continuous_sq t⁻¹

theorem integral_sq {t : ℝ} (ht : 0 < t) (f : ℂ → ℝ) : ∫ z, f (sq t⁻¹ z) = t * ∫ z, f z := by
  have ht' : t⁻¹ ≠ 0 := inv_ne_zero ht.ne'
  have h1 := Measure.map_linearMap_addHaar_eq_smul_addHaar (f := sqL t⁻¹) volume
    (by rw [det_sqL]; exact ht')
  have h2 := (sqH ht').measurableEmbedding.integral_map (μ := volume) f
  have h3 : Measure.map (sqH ht') volume = Measure.map (sqL t⁻¹) volume := rfl
  rw [h3, h1, det_sqL, integral_smul_measure, inv_inv, abs_of_pos ht,
    ENNReal.toReal_ofReal ht.le, smul_eq_mul] at h2
  exact h2.symm

theorem integral_sq' {t : ℝ} (ht : 0 < t) (f : ℂ → ℝ) : ∫ z, t⁻¹ * f (sq t⁻¹ z) = ∫ z, f z := by
  rw [integral_const_mul, integral_sq ht, inv_mul_cancel_left₀ ht.ne']

/-! ### Supports -/

theorem continuous_sq_pair : Continuous fun x : ℝ × ℂ => sq x.1 x.2 := by
  unfold sq
  have := Complex.continuous_re
  have := Complex.continuous_im
  fun_prop

theorem sq_zero (z : ℂ) : sq 0 z = (z.re : ℂ) := by simp [sq]

/-- Imaginary part along a vertical segment. -/
theorem im_bounds {G : ℂ → ℂ} {z : ℂ} {t a b : ℝ} (ht : 0 < t) (hz : 0 < z.im)
    (hd : ∀ s ∈ Icc (0 : ℝ) t, DifferentiableAt ℂ G (sq s z))
    (ha : ∀ s ∈ Icc (0 : ℝ) t, a ≤ (deriv G (sq s z)).re)
    (hb : ∀ s ∈ Icc (0 : ℝ) t, (deriv G (sq s z)).re ≤ b) (h0 : (G z.re).im = 0) :
    a * (t * z.im) ≤ (G (sq t z)).im ∧ (G (sq t z)).im ≤ b * (t * z.im) := by
  let f : ℝ → ℝ := fun s => (G (sq s z)).im
  have hder : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt f (z.im * (deriv G (sq s z)).re) s := by
    intro s hs
    have h1 : HasDerivAt (fun s : ℝ => sq s z) ((z.im : ℂ) * Complex.I) s := by
      have h2 : HasDerivAt (fun s : ℝ => ((s * z.im : ℝ) : ℂ)) (z.im : ℂ) s := by
        simpa using ((hasDerivAt_id s).mul_const z.im).ofReal_comp
      exact (h2.mul_const Complex.I).const_add _
    have h3 := HasDerivAt.comp s (hd s hs).hasDerivAt h1
    have h4 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s h3
    refine h4.congr_deriv ?_
    simp [Complex.mul_im, Complex.mul_re]
    ring
  have hc : ContinuousOn f (Icc 0 t) := fun s hs => (hder s hs).continuousAt.continuousWithinAt
  have hdi : DifferentiableOn ℝ f (interior (Icc 0 t)) := fun s hs =>
    (hder s (interior_subset hs)).differentiableAt.differentiableWithinAt
  have h0' : f 0 = 0 := by simp only [f, sq_zero, h0]
  have h1 := (convex_Icc (0 : ℝ) t).mul_sub_le_image_sub_of_le_deriv hc hdi (C := a * z.im)
    (fun s hs => by
      rw [(hder s (interior_subset hs)).deriv, mul_comm]
      exact mul_le_mul_of_nonneg_left (ha s (interior_subset hs)) hz.le)
    0 (left_mem_Icc.2 ht.le) t (right_mem_Icc.2 ht.le) ht.le
  have h2 := (convex_Icc (0 : ℝ) t).image_sub_le_mul_sub_of_deriv_le hc hdi (C := b * z.im)
    (fun s hs => by
      rw [(hder s (interior_subset hs)).deriv, mul_comm b]
      exact mul_le_mul_of_nonneg_left (hb s (interior_subset hs)) hz.le)
    0 (left_mem_Icc.2 ht.le) t (right_mem_Icc.2 ht.le) ht.le
  rw [h0', sub_zero, sub_zero] at h1 h2
  constructor
  · calc _ = a * z.im * t := by ring
      _ ≤ _ := h1
  · calc _ ≤ b * z.im * t := h2
      _ = _ := by ring

/-- **Supports of flat transports.** -/
theorem flat_region {G : ℂ → ℂ} {p q ε ε' : ℝ} (hG : RH G p ε)
    (hre : ∀ z ∈ ball (p : ℂ) ε, 0 < (deriv G z).re) {A B : Set ℝ}
    (hA : ∀ y ∈ A, (y : ℂ) ∈ ball (p : ℂ) ε) (hBo : IsOpen B)
    (hB : ∀ y ∈ B, (y : ℂ) ∈ ball (q : ℂ) ε') (hAB : ∀ y ∈ A, (G y).re ∈ B)
    {K : Set ℂ} (hK : IsCompact K) (hKH : ∀ z ∈ K, 0 < z.im) (hKA : ∀ z ∈ K, z.re ∈ A) :
    ∃ K' : Set ℂ, IsCompact K' ∧ (∀ z ∈ K', 0 < z.im) ∧ (∀ z ∈ K', z.re ∈ B) ∧
      ∃ R t₁ : ℝ, 0 < t₁ ∧ t₁ ≤ 1 ∧ ∀ t : ℝ, 0 < t → t < t₁ →
        (∀ z ∈ K, sq t z ∈ ball (p : ℂ) ε ∧ thS t G z ∈ K') ∧
        ∀ w ∈ K', |w.im| ≤ R ∧ sq t w ∈ ball (q : ℂ) ε' := by
  -- the real projections
  have hcr : Continuous fun z : ℂ => (z.re : ℂ) := Complex.continuous_ofReal.comp Complex.continuous_re
  have hKb : ∀ z ∈ K, (z.re : ℂ) ∈ ball (p : ℂ) ε := fun z hz => hA _ (hKA z hz)
  have hGr : ∀ z ∈ K, ContinuousAt G (z.re : ℂ) := fun z hz =>
    hG.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (hKb z hz))
  have hG'r : ∀ z ∈ K, ContinuousAt (deriv G) (z.re : ℂ) := fun z hz =>
    hG.deriv.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (hKb z hz))
  have hJ : IsCompact ((fun z : ℂ => (G (z.re : ℂ)).re) '' K) :=
    hK.image_of_continuousOn fun z hz => (ContinuousAt.comp (f := fun z : ℂ => (z.re : ℂ))
      (Complex.continuous_re.continuousAt.comp (hGr z hz)) hcr.continuousAt).continuousWithinAt
  obtain ⟨J, hJc, hJi, hJB⟩ := exists_compact_between hJ hBo (by
    rintro _ ⟨z, hz, rfl⟩; exact hAB _ (hKA z hz))
  obtain ⟨m, hm0, hm⟩ := hK.exists_forall_le' (f := fun z => z.im) (a := 0)
    Complex.continuous_im.continuousOn hKH
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (f := fun z => z) continuousOn_id
  have hcd : ContinuousOn (fun z : ℂ => (deriv G (z.re : ℂ)).re) K := fun z hz =>
    (ContinuousAt.comp (f := fun z : ℂ => (z.re : ℂ))
      (Complex.continuous_re.continuousAt.comp (hG'r z hz)) hcr.continuousAt).continuousWithinAt
  obtain ⟨c, hc0, hc⟩ := hK.exists_forall_le' (a := 0) hcd fun z hz => hre _ (hKb z hz)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcd
  have hC0 : (0 : ℝ) < |C| + 1 := by positivity
  let P : ℝ → ℂ → Prop := fun t z => sq t z ∈ ball (p : ℂ) ε ∧ (G (sq t z)).re ∈ interior J ∧
    c / 2 < (deriv G (sq t z)).re ∧ (deriv G (sq t z)).re < |C| + 1
  have hP : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z ∈ K, P t z := by
    refine hK.eventually_forall_of_forall_eventually (P := P) fun z hz => ?_
    have hs : Tendsto (fun x : ℝ × ℂ => sq x.1 x.2) (𝓝 (0, z)) (𝓝 (z.re : ℂ)) := by
      have := continuous_sq_pair.tendsto (0, z)
      rwa [show sq (0, z).1 (0, z).2 = (z.re : ℂ) from sq_zero z] at this
    refine (hs.eventually (isOpen_ball.mem_nhds (hKb z hz))).and ?_
    refine (((Complex.continuous_re.continuousAt.comp (hGr z hz)).tendsto.comp hs).eventually
      (isOpen_interior.mem_nhds (hJi (mem_image_of_mem _ hz)))).and ?_
    have h4 := (Complex.continuous_re.continuousAt.comp (hG'r z hz)).tendsto.comp hs
    refine (h4.eventually (lt_mem_nhds ?_)).and (h4.eventually (gt_mem_nhds ?_))
    · have := hc z hz
      simp only [Function.comp_apply]
      linarith
    · have := (le_abs_self _).trans ((hC z hz).trans (le_abs_self C))
      simp only [Function.comp_apply]
      linarith
  obtain ⟨t₂, ht₂, hPt⟩ := Metric.eventually_nhds_iff.1 hP
  let K' : Set ℂ := J ×ℂ Icc (c / 2 * m) ((|C| + 1) * |M|)
  have hK' : IsCompact K' := hJc.reProdIm isCompact_Icc
  have hK'B : ∀ z ∈ K', z.re ∈ B := fun z hz => hJB (Complex.mem_reProdIm.1 hz).1
  have hK'H : ∀ z ∈ K', 0 < z.im := fun z hz =>
    lt_of_lt_of_le (by positivity) (Complex.mem_reProdIm.1 hz).2.1
  have hQ : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ w ∈ K', sq t w ∈ ball (q : ℂ) ε' := by
    refine hK'.eventually_forall_of_forall_eventually (P := fun t w => sq t w ∈ ball (q : ℂ) ε')
      fun w hw => ?_
    refine continuous_sq_pair.continuousAt.eventually (isOpen_ball.mem_nhds ?_)
    show sq 0 w ∈ _
    rw [sq_zero]
    exact hB _ (hK'B w hw)
  obtain ⟨t₃, ht₃, hQt⟩ := Metric.eventually_nhds_iff.1 hQ
  have habs : ∀ {s u : ℝ}, 0 ≤ s → s < u → dist s 0 < u := fun h0 h1 => by
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  refine ⟨K', hK', hK'H, hK'B, (|C| + 1) * |M|, min 1 (min t₂ t₃),
    lt_min one_pos (lt_min ht₂ ht₃), min_le_left _ _, fun t h0 h1 => ⟨fun z hz => ?_, fun w hw => ?_⟩⟩
  · have h2 : t < t₂ := h1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hz0 := hKH z hz
    have hPs : ∀ s ∈ Icc (0 : ℝ) t, P s z := fun s hs => hPt (habs hs.1 (hs.2.trans_lt h2)) z hz
    have hPz := hPs t (right_mem_Icc.2 h0.le)
    refine ⟨hPz.1, Complex.mem_reProdIm.2 ⟨?_, ?_⟩⟩
    · rw [thS, sq_re]; exact interior_subset hPz.2.1
    · obtain ⟨h3, h4⟩ := im_bounds (G := G) (a := c / 2) (b := |C| + 1) h0 hz0
        (fun s hs => hG.diff.differentiableAt (isOpen_ball.mem_nhds (hPs s hs).1))
        (fun s hs => (hPs s hs).2.2.1.le) (fun s hs => (hPs s hs).2.2.2.le)
        (hG.real _ (hKb z hz))
      rw [thS, sq_im, inv_mul_eq_div]
      constructor
      · rw [le_div_iff₀ h0]
        refine le_trans ?_ h3
        have := hm z hz
        calc c / 2 * m * t ≤ c / 2 * z.im * t := by gcongr
          _ = _ := by ring
      · rw [div_le_iff₀ h0]
        refine h4.trans ?_
        have : z.im ≤ |M| := (le_abs_self _).trans ((Complex.abs_im_le_norm z).trans
          ((hM z hz).trans (le_abs_self M)))
        calc (|C| + 1) * (t * z.im) ≤ (|C| + 1) * (t * |M|) := by gcongr
          _ = _ := by ring
  · have h2 : t < t₃ := h1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨?_, hQt (habs h0.le h2) w hw⟩
    rw [abs_of_pos (hK'H w hw)]
    exact (Complex.mem_reProdIm.1 hw).2.2

end IGBlueprint.Lib.N59_2Fin
