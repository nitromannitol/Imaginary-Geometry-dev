import IGBlueprint.Lib.N31_1FinN2Vr

/-!
# Node 31.1, piece N2: the tail of a harmonic remainder

`Good T`: the field `T` on the half disc of radius `Λ` is, on the half disc of radius `2`, a harmonic function `k` with
`Qe k ≤ 1`. `tail`: if `K` is almost surely harmonic and its value at each point `x` is centred Gaussian with variance
at most `120 (Im x)² / Λ²`, then `Good K` fails with probability at most `2 exp (-c₀ Λ²)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Classical Filter
open scoped Real ENNReal NNReal

namespace IGBlueprint.Lib.N31_1Fin

open IGBlueprint IGBlueprint.Lib

/-- The exponential moment of the square of a Gaussian. -/
theorem gauss_sq {v : ℝ≥0} {s : ℝ} (h : s * v ≤ 1 / 4) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (s * x ^ 2)) ∂gaussianReal 0 v ≤ 2 := by
  by_cases hv : v = 0
  · subst hv
    rw [gaussianReal_zero_var, lintegral_dirac]
    simp
  have hv0 : (0 : ℝ) < v := by positivity
  rw [gaussianReal_of_var_ne_zero 0 hv, lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 v)
    (by fun_prop)]
  have hb : 0 < 1 / (4 * (v : ℝ)) := by positivity
  have hi := (integrable_exp_neg_mul_sq hb).const_mul (√(2 * π * v))⁻¹
  calc ∫⁻ x, (gaussianPDF 0 v * fun x => ENNReal.ofReal (Real.exp (s * x ^ 2))) x
      ≤ ∫⁻ x, ENNReal.ofReal ((√(2 * π * v))⁻¹ * Real.exp (-(1 / (4 * (v : ℝ))) * x ^ 2)) := by
        refine lintegral_mono fun x => ?_
        rw [Pi.mul_apply, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [gaussianPDFReal, mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        have h1 : s ≤ 1 / (4 * (v : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        have h2 : -(x - 0) ^ 2 / (2 * (v : ℝ)) = -(2 * (1 / (4 * (v : ℝ)))) * x ^ 2 := by
          field_simp; ring
        rw [h2]
        nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg x)]
    _ = ENNReal.ofReal ((√(2 * π * v))⁻¹ * √(π / (1 / (4 * (v : ℝ))))) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => by positivity),
          integral_const_mul, integral_gaussian]
    _ ≤ 2 := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [inv_mul_le_iff₀ (by positivity)]
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have : π / (1 / (4 * (v : ℝ))) = 4 * π * v := by field_simp
        rw [this]
        nlinarith [mul_pos Real.pi_pos hv0]

/-- A large mean gives a large exponential mean. -/
theorem exp_mean {X : Type} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {w : X → ℝ}
    (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) {s : ℝ} (hs : 0 ≤ s) (h : 1 ≤ ∫⁻ x, ENNReal.ofReal (w x) ∂ν) :
    ENNReal.ofReal (Real.exp s) ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (s * w x)) ∂ν := by
  have h1 : ∀ x, ENNReal.ofReal (Real.exp s) + ENNReal.ofReal (s * Real.exp s) * ENNReal.ofReal (w x) ≤
      ENNReal.ofReal (Real.exp (s * w x)) + ENNReal.ofReal (s * Real.exp s) := by
    intro x
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
      (by have := hw0 x; positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : Real.exp (s * w x) = Real.exp s * Real.exp (s * w x - s) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 := Real.add_one_le_exp (s * w x - s)
    rw [h2]
    nlinarith [mul_le_mul_of_nonneg_left h3 (Real.exp_pos s).le]
  have h2 := lintegral_mono (μ := ν) h1
  rw [lintegral_add_left measurable_const, lintegral_add_right _ measurable_const, lintegral_const,
    lintegral_const, measure_univ, mul_one, mul_one, lintegral_const_mul _ (by fun_prop)] at h2
  have h3 : ENNReal.ofReal (Real.exp s) + ENNReal.ofReal (s * Real.exp s) ≤
      (∫⁻ x, ENNReal.ofReal (Real.exp (s * w x)) ∂ν) + ENNReal.ofReal (s * Real.exp s) := by
    refine le_trans ?_ h2
    gcongr
    exact le_mul_of_one_le_right zero_le h
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h3

/-- The harmonic remainder is small on the half disc of radius `2`. -/
def Good {Λ : ℝ} (T : Fld (hCap Λ)) : Prop :=
  ∃ k, Harmonic (halfDisk 4) k ∧ Qe k ≤ 1 ∧ restrictField (hCap 2) T = regular (hCap 2) k

/-- The area of the half disc of radius `4`. -/
def ar : ℝ := (volume (halfDisk 4)).toReal

theorem ar_spec : 0 < ar ∧ volume (halfDisk 4) = ENNReal.ofReal ar := by
  have h1 : volume (halfDisk 4) ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  have h2 : 0 < volume (halfDisk 4) := (isOpen_hd 4).measure_pos _
    ⟨Complex.I, mem_hd.2 ⟨by simp, by simp⟩⟩
  exact ⟨ENNReal.toReal_pos h2.ne' h1, (ENNReal.ofReal_toReal h1).symm⟩

theorem tail {Λ : ℝ} (hΛ : 16 ≤ Λ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {K : Ω → Fld (hCap Λ)} (hK : Measurable K) (hh : ∀ᵐ ω ∂P, HarmonicDist (K ω) (halfDisk Λ))
    (hg : ∀ x ∈ halfDisk 4, ∃ v : ℝ≥0, (v : ℝ) ≤ 120 * (x.im / Λ) ^ 2 ∧
      P.map (fun ω => K ω (bmp Λ x)) = gaussianReal 0 v) :
    P {ω | ¬ Good (K ω)} ≤ ENNReal.ofReal (2 * Real.exp (-(1 / (480 * ar)) * Λ ^ 2)) := by
  obtain ⟨ha0, ha⟩ := ar_spec
  have hΛ0 : 0 < Λ := by linarith
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hh)
  have hrep : ∀ ω ∉ N, ∃ g, Harmonic (halfDisk Λ) g ∧ Represents (K ω) (halfDisk Λ) g := fun ω hω => by
    by_contra h
    exact hω (hN h)
  have hsup : ∀ φ : Test (hCap Λ), tsupport (φ : ℂ → ℝ) ⊆ halfDisk Λ := fun φ => (hcap_coe Λ) ▸ φ.tsupport_subset
  have hval : ∀ ω g, Harmonic (halfDisk Λ) g → Represents (K ω) (halfDisk Λ) g → ∀ x ∈ halfDisk 4,
      K ω (bmp Λ x) = g x := fun ω g h1 h2 x hx => by
    rw [h2 _ (hsup _), bmp_mean hΛ hx h1]
  have hsub4 : halfDisk 4 ⊆ halfDisk Λ := inter_subset_inter_right _ (ball_subset_ball (by linarith))
  -- the values, jointly measurable
  let u : halfDisk 4 → Ω → ℝ := fun x ω => if ω ∈ N then 0 else K ω (bmp Λ x)
  have hum : Measurable (Function.uncurry u) := by
    refine measurable_uncurry_of_continuous_of_measurable (fun ω => ?_) fun x => ?_
    · by_cases hω : ω ∈ N
      · simp only [u, hω, ite_true]; exact continuous_const
      · obtain ⟨g, h1, h2⟩ := hrep ω hω
        have e : (fun x : halfDisk 4 => u x ω) = fun x : halfDisk 4 => g x := by
          funext x; simp only [u, hω, ite_false]; exact hval ω g h1 h2 x x.2
        rw [e]
        have hc : ContinuousOn g (halfDisk 4) := fun x hx =>
          (h1 x (hsub4 hx)).1.continuousAt.continuousWithinAt
        exact continuousOn_iff_continuous_domRestrict.1 hc
    · exact Measurable.ite hNm measurable_const ((LQGMetric.measurable_distOn_apply _).comp hK)
  -- the normalized area
  set ν : Measure (halfDisk 4) := (ENNReal.ofReal ar)⁻¹ • (volume : Measure ℂ).comap Subtype.val with hν
  have hνp : IsProbabilityMeasure ν := ⟨by
    rw [hν, Measure.smul_apply, comap_subtype_coe_apply (isOpen_hd 4).measurableSet, image_univ,
      Subtype.range_coe, ha, smul_eq_mul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 ha0).ne' ENNReal.ofReal_ne_top]⟩
  let w : Ω → halfDisk 4 → ℝ := fun ω x => ar * (u x ω ^ 2 / (x : ℂ).im ^ 2)
  have him : Measurable fun x : halfDisk 4 => (x : ℂ).im := Complex.measurable_im.comp measurable_subtype_coe
  have hwm : Measurable fun p : Ω × halfDisk 4 => w p.1 p.2 :=
    (((hum.comp measurable_swap).pow_const 2).div ((him.comp measurable_snd).pow_const 2)).const_mul ar
  have hw0 : ∀ ω x, 0 ≤ w ω x := fun ω x => by positivity
  set s := Λ ^ 2 / (480 * ar) with hs
  have hs0 : 0 ≤ s := by positivity
  set E : Ω → ℝ≥0∞ := fun ω => ∫⁻ x, ENNReal.ofReal (Real.exp (s * w ω x)) ∂ν with hE
  have hEm2 : Measurable fun p : Ω × halfDisk 4 => ENNReal.ofReal (Real.exp (s * w p.1 p.2)) :=
    (Real.measurable_exp.comp (hwm.const_mul s)).ennreal_ofReal
  have hEm : Measurable E := hEm2.lintegral_prod_right'
  -- outside the null set a bad remainder has a large exponential mean
  have hbad : {ω | ¬ Good (K ω)} ⊆ N ∪ {ω | ENNReal.ofReal (Real.exp s) ≤ E ω} := by
    intro ω hω
    by_cases hωN : ω ∈ N
    · exact Or.inl hωN
    refine Or.inr ?_
    obtain ⟨g, h1, h2⟩ := hrep ω hωN
    have hg4 : Harmonic (halfDisk 4) g := h1.mono hsub4
    have hQ : 1 < Qe g := by
      by_contra h
      refine hω ⟨g, hg4, not_lt.1 h, N25_2.fld_ext fun φ => ?_⟩
      have hl : hCap 2 ≤ hCap Λ := hcap_le (by linarith)
      have hc : ContinuousOn g (points (hCap 2)) := fun x hx => by
        have hx' := mem_hcap.1 hx
        exact (h1 x ⟨hx'.1, ball_subset_ball (by linarith) hx'.2⟩).1.continuousAt.continuousWithinAt
      rw [restr_apply hl, h2 _ (hsup _),
        N25_2.regular_apply (hc.locallyIntegrableOn (hCap 2).isOpen.measurableSet),
        InteractingSLE.GFF.coe_testIncl hl]
    refine exp_mean (hwm.comp measurable_prodMk_left) (hw0 ω) hs0 ?_
    have e : ∫⁻ x, ENNReal.ofReal (w ω x) ∂ν = Qe g := by
      rw [hν, lintegral_smul_measure]
      have e1 : ∀ x : halfDisk 4, ENNReal.ofReal (w ω x) =
          (fun z : ℂ => ENNReal.ofReal ar * ENNReal.ofReal (g z ^ 2 / z.im ^ 2)) x := fun x => by
        have : u x ω = g x := by simp only [u, hωN, ite_false]; exact hval ω g h1 h2 x x.2
        simp only [w, this]
        rw [ENNReal.ofReal_mul ha0.le]
      rw [lintegral_congr e1, lintegral_subtype_comap (isOpen_hd 4).measurableSet
        (fun z : ℂ => ENNReal.ofReal ar * ENNReal.ofReal (g z ^ 2 / z.im ^ 2)),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, smul_eq_mul, ← mul_assoc,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 ha0).ne' ENNReal.ofReal_ne_top, one_mul]
      rfl
    exact hQ.le.trans e.ge
  -- the mean of `E`
  have hmean : ∫⁻ ω, E ω ∂P ≤ 2 := by
    rw [hE, lintegral_lintegral_swap hEm2.aemeasurable]
    calc ∫⁻ x, ∫⁻ ω, ENNReal.ofReal (Real.exp (s * w ω x)) ∂P ∂ν ≤ ∫⁻ _x, 2 ∂ν := by
          refine lintegral_mono fun x => ?_
          obtain ⟨v, hv, hlaw⟩ := hg x x.2
          have hy : 0 < (x : ℂ).im := (mem_hd.1 x.2).1
          have hmx : Measurable fun ω => K ω (bmp Λ x) := (LQGMetric.measurable_distOn_apply _).comp hK
          have e : ∫⁻ ω, ENNReal.ofReal (Real.exp (s * w ω x)) ∂P =
              ∫⁻ t, ENNReal.ofReal (Real.exp (s * ar / (x : ℂ).im ^ 2 * t ^ 2)) ∂gaussianReal 0 v := by
            rw [← hlaw, lintegral_map (by fun_prop) hmx]
            refine lintegral_congr_ae ?_
            filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with ω hω
            simp only [w, u, hω, ite_false]
            congr 2; ring
          rw [e]
          refine gauss_sq ?_
          calc s * ar / (x : ℂ).im ^ 2 * v ≤ s * ar / (x : ℂ).im ^ 2 * (120 * ((x : ℂ).im / Λ) ^ 2) := by gcongr
            _ = 1 / 4 := by rw [hs]; field_simp; norm_num
      _ = 2 := by rw [lintegral_const, measure_univ, mul_one]
  have hes : 0 < Real.exp s := Real.exp_pos s
  calc P {ω | ¬ Good (K ω)} ≤ P N + P {ω | ENNReal.ofReal (Real.exp s) ≤ E ω} :=
        (measure_mono hbad).trans (measure_union_le _ _)
    _ = P {ω | ENNReal.ofReal (Real.exp s) ≤ E ω} := by rw [hN0, zero_add]
    _ ≤ (∫⁻ ω, E ω ∂P) / ENNReal.ofReal (Real.exp s) :=
        meas_ge_le_lintegral_div hEm.aemeasurable (ENNReal.ofReal_pos.2 hes).ne' ENNReal.ofReal_ne_top
    _ ≤ 2 / ENNReal.ofReal (Real.exp s) := by gcongr
    _ = ENNReal.ofReal (2 * Real.exp (-(1 / (480 * ar)) * Λ ^ 2)) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_div_of_pos hes]
        congr 1
        rw [div_eq_mul_inv, ← Real.exp_neg]
        congr 2
        rw [hs]; ring

end IGBlueprint.Lib.N31_1Fin
