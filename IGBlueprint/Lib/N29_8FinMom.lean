import IGBlueprint.Lib.N29_8FinDrv

/-!
# Node 29.8: moments from characters

`mix_moments`: if the characters of `Y` are those of a mixture of Gaussian laws with means `m` and
variances `v`, then the first two moments of `Y` are the integrals of `m` and of `m ^ 2 + v`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_8Fin
open IGBlueprint IGBlueprint.Lib

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

theorem gauss_sq (m s : ℝ) : Integrable (fun x : ℝ => (m + s * x) ^ 2) (gaussianReal 0 1) ∧
    ∫ x, (m + s * x) ^ 2 ∂gaussianReal 0 1 = m ^ 2 + s ^ 2 ∧
    Integrable (fun x : ℝ => m + s * x) (gaussianReal 0 1) ∧ ∫ x, (m + s * x) ∂gaussianReal 0 1 = m := by
  have h2 : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal' 2 (by simp)
  have i1 : Integrable (fun x : ℝ => x) (gaussianReal 0 1) := h2.integrable one_le_two
  have i2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := h2.integrable_sq
  have e1 : ∫ x, x ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal
  have e2 : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    have h3 := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_sub h2] at h3
    simp only [id, Pi.pow_apply] at h3
    rw [e1] at h3
    simpa using h3
  have e : (fun x : ℝ => (m + s * x) ^ 2) = fun x => m ^ 2 + 2 * m * s * x + s ^ 2 * x ^ 2 := by
    funext x; ring
  have j1 : Integrable (fun x : ℝ => m ^ 2 + 2 * m * s * x) (gaussianReal 0 1) :=
    (integrable_const _).add (i1.const_mul _)
  refine ⟨?_, ?_, (integrable_const _).add (i1.const_mul _), ?_⟩
  · rw [e]; exact j1.add (i2.const_mul _)
  · rw [e, integral_add j1 (i2.const_mul _), integral_add (integrable_const _) (i1.const_mul _),
      integral_const_mul, integral_const_mul, e1, e2]
    simp
  · rw [integral_add (integrable_const _) (i1.const_mul _), integral_const_mul, e1]
    simp

/-- **Moments from characters.** -/
theorem mix_moments {Y m v : Ω → ℝ} (hY : MemLp Y 2 P) (hm : AEMeasurable m P) (hv : AEMeasurable v P)
    (h0 : ∀ᵐ x ∂P, 0 ≤ v x)
    (hc : ∀ l : ℝ, ∫ x, cis (l * Y x) ∂P = ∫ x, charGaussian (l * m x) (l ^ 2 * v x) ∂P) :
    Integrable m P ∧ Integrable (fun x => m x ^ 2 + v x) P ∧ ∫ x, m x ∂P = ∫ x, Y x ∂P ∧
      ∫ x, (m x ^ 2 + v x) ∂P = ∫ x, Y x ^ 2 ∂P := by
  set Q := P.prod (gaussianReal 0 1) with hQ
  set Z : Ω × ℝ → ℝ := fun y => m y.1 + Real.sqrt (v y.1) * y.2 with hZ
  have hZm : AEMeasurable Z Q := by
    have h1 : AEMeasurable (fun y : Ω × ℝ => m y.1) Q := hm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have h2 : AEMeasurable (fun y : Ω × ℝ => v y.1) Q := hv.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    exact h1.add (h2.sqrt.mul measurable_snd.aemeasurable)
  have hYm := hY.1.aemeasurable
  -- the two laws agree
  have hlaw : P.map Y = Q.map Z := by
    refine Measure.ext_of_charFun ?_
    funext l
    rw [charFun_apply_real, charFun_apply_real, integral_map hYm (by fun_prop), integral_map hZm (by fun_prop)]
    have e1 : ∀ x, Complex.exp (l * Y x * Complex.I) = cis (l * Y x) := fun x => by
      unfold cis; push_cast; rfl
    simp only [e1]
    rw [hc l]
    have hb : ∀ᵐ y ∂Q, ‖Complex.exp (l * Z y * Complex.I)‖ ≤ 1 := ae_of_all _ fun y => by
      rw [show (l : ℂ) * Z y * Complex.I = ((l * Z y : ℝ) : ℂ) * Complex.I by push_cast; rfl, Complex.norm_exp_ofReal_mul_I]
    have hi : Integrable (fun y => Complex.exp (l * Z y * Complex.I)) Q :=
      Integrable.of_bound (by
        have : AEMeasurable (fun y => Complex.exp (l * Z y * Complex.I)) Q := by fun_prop
        exact this.aestronglyMeasurable) 1 hb
    rw [integral_prod _ hi]
    refine integral_congr_ae ?_
    filter_upwards [h0] with x hx
    have e2 : ∀ g : ℝ, Complex.exp (l * Z (x, g) * Complex.I) =
        cis (l * m x) * Complex.exp (((l * Real.sqrt (v x) : ℝ) : ℂ) * g * Complex.I) := fun g => by
      simp only [hZ]; unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
    simp only [e2]
    rw [integral_const_mul, ← charFun_apply_real, charFun_gaussianReal]
    unfold cis charGaussian
    rw [← Complex.exp_add]
    congr 1
    have : (Real.sqrt (v x) : ℂ) ^ 2 = v x := by rw [← Complex.ofReal_pow, Real.sq_sqrt hx]
    push_cast
    rw [mul_pow, this]
    ring
  have hZ2 : MemLp Z 2 Q := by
    have h1 : MemLp id 2 (P.map Y) := (memLp_map_measure_iff aestronglyMeasurable_id hYm).2 hY
    rw [hlaw] at h1
    exact (memLp_map_measure_iff aestronglyMeasurable_id hZm).1 h1
  have i1 : Integrable Z Q := hZ2.integrable one_le_two
  have i2 : Integrable (fun y => Z y ^ 2) Q := hZ2.integrable_sq
  have s1 : ∀ x, ∫ g, Z (x, g) ∂gaussianReal 0 1 = m x := fun x =>
    (gauss_sq (m x) (Real.sqrt (v x))).2.2.2
  have s2 : ∀ᵐ x ∂P, ∫ g, Z (x, g) ^ 2 ∂gaussianReal 0 1 = m x ^ 2 + v x := by
    filter_upwards [h0] with x hx
    rw [← Real.sq_sqrt hx]
    simpa [Real.sqrt_sq_eq_abs] using (gauss_sq (m x) (Real.sqrt (v x))).2.1
  have t1 : ∫ x, Y x ∂P = ∫ y, Z y ∂Q := by
    have h1 := integral_map (μ := P) hYm (f := fun x : ℝ => x) aestronglyMeasurable_id
    have h2 := integral_map (μ := Q) hZm (f := fun x : ℝ => x) aestronglyMeasurable_id
    rw [← h1, hlaw, h2]
  have t2 : ∫ x, Y x ^ 2 ∂P = ∫ y, Z y ^ 2 ∂Q := by
    have h1 := integral_map (μ := P) hYm (f := fun x : ℝ => x ^ 2) (by fun_prop)
    have h2 := integral_map (μ := Q) hZm (f := fun x : ℝ => x ^ 2) (by fun_prop)
    rw [← h1, hlaw, h2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact i1.integral_prod_left.congr (ae_of_all _ s1)
  · exact i2.integral_prod_left.congr s2
  · rw [t1, integral_prod _ i1]; exact integral_congr_ae (ae_of_all _ fun x => (s1 x).symm)
  · rw [t2, integral_prod _ i2]; exact integral_congr_ae (s2.mono fun x h => h.symm)

end IGBlueprint.Lib.N29_8Fin
