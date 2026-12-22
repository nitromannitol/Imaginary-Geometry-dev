import IGBlueprint.Lib.N11_1FinAff

/-!
# Node 11.1: products, common densities and the triangle inequality for affinities

* `aff_prod`: the affinity of products; `aff_tilt`: if `D Z₀ = Z₁` and `r Q₁ = D Q₀` with a constant `r`,
  then `aff Z₁ Q₀ = √r aff Z₀ Q₁`;
* `aff_close`: affinities are continuous in both arguments, in the Hellinger distance.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N11_1FinAff

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem aff_prod (P Q : Measure X) (P' Q' : Measure Y) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    [IsFiniteMeasure P'] [IsFiniteMeasure Q'] :
    aff (P.prod P') (Q.prod Q') = aff P Q * aff P' Q' := by
  obtain ⟨μ,_,p,q,hp,hq,rfl,rfl,hpi,hqi⟩ := exists_density P Q
  obtain ⟨ν,_,p',q',hp',hq',rfl,rfl,hpi',hqi'⟩ := exists_density P' Q'
  have h : ∀ {p : X → ℝ≥0} {p' : Y → ℝ≥0}, Measurable p → Measurable p' →
      (μ.withDensity fun x => (p x : ℝ≥0∞)).prod (ν.withDensity fun x => (p' x : ℝ≥0∞)) =
        (μ.prod ν).withDensity fun z => ((p z.1 * p' z.2 : ℝ≥0) : ℝ≥0∞) := by
    intro p p' hp hp'
    rw [prod_withDensity hp.coe_nnreal_ennreal hp'.coe_nnreal_ennreal]
    simp only [ENNReal.coe_mul]
  have hi : ∀ {p : X → ℝ≥0} {p' : Y → ℝ≥0}, Measurable p → Measurable p' → ∫⁻ x, p x ∂μ ≠ ∞ →
      ∫⁻ x, p' x ∂ν ≠ ∞ → ∫⁻ z, ((p z.1 * p' z.2 : ℝ≥0) : ℝ≥0∞) ∂μ.prod ν ≠ ∞ := by
    intro p p' hp hp' h1 h2
    simp only [ENNReal.coe_mul]
    rw [lintegral_prod_mul hp.coe_nnreal_ennreal.aemeasurable hp'.coe_nnreal_ennreal.aemeasurable]
    exact ENNReal.mul_ne_top h1 h2
  have hmul : ∀ {p : X → ℝ≥0} {p' : Y → ℝ≥0}, Measurable p → Measurable p' →
      Measurable fun z : X × Y => p z.1 * p' z.2 := fun hp hp' =>
    (hp.comp measurable_fst).mul (hp'.comp measurable_snd)
  rw [h hp hp', h hq hq', aff_density (hmul hp hp') (hmul hq hq') (hi hp hp' hpi hpi')
    (hi hq hq' hqi hqi'), aff_density hp hq hpi hqi, aff_density hp' hq' hpi' hqi']
  rw [← lintegral_prod_mul]
  · refine lintegral_congr fun z => ?_
    rw [← ENNReal.coe_mul, ← NNReal.sqrt_mul]
    congr 2
    ring
  · exact (NNReal.continuous_sqrt.measurable.comp (hp.mul hq)).coe_nnreal_ennreal.aemeasurable
  · exact (NNReal.continuous_sqrt.measurable.comp (hp'.mul hq')).coe_nnreal_ennreal.aemeasurable

/-- One inequality of `aff_tilt`. -/
theorem aff_tilt_le {Z₀ Z₁ Q₀ Q₁ : Measure X} {D : X → ℝ≥0∞} (hD : Pos D) {r : ℝ≥0} (hr : r ≠ 0)
    (hZ : Z₁ = Z₀.withDensity D) (hQ : (r : ℝ≥0∞) • Q₁ = Q₀.withDensity D) :
    (NNReal.sqrt r : ℝ≥0∞) * aff Z₀ Q₁ ≤ aff Z₁ Q₀ := by
  have hs : (NNReal.sqrt r) ≠ 0 := by simpa using hr
  have hs' : (NNReal.sqrt r : ℝ≥0∞) ≠ 0 := by simpa using hr
  have hrr : (NNReal.sqrt r : ℝ≥0∞)*(NNReal.sqrt r : ℝ≥0∞) = r := by
    rw [← ENNReal.coe_mul, NNReal.mul_self_sqrt]
  refine le_aff fun f hf => ?_
  have hc : Pos (fun _ : X => (NNReal.sqrt r : ℝ≥0∞)⁻¹) :=
    ⟨measurable_const,fun _ => ⟨by simp,by simpa using hr⟩⟩
  have hg := hc.mul (hf.mul hD)
  have h1 := aff_le (P := Z₀) (Q := Q₁) hg
  have e1 : ∫⁻ x, f x ∂Z₁ = ∫⁻ x, D x * f x ∂Z₀ := by
    rw [hZ, lintegral_withDensity_eq_lintegral_mul _ hD.1 hf.1]
    rfl
  have e2 : ∫⁻ x, (f x)⁻¹ ∂Q₀ = r * ∫⁻ x, (f x)⁻¹*(D x)⁻¹ ∂Q₁ := by
    rw [← smul_eq_mul, ← lintegral_smul_measure, hQ,
      lintegral_withDensity_eq_lintegral_mul _ hD.1 (hf.inv.mul hD.inv).1]
    refine lintegral_congr fun x => ?_
    simp only [Pi.mul_apply]
    rw [mul_left_comm, ENNReal.mul_inv_cancel (hD.2 x).1 (hD.2 x).2, mul_one]
  have e3 : ∫⁻ x, (NNReal.sqrt r : ℝ≥0∞)⁻¹*(f x * D x) ∂Z₀ =
      (NNReal.sqrt r : ℝ≥0∞)⁻¹ * ∫⁻ x, D x * f x ∂Z₀ := by
    rw [lintegral_const_mul _ (hf.mul hD).1]
    simp only [mul_comm (D _)]
  have e4 : ∫⁻ x, ((NNReal.sqrt r : ℝ≥0∞)⁻¹*(f x * D x))⁻¹ ∂Q₁ =
      (NNReal.sqrt r : ℝ≥0∞) * ∫⁻ x, (f x)⁻¹*(D x)⁻¹ ∂Q₁ := by
    rw [← lintegral_const_mul _ (hf.inv.mul hD.inv).1]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simpa using hr)), inv_inv,
      ENNReal.mul_inv (Or.inl (hf.2 x).1) (Or.inl (hf.2 x).2)]
  refine (mul_le_mul_right h1 _).trans (le_of_eq ?_)
  rw [e3,e4,e1,e2, ← mul_div_assoc, mul_add, ← mul_assoc, ← mul_assoc, hrr,
    ENNReal.mul_inv_cancel hs' ENNReal.coe_ne_top, one_mul]

theorem aff_tilt {Z₀ Z₁ Q₀ Q₁ : Measure X} {D : X → ℝ≥0∞} (hD : Pos D) {r : ℝ≥0} (hr : r ≠ 0)
    (hZ : Z₁ = Z₀.withDensity D) (hQ : (r : ℝ≥0∞) • Q₁ = Q₀.withDensity D) :
    aff Z₁ Q₀ = (NNReal.sqrt r : ℝ≥0∞) * aff Z₀ Q₁ := by
  refine le_antisymm ?_ (aff_tilt_le hD hr hZ hQ)
  have hcancel : ∀ μ : Measure X, (μ.withDensity D).withDensity (fun x => (D x)⁻¹) = μ := by
    intro μ
    rw [← withDensity_mul _ hD.1 hD.inv.1]
    conv_rhs => rw [← withDensity_one (μ := μ)]
    congr 1
    ext x
    simp only [Pi.mul_apply, Pi.one_apply]
    exact ENNReal.mul_inv_cancel (hD.2 x).1 (hD.2 x).2
  have hr' : r⁻¹ ≠ 0 := inv_ne_zero hr
  have h := aff_tilt_le (Z₀ := Z₁) (Z₁ := Z₀) (Q₀ := Q₁) (Q₁ := Q₀) hD.inv hr' (by rw [hZ,hcancel]) (by
    have h2 : Q₁ = (r⁻¹ : ℝ≥0∞) • Q₀.withDensity D := by
      rw [← hQ, smul_smul, ENNReal.inv_mul_cancel (by simpa using hr) ENNReal.coe_ne_top, one_smul]
    rw [h2, withDensity_smul_measure, hcancel, ENNReal.coe_inv hr])
  have hs' : (NNReal.sqrt r : ℝ≥0∞) ≠ 0 := by simpa using hr
  calc aff Z₁ Q₀ = (NNReal.sqrt r : ℝ≥0∞) * ((NNReal.sqrt r⁻¹ : ℝ≥0) * aff Z₁ Q₀) := by
        rw [← mul_assoc, ← ENNReal.coe_mul, ← NNReal.sqrt_mul, mul_inv_cancel₀ hr]
        simp
    _ ≤ _ := mul_le_mul_right h _

theorem density_of_ac (P μ : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure μ] (h : P ≪ μ) :
    ∃ p : X → ℝ≥0, Measurable p ∧ P = μ.withDensity (fun x => (p x : ℝ≥0∞)) ∧
      ∫⁻ x, p x ∂μ = P univ := by
  have hP : P = μ.withDensity (fun x => ((P.rnDeriv μ x).toNNReal : ℝ≥0∞)) := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq P μ h]
    refine withDensity_congr_ae ?_
    filter_upwards [Measure.rnDeriv_lt_top P μ] with x hx
    rw [ENNReal.coe_toNNReal hx.ne]
  refine ⟨_,(Measure.measurable_rnDeriv P μ).ennreal_toNNReal,hP,?_⟩
  have h := congrArg (fun m : Measure X => m univ) hP
  simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  exact h.symm

/-- The real affinity. -/
def af (P Q : Measure X) : ℝ := (aff P Q).toReal

theorem af_comm (P Q : Measure X) : af P Q = af Q P := by unfold af; rw [aff_comm]

theorem af_nonneg (P Q : Measure X) : 0 ≤ af P Q := ENNReal.toReal_nonneg

theorem af_le_one (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    af P Q ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using aff_le_one P Q)

theorem sqrt_mul_sqrt_le (a b : ℝ≥0) : √(a : ℝ)*√(b : ℝ) ≤ (a : ℝ) + b := by
  have h1 : √(a : ℝ)*√(a : ℝ) = a := Real.mul_self_sqrt a.2
  have h2 : √(b : ℝ)*√(b : ℝ) = b := Real.mul_self_sqrt b.2
  have h3 : 0 ≤ √(a : ℝ)*√(b : ℝ) := by positivity
  nlinarith [mul_self_nonneg (√(a : ℝ) - √(b : ℝ))]

theorem af_density {μ : Measure X} [IsFiniteMeasure μ] {p q : X → ℝ≥0} (hp : Measurable p)
    (hq : Measurable q) (hpi : ∫⁻ x, p x ∂μ ≠ ∞) (hqi : ∫⁻ x, q x ∂μ ≠ ∞) :
    Integrable (fun x => √(p x)*√(q x)) μ ∧
    af (μ.withDensity fun x => (p x : ℝ≥0∞)) (μ.withDensity fun x => (q x : ℝ≥0∞)) =
      ∫ x, √(p x)*√(q x) ∂μ := by
  have hm : Measurable fun x => √(p x : ℝ)*√(q x : ℝ) := by fun_prop
  have hle : ∀ x, ‖√(p x : ℝ)*√(q x : ℝ)‖ ≤ ‖(p x : ℝ) + q x‖ := by
    intro x
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact sqrt_mul_sqrt_le (p x) (q x)
  have hcoe : ∀ {p : X → ℝ≥0}, Measurable p → ∫⁻ x, p x ∂μ ≠ ∞ → Integrable (fun x => (p x : ℝ)) μ :=
    fun hp h => ⟨hp.coe_nnreal_real.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_enorm]
      simpa using h.lt_top⟩
  have hi : Integrable (fun x => √(p x : ℝ)*√(q x : ℝ)) μ :=
    ((hcoe hp hpi).add (hcoe hq hqi)).mono hm.aestronglyMeasurable (ae_of_all _ hle)
  refine ⟨hi,?_⟩
  rw [af, aff_density hp hq hpi hqi, integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun x => by positivity) hm.aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal, ENNReal.coe_inj]
  rw [← NNReal.coe_inj, Real.coe_toNNReal _ (by positivity), Real.coe_sqrt, NNReal.coe_mul]
  exact Real.sqrt_mul (p x).2 _

/-- The affinity is continuous in the Hellinger distance. -/
theorem af_close (P P' Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    [IsProbabilityMeasure Q] : |af P Q - af P' Q| ≤ √(2*(1 - af P P')) := by
  let μ := P + P' + Q
  have h1 : P ≪ μ := (Measure.AbsolutelyContinuous.rfl.add_right P').add_right Q
  have h2 : P' ≪ μ := by
    have : P' ≪ P + P' := by rw [add_comm]; exact Measure.AbsolutelyContinuous.rfl.add_right P
    exact this.add_right Q
  have h3 : Q ≪ μ := by
    change Q ≪ P + P' + Q
    rw [add_comm]; exact Measure.AbsolutelyContinuous.rfl.add_right _
  obtain ⟨p,hp,eP,ip⟩ := density_of_ac P μ h1
  obtain ⟨p',hp',eP',ip'⟩ := density_of_ac P' μ h2
  obtain ⟨q,hq,eQ,iq⟩ := density_of_ac Q μ h3
  rw [measure_univ] at ip ip' iq
  have ip1 : ∫⁻ x, p x ∂μ ≠ ∞ := by rw [ip]; exact ENNReal.one_ne_top
  have ip1' : ∫⁻ x, p' x ∂μ ≠ ∞ := by rw [ip']; exact ENNReal.one_ne_top
  have iq1 : ∫⁻ x, q x ∂μ ≠ ∞ := by rw [iq]; exact ENNReal.one_ne_top
  obtain ⟨i1,a1⟩ := af_density hp hq ip1 iq1
  obtain ⟨i2,a2⟩ := af_density hp' hq ip1' iq1
  obtain ⟨i3,a3⟩ := af_density hp hp' ip1 ip1'
  obtain ⟨i4,-⟩ := af_density hp hp ip1 ip1
  obtain ⟨i5,-⟩ := af_density hp' hp' ip1' ip1'
  obtain ⟨i6,-⟩ := af_density hq hq iq1 iq1
  rw [← eP, ← eQ] at a1
  rw [← eP', ← eQ] at a2
  rw [← eP, ← eP'] at a3
  have hone : ∀ {p : X → ℝ≥0}, Measurable p → ∫⁻ x, p x ∂μ = 1 → ∫ x, √(p x)*√(p x) ∂μ = 1 := by
    intro p hp h
    have : ∀ x, √(p x : ℝ)*√(p x : ℝ) = p x := fun x => Real.mul_self_sqrt (p x).2
    simp only [this]
    rw [integral_eq_lintegral_of_nonneg_ae (f := fun x => (p x : ℝ)) (ae_of_all _ fun x => (p x).2)
      hp.coe_nnreal_real.aestronglyMeasurable]
    simp only [ENNReal.ofReal_coe_nnreal, h]
    simp
  let u := fun x => √(p x : ℝ) - √(p' x : ℝ)
  let v := fun x => √(q x : ℝ)
  have hu2 : ∫ x, u x * u x ∂μ = 2*(1 - af P P') := by
    have : ∀ x, u x * u x = √(p x)*√(p x) + √(p' x)*√(p' x) - 2*(√(p x)*√(p' x)) := by
      intro x; simp only [u]; ring
    rw [integral_congr_ae (ae_of_all μ this)]
    have e1 := integral_sub (i4.add i5) (i3.const_mul 2)
    have e2 := integral_add i4 i5
    simp only [Pi.add_apply] at e1
    rw [e1, e2, integral_const_mul, hone hp ip, hone hp' ip', a3]
    ring
  have hiu : Integrable (fun x => u x * u x) μ := by
    have : (fun x => u x * u x) = fun x => √(p x)*√(p x) + √(p' x)*√(p' x) - 2*(√(p x)*√(p' x)) := by
      ext x; simp only [u]; ring
    rw [this]
    exact (i4.add i5).sub (i3.const_mul 2)
  have huv : Integrable (fun x => u x * v x) μ := by
    have : (fun x => u x * v x) = fun x => √(p x)*√(q x) - √(p' x)*√(q x) := by
      ext x; simp only [u,v]; ring
    rw [this]
    exact i1.sub i2
  have hd : af P Q - af P' Q = ∫ x, u x * v x ∂μ := by
    rw [a1,a2, ← integral_sub i1 i2]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [u,v]; ring
  have hcs : (∫ x, u x * v x ∂μ)^2 ≤ (∫ x, u x * u x ∂μ) * ∫ x, v x * v x ∂μ := by
    have hq0 : ∀ t : ℝ, 0 ≤ (∫ x, v x * v x ∂μ)*(t*t) + (2*∫ x, u x * v x ∂μ)*t + ∫ x, u x * u x ∂μ := by
      intro t
      have : (∫ x, v x * v x ∂μ)*(t*t) + (2*∫ x, u x * v x ∂μ)*t + ∫ x, u x * u x ∂μ =
          ∫ x, (u x + t*v x)^2 ∂μ := by
        have e : ∀ x, (u x + t*v x)^2 = (t*t)*(v x * v x) + (2*t)*(u x * v x) + u x * u x := by
          intro x; ring
        rw [integral_congr_ae (ae_of_all μ e)]
        have e1 := integral_add ((i6.const_mul (t*t)).add (huv.const_mul (2*t))) hiu
        have e2 := integral_add (i6.const_mul (t*t)) (huv.const_mul (2*t))
        simp only [Pi.add_apply] at e1
        rw [e1, e2, integral_const_mul, integral_const_mul]
        ring
      rw [this]
      exact integral_nonneg fun x => sq_nonneg _
    have := discrim_le_zero hq0
    rw [discrim] at this
    nlinarith
  rw [hd]
  have hv : ∫ x, v x * v x ∂μ = 1 := hone hq iq
  rw [hv, mul_one, hu2] at hcs
  exact Real.abs_le_sqrt hcs

end IGBlueprint.Lib.N11_1FinAff
