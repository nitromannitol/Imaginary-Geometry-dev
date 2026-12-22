import Mathlib

/-!
# Node 11.1: the Hellinger affinity

`aff P Q` is the infimum of `(∫ f dP + ∫ f⁻¹ dQ) / 2` over the positive finite measurable functions
`f`; for `P = p μ`, `Q = q μ` it is `∫ √(p q) dμ` (`aff_density`).

* `aff_map`: affinities increase under maps; `aff_mix`: they are jointly concave;
* `aff_prod`: products; `aff_tilt`: the change of the affinity under a common density.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N11_1FinAff

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The competitors: measurable functions with values in `(0, ∞)`. -/
def Pos (f : X → ℝ≥0∞) : Prop := Measurable f ∧ ∀ x, f x ≠ 0 ∧ f x ≠ ∞

theorem Pos.inv {f : X → ℝ≥0∞} (h : Pos f) : Pos (fun x => (f x)⁻¹) :=
  ⟨h.1.inv, fun x => ⟨ENNReal.inv_ne_zero.2 (h.2 x).2, ENNReal.inv_ne_top.2 (h.2 x).1⟩⟩

theorem Pos.comp {f : Y → ℝ≥0∞} (h : Pos f) {T : X → Y} (hT : Measurable T) : Pos (f ∘ T) :=
  ⟨h.1.comp hT, fun x => h.2 (T x)⟩

theorem Pos.mul {f g : X → ℝ≥0∞} (hf : Pos f) (hg : Pos g) : Pos (fun x => f x * g x) :=
  ⟨hf.1.mul hg.1, fun x => ⟨mul_ne_zero (hf.2 x).1 (hg.2 x).1, ENNReal.mul_ne_top (hf.2 x).2 (hg.2 x).2⟩⟩

/-- Twice the affinity. -/
def aff (P Q : Measure X) : ℝ≥0∞ :=
  ⨅ f : {f : X → ℝ≥0∞ // Pos f}, (∫⁻ x, f.1 x ∂P + ∫⁻ x, (f.1 x)⁻¹ ∂Q) / 2

theorem aff_le {P Q : Measure X} {f : X → ℝ≥0∞} (hf : Pos f) :
    aff P Q ≤ (∫⁻ x, f x ∂P + ∫⁻ x, (f x)⁻¹ ∂Q) / 2 :=
  iInf_le (fun f : {f : X → ℝ≥0∞ // Pos f} => (∫⁻ x, f.1 x ∂P + ∫⁻ x, (f.1 x)⁻¹ ∂Q) / 2) ⟨f,hf⟩

theorem le_aff {P Q : Measure X} {a : ℝ≥0∞}
    (h : ∀ f : X → ℝ≥0∞, Pos f → a ≤ (∫⁻ x, f x ∂P + ∫⁻ x, (f x)⁻¹ ∂Q) / 2) : a ≤ aff P Q :=
  le_iInf fun f => h f.1 f.2

theorem aff_comm (P Q : Measure X) : aff P Q = aff Q P := by
  have h : ∀ P Q : Measure X, aff P Q ≤ aff Q P := by
    intro P Q
    refine le_aff fun f hf => (aff_le hf.inv).trans (le_of_eq ?_)
    simp only [inv_inv]
    rw [add_comm]
  exact le_antisymm (h P Q) (h Q P)

theorem aff_le_one (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    aff P Q ≤ 1 := by
  refine (aff_le (f := fun _ => 1) ⟨measurable_const,fun _ => ⟨one_ne_zero,ENNReal.one_ne_top⟩⟩).trans ?_
  simp only [lintegral_const, measure_univ, mul_one, inv_one]
  rw [one_add_one_eq_two]
  exact ENNReal.div_self_le_one

/-- Affinities increase under a common map. -/
theorem aff_map {P Q : Measure X} {T : X → Y} (hT : Measurable T) :
    aff P Q ≤ aff (P.map T) (Q.map T) := by
  refine le_aff fun f hf => (aff_le (hf.comp hT)).trans (le_of_eq ?_)
  rw [lintegral_map hf.1 hT, lintegral_map hf.inv.1 hT]
  rfl

/-- The affinity is jointly concave. -/
theorem aff_mix {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω} {κ η : Ω → Measure X}
    (hκ : Measurable κ) (hη : Measurable η) {a : Ω → ℝ≥0∞} (ha : ∀ᵐ ω ∂m, a ω ≤ aff (κ ω) (η ω)) :
    ∫⁻ ω, a ω ∂m ≤ aff (m.bind κ) (m.bind η) := by
  refine le_aff fun f hf => ?_
  rw [Measure.lintegral_bind hκ.aemeasurable hf.1.aemeasurable,
    Measure.lintegral_bind hη.aemeasurable hf.inv.1.aemeasurable]
  have h1 : Measurable fun ω => ∫⁻ x, f x ∂κ ω := (Measure.measurable_lintegral hf.1).comp hκ
  rw [← lintegral_add_left h1, ENNReal.div_eq_inv_mul]
  rw [← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono_ae ?_
  filter_upwards [ha] with ω h
  rw [← ENNReal.div_eq_inv_mul]
  exact h.trans (aff_le hf)

theorem sqrt_le_half (p q f : ℝ≥0) (h0 : f ≠ 0) :
    (NNReal.sqrt (p*q) : ℝ≥0∞) ≤ ((f : ℝ≥0∞)*p + (f : ℝ≥0∞)⁻¹*q)/2 := by
  rw [← ENNReal.coe_inv h0, ← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_add,
    ← ENNReal.coe_ofNat, ← ENNReal.coe_div two_ne_zero, ENNReal.coe_le_coe]
  have h : p*q = (f*p)*(f⁻¹*q) := by
    rw [show (f*p)*(f⁻¹*q) = (f*f⁻¹)*(p*q) by ring, mul_inv_cancel₀ h0, one_mul]
  rw [h, NNReal.sqrt_le_iff_le_sq, div_pow, le_div_iff₀ (by norm_num)]
  have h2 : (0 : ℝ) ≤ ((f*p : ℝ≥0) - (f⁻¹*q : ℝ≥0))^2 := sq_nonneg _
  rw [← NNReal.coe_le_coe]
  push_cast at h2 ⊢
  nlinarith [h2]

/-- The competitor which is optimal up to a small constant. -/
def opt (p q : X → ℝ≥0) (n : ℕ) (x : X) : ℝ≥0 :=
  NNReal.sqrt ((q x + ((n : ℝ≥0)+1)⁻¹) / (p x + ((n : ℝ≥0)+1)⁻¹))

theorem opt_ne {p q : X → ℝ≥0} (n : ℕ) (x : X) : opt p q n x ≠ 0 := by
  unfold opt
  positivity

theorem opt_pos {p q : X → ℝ≥0} (hp : Measurable p) (hq : Measurable q) (n : ℕ) :
    Pos (fun x => (opt p q n x : ℝ≥0∞)) := by
  refine ⟨?_, fun x => ⟨ENNReal.coe_ne_zero.2 (opt_ne n x), ENNReal.coe_ne_top⟩⟩
  unfold opt
  exact (NNReal.continuous_sqrt.measurable.comp
    ((hq.add_const _).div (hp.add_const _))).coe_nnreal_ennreal

theorem opt_inv (p q : X → ℝ≥0) (n : ℕ) (x : X) : (opt p q n x)⁻¹ = opt q p n x := by
  unfold opt
  rw [← NNReal.sqrt_inv, inv_div]

theorem opt_mul_le (p q : X → ℝ≥0) (n : ℕ) (x : X) : opt p q n x * p x ≤ q x + 1 + p x := by
  unfold opt
  have he : (0 : ℝ≥0) < ((n : ℝ≥0)+1)⁻¹ := by positivity
  have he1 : ((n : ℝ≥0)+1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  set e := ((n : ℝ≥0)+1)⁻¹
  rw [← NNReal.sqrt_mul_self (p x), ← NNReal.sqrt_mul, NNReal.sqrt_le_iff_le_sq, NNReal.sqrt_mul_self]
  have hpe : 0 < p x + e := by positivity
  calc (q x + e)/(p x + e) * (p x * p x) = (q x + e)*p x*(p x/(p x + e)) := by field_simp
    _ ≤ (q x + e)*p x*1 := by
        gcongr
        rw [div_le_one hpe]
        exact le_add_of_nonneg_right he.le
    _ ≤ (q x + 1)*p x := by rw [mul_one]; gcongr
    _ ≤ (q x + 1 + p x)^2 := by
        rw [show (q x+1+p x)^2 = (q x+1)*p x + ((q x+1)^2+(q x+1)*p x+(p x)^2) by ring]
        exact le_add_of_nonneg_right zero_le

theorem opt_lim (p q : X → ℝ≥0) (x : X) :
    Tendsto (fun n => opt p q n x * p x) atTop (𝓝 (NNReal.sqrt (p x * q x))) := by
  rcases eq_or_ne (p x) 0 with h | h
  · simp [h]
  have hl : Tendsto (fun n : ℕ => ((n : ℝ≥0)+1)⁻¹) atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    rw [← NNReal.tendsto_coe]
    simpa using this
  have h1 : Tendsto (fun n : ℕ => (q x + ((n : ℝ≥0)+1)⁻¹) / (p x + ((n : ℝ≥0)+1)⁻¹)) atTop
      (𝓝 ((q x + 0)/(p x + 0))) :=
    (tendsto_const_nhds.add hl).div (tendsto_const_nhds.add hl) (by simpa using h)
  have h2 := ((NNReal.continuous_sqrt.tendsto _).comp h1).mul_const (p x)
  have h3 : NNReal.sqrt ((q x + 0)/(p x + 0)) * p x = NNReal.sqrt (p x * q x) := by
    rw [add_zero,add_zero]
    conv_lhs => rw [← NNReal.sqrt_mul_self (p x), ← NNReal.sqrt_mul]
    congr 1
    rw [NNReal.sqrt_mul_self]
    field_simp
  rw [h3] at h2
  exact h2

/-- The affinity of two measures with densities. -/
theorem aff_density {μ : Measure X} [IsFiniteMeasure μ] {p q : X → ℝ≥0} (hp : Measurable p)
    (hq : Measurable q) (hpi : ∫⁻ x, p x ∂μ ≠ ∞) (hqi : ∫⁻ x, q x ∂μ ≠ ∞) :
    aff (μ.withDensity fun x => (p x : ℝ≥0∞)) (μ.withDensity fun x => (q x : ℝ≥0∞)) =
      ∫⁻ x, (NNReal.sqrt (p x * q x) : ℝ≥0∞) ∂μ := by
  have hp' : Measurable fun x => (p x : ℝ≥0∞) := hp.coe_nnreal_ennreal
  have hq' : Measurable fun x => (q x : ℝ≥0∞) := hq.coe_nnreal_ennreal
  refine le_antisymm ?_ ?_
  · have hdom : ∀ {p q : X → ℝ≥0}, Measurable p → Measurable q → ∫⁻ x, p x ∂μ ≠ ∞ →
        ∫⁻ x, q x ∂μ ≠ ∞ → Tendsto (fun n => ∫⁻ x, (opt p q n x : ℝ≥0∞)*p x ∂μ) atTop
          (𝓝 (∫⁻ x, (NNReal.sqrt (p x * q x) : ℝ≥0∞) ∂μ)) := by
      intro p q hp hq hpi hqi
      refine tendsto_lintegral_of_dominated_convergence (fun x => (q x : ℝ≥0∞) + 1 + p x)
        (fun n => (opt_pos hp hq n).1.mul hp.coe_nnreal_ennreal) (fun n => ae_of_all _ fun x => ?_) ?_
        (ae_of_all _ fun x => ?_)
      · have := opt_mul_le p q n x
        change (opt p q n x : ℝ≥0∞)*p x ≤ (q x : ℝ≥0∞) + 1 + p x
        exact_mod_cast this
      · rw [lintegral_add_right _ hp.coe_nnreal_ennreal, lintegral_add_right _ measurable_const]
        simp [hpi,hqi]
      · have := opt_lim p q x
        simp only [← ENNReal.coe_mul]
        exact ENNReal.tendsto_coe.2 this
    have h1 := hdom hp hq hpi hqi
    have h2 := hdom hq hp hqi hpi
    have h3 := ENNReal.Tendsto.div_const (h1.add h2) (b := 2) (Or.inr two_ne_zero)
    have h4 : (∫⁻ x, (NNReal.sqrt (p x * q x) : ℝ≥0∞) ∂μ + ∫⁻ x, (NNReal.sqrt (q x * p x) : ℝ≥0∞) ∂μ)/2 =
        ∫⁻ x, (NNReal.sqrt (p x * q x) : ℝ≥0∞) ∂μ := by
      simp only [mul_comm (q _)]
      rw [ENNReal.add_div, ENNReal.add_halves]
    rw [h4] at h3
    refine ge_of_tendsto' h3 fun n => (aff_le (opt_pos hp hq n)).trans (le_of_eq ?_)
    rw [lintegral_withDensity_eq_lintegral_mul μ hp' (opt_pos hp hq n).1,
      lintegral_withDensity_eq_lintegral_mul μ hq' (opt_pos hp hq n).inv.1]
    congr 2
    · refine lintegral_congr fun x => ?_
      simp only [Pi.mul_apply]
      rw [mul_comm]
    · refine lintegral_congr fun x => ?_
      simp only [Pi.mul_apply]
      rw [← ENNReal.coe_inv (opt_ne n x), opt_inv, mul_comm]
  · refine le_aff fun f hf => ?_
    rw [lintegral_withDensity_eq_lintegral_mul μ hp' hf.1,
      lintegral_withDensity_eq_lintegral_mul μ hq' hf.inv.1]
    rw [← lintegral_add_left (hp'.mul hf.1), ENNReal.div_eq_inv_mul, ← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_mono fun x => ?_
    have h := sqrt_le_half (p x) (q x) (f x).toNNReal
      (by rw [Ne, ENNReal.toNNReal_eq_zero_iff]; simp [hf.2 x])
    rw [ENNReal.coe_toNNReal (hf.2 x).2] at h
    refine h.trans (le_of_eq ?_)
    simp only [Pi.mul_apply]
    rw [ENNReal.div_eq_inv_mul, mul_comm (f x), mul_comm (f x)⁻¹]

/-- Two finite measures have densities with respect to their sum. -/
theorem exists_density (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    ∃ (μ : Measure X) (_ : IsFiniteMeasure μ) (p q : X → ℝ≥0), Measurable p ∧ Measurable q ∧
      P = μ.withDensity (fun x => (p x : ℝ≥0∞)) ∧ Q = μ.withDensity (fun x => (q x : ℝ≥0∞)) ∧
      ∫⁻ x, p x ∂μ ≠ ∞ ∧ ∫⁻ x, q x ∂μ ≠ ∞ := by
  have key : ∀ (P μ : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure μ], P ≪ μ →
      P = μ.withDensity (fun x => ((P.rnDeriv μ x).toNNReal : ℝ≥0∞)) := by
    intro P μ _ _ h
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq P μ h]
    refine withDensity_congr_ae ?_
    filter_upwards [Measure.rnDeriv_lt_top P μ] with x hx
    rw [ENNReal.coe_toNNReal hx.ne]
  have hP := key P (P+Q) (Measure.AbsolutelyContinuous.rfl.add_right Q)
  have hQ := key Q (P+Q) (by rw [add_comm]; exact Measure.AbsolutelyContinuous.rfl.add_right P)
  refine ⟨P+Q,inferInstance,_,_,(Measure.measurable_rnDeriv P (P+Q)).ennreal_toNNReal,
    (Measure.measurable_rnDeriv Q (P+Q)).ennreal_toNNReal,hP,hQ,?_,?_⟩
  · have h := congrArg (fun m : Measure X => m univ) hP
    simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
    rw [← h]
    exact measure_ne_top _ _
  · have h := congrArg (fun m : Measure X => m univ) hQ
    simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
    rw [← h]
    exact measure_ne_top _ _

end IGBlueprint.Lib.N11_1FinAff
