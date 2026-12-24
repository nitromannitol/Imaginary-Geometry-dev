import IGBlueprint.Lib.N81_3FinReg

/-! # Node 81.3: the conditional law given the sum of three independent normal pieces

`a`, `m I`, `c` are independent and normal. `κ δ` is an explicit version of the conditional law of `(I, a)` given `a + m I + c = δ`: a density against the
product of the law of `I` and Lebesgue measure. `disint` is the disintegration, `lint_κ` the formula by regression, `mid` the law of `m I` under `κ δ`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N81_3Fin

open IGBlueprint IGBlueprint.Lib

/-- Three independent normal pieces: `m I` with `I` of law `L`, and two normal variables of the same variance `V`. -/
structure Cut (𝕀 : Type) [MeasurableSpace 𝕀] where
  L : Measure 𝕀
  m : 𝕀 → ℝ
  ma : ℝ
  mc : ℝ
  mI : ℝ
  V : ℝ≥0
  vI : ℝ≥0
  prob : IsProbabilityMeasure L
  hm : Measurable m
  hV : V ≠ 0
  hvI : vI ≠ 0
  law : L.map m = gaussianReal mI vI

namespace Cut
variable {𝕀 : Type} [MeasurableSpace 𝕀] (C : Cut 𝕀)

instance : IsProbabilityMeasure C.L := C.prob

theorem hVV : C.V + C.V ≠ 0 := by have := C.hV; simpa using this
theorem hS : C.vI + (C.V + C.V) ≠ 0 := by have := C.hV; simp [this]

/-- The law of the sum. -/
def sum : Measure ℝ := gaussianReal (C.mI + (C.ma + C.mc)) (C.vI + (C.V + C.V))
instance : IsProbabilityMeasure C.sum := by unfold sum; infer_instance

/-- The density of the sum. -/
def dn (δ : ℝ) : ℝ := gaussianPDFReal (C.mI + (C.ma + C.mc)) (C.vI + (C.V + C.V)) δ
theorem dn_pos (δ : ℝ) : 0 < C.dn δ := gaussianPDFReal_pos _ _ _ C.hS
theorem dn_meas : Measurable C.dn := measurable_gaussianPDFReal _ _

/-- The conditional density. -/
def dens (δ : ℝ) (y : 𝕀 × ℝ) : ℝ := gaussianPDFReal C.ma C.V y.2 * gaussianPDFReal C.mc C.V (δ - C.m y.1 - y.2) / C.dn δ

theorem dens_meas : Measurable fun x : ℝ × (𝕀 × ℝ) => C.dens x.1 x.2 := by
  have h1 := measurable_gaussianPDFReal C.ma C.V
  have h2 := measurable_gaussianPDFReal C.mc C.V
  have h3 := C.dn_meas
  have h4 := C.hm
  unfold dens; fun_prop

/-- The conditional law of `(I, a)` given that the sum is `δ`. -/
def κ (δ : ℝ) : Measure (𝕀 × ℝ) := (C.L.prod volume).withDensity fun y => ENNReal.ofReal (C.dens δ y)

theorem lint_dens (δ : ℝ) {Φ : 𝕀 × ℝ → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ y, Φ y ∂C.κ δ = ∫⁻ y, ENNReal.ofReal (C.dens δ y) * Φ y ∂C.L.prod volume := by
  have hd : Measurable fun y => ENNReal.ofReal (C.dens δ y) := (C.dens_meas.comp measurable_prodMk_left).ennreal_ofReal
  unfold κ
  rw [lintegral_withDensity_eq_lintegral_mul _ hd hΦ]
  rfl

theorem κ_measurable : Measurable C.κ := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have h : ∀ δ, C.κ δ A = ∫⁻ y, ENNReal.ofReal (C.dens δ y) * A.indicator 1 y ∂C.L.prod volume := fun δ => by
    rw [← C.lint_dens δ (measurable_one.indicator hA), lintegral_indicator_one hA]
  simp only [h]
  have hm : Measurable fun x : ℝ × (𝕀 × ℝ) => ENNReal.ofReal (C.dens x.1 x.2) * A.indicator 1 x.2 :=
    C.dens_meas.ennreal_ofReal.mul ((measurable_one.indicator hA).comp measurable_snd)
  exact hm.lintegral_prod_right'

/-- **The disintegration** with respect to the sum. -/
theorem disint {Φ : ℝ × (𝕀 × ℝ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ I, ∫⁻ a, ∫⁻ c, Φ (a + C.m I + c, (I, a)) ∂gaussianReal C.mc C.V ∂gaussianReal C.ma C.V ∂C.L =
      ∫⁻ δ, ∫⁻ y, Φ (δ, y) ∂C.κ δ ∂C.sum := by
  have hm := C.hm
  have g1 : Measurable fun x => gaussianPDF C.ma C.V x := measurable_gaussianPDF _ _
  have g2 : Measurable fun x => gaussianPDF C.mc C.V x := measurable_gaussianPDF _ _
  have hΨ : Measurable fun x : (𝕀 × ℝ) × ℝ => gaussianPDF C.ma C.V x.1.2 * (gaussianPDF C.mc C.V (x.2 - C.m x.1.1 - x.1.2) * Φ (x.2, x.1)) := by
    fun_prop
  have e1 : ∀ (I : 𝕀) (a : ℝ), ∫⁻ c, Φ (a + C.m I + c, (I, a)) ∂gaussianReal C.mc C.V =
      ∫⁻ δ, gaussianPDF C.mc C.V (δ - C.m I - a) * Φ (δ, (I, a)) := fun I a => by
    have hf : Measurable fun c => Φ (a + C.m I + c, (I, a)) := by fun_prop
    rw [gaussianReal_of_var_ne_zero _ C.hV, lintegral_withDensity_eq_lintegral_mul _ g2 hf]
    rw [← lintegral_add_left_eq_self (fun δ => gaussianPDF C.mc C.V (δ - C.m I - a) * Φ (δ, (I, a))) (a + C.m I)]
    refine lintegral_congr fun c => ?_
    show gaussianPDF C.mc C.V c * _ = _
    congr 2
    ring
  have e2 : ∀ I : 𝕀, ∫⁻ a, ∫⁻ c, Φ (a + C.m I + c, (I, a)) ∂gaussianReal C.mc C.V ∂gaussianReal C.ma C.V =
      ∫⁻ a, ∫⁻ δ, gaussianPDF C.ma C.V a * (gaussianPDF C.mc C.V (δ - C.m I - a) * Φ (δ, (I, a))) := fun I => by
    simp only [e1]
    have hf : Measurable fun a => ∫⁻ δ, gaussianPDF C.mc C.V (δ - C.m I - a) * Φ (δ, (I, a)) := by
      have : Measurable fun x : ℝ × ℝ => gaussianPDF C.mc C.V (x.2 - C.m I - x.1) * Φ (x.2, (I, x.1)) := by fun_prop
      exact this.lintegral_prod_right'
    rw [gaussianReal_of_var_ne_zero _ C.hV, lintegral_withDensity_eq_lintegral_mul _ g1 hf]
    refine lintegral_congr fun a => ?_
    show gaussianPDF C.ma C.V a * _ = _
    rw [lintegral_const_mul _ (by fun_prop)]
  simp only [e2]
  have hκ : Measurable fun δ => ∫⁻ y, Φ (δ, y) ∂C.κ δ := by
    have h : ∀ δ, ∫⁻ y, Φ (δ, y) ∂C.κ δ = ∫⁻ y, ENNReal.ofReal (C.dens δ y) * Φ (δ, y) ∂C.L.prod volume := fun δ => C.lint_dens δ (by fun_prop)
    simp only [h]
    have hd := C.dens_meas
    have hm : Measurable fun x : ℝ × (𝕀 × ℝ) => ENNReal.ofReal (C.dens x.1 x.2) * Φ x := by fun_prop
    exact hm.lintegral_prod_right'
  have hg : Measurable fun x : 𝕀 × ℝ => ∫⁻ δ, gaussianPDF C.ma C.V x.2 * (gaussianPDF C.mc C.V (δ - C.m x.1 - x.2) * Φ (δ, x)) :=
    hΨ.lintegral_prod_right'
  rw [← lintegral_prod _ hg.aemeasurable, lintegral_lintegral_swap hΨ.aemeasurable]
  unfold sum
  rw [gaussianReal_of_var_ne_zero _ C.hS, lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hκ]
  refine lintegral_congr fun δ => ?_
  show _ = ENNReal.ofReal (C.dn δ) * ∫⁻ y, Φ (δ, y) ∂C.κ δ
  rw [C.lint_dens δ (by fun_prop), ← lintegral_const_mul _ (by have hd := C.dens_meas; fun_prop)]
  refine lintegral_congr fun y => ?_
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (C.dn_pos δ).le]
  congr 1
  show ENNReal.ofReal _ * ENNReal.ofReal _ = _
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  unfold dens
  rw [mul_div_cancel₀ _ (C.dn_pos δ).ne']

/-- The density of `I` given the sum. -/
def rat (δ : ℝ) (I : 𝕀) : ℝ := gaussianPDFReal (C.ma + C.mc) (C.V + C.V) (δ - C.m I) / C.dn δ
/-- The mean of `a` given `I` and the sum. -/
def mn (δ : ℝ) (I : 𝕀) : ℝ := C.ma + C.V/(C.V+C.V)*(δ - C.m I - C.ma - C.mc)
/-- The variance of `a` given `I` and the sum. -/
def vr : ℝ≥0 := C.V*C.V/(C.V+C.V)

theorem vr_ne : C.vr ≠ 0 := by have := C.hV; have := C.hVV; unfold vr; positivity

theorem rat_nonneg (δ : ℝ) (I : 𝕀) : 0 ≤ C.rat δ I := div_nonneg (gaussianPDFReal_nonneg _ _ _) (C.dn_pos δ).le
theorem rat_meas (δ : ℝ) : Measurable (C.rat δ) :=
  ((measurable_gaussianPDFReal _ _).comp (measurable_const.sub C.hm)).div_const _

/-- **The conditional law by regression.** -/
theorem lint_κ (δ : ℝ) {Φ : 𝕀 × ℝ → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ y, Φ y ∂C.κ δ = ∫⁻ I, ENNReal.ofReal (C.rat δ I) * ∫⁻ a, Φ (I, a) ∂gaussianReal (C.mn δ I) C.vr ∂C.L := by
  have hd : Measurable fun y => ENNReal.ofReal (C.dens δ y) := (C.dens_meas.comp measurable_prodMk_left).ennreal_ofReal
  have hdΦ : Measurable fun y => ENNReal.ofReal (C.dens δ y) * Φ y := hd.mul hΦ
  rw [C.lint_dens δ hΦ, lintegral_prod _ hdΦ.aemeasurable]
  refine lintegral_congr fun I => ?_
  have hf : Measurable fun a => Φ (I, a) := by fun_prop
  rw [gaussianReal_of_var_ne_zero _ C.vr_ne, lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hf,
    ← lintegral_const_mul _ ((measurable_gaussianPDF _ _).mul hf)]
  refine lintegral_congr fun a => ?_
  show _ = ENNReal.ofReal _ * (ENNReal.ofReal _ * _)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (C.rat_nonneg δ I)]
  congr 2
  unfold dens rat
  rw [regress C.ma C.mc C.hV C.hV]
  simp only [mn, vr]
  ring

/-- The mean of `m I` given the sum. -/
def mm (δ : ℝ) : ℝ := C.mI + C.vI/(C.vI+(C.V+C.V))*(δ - C.mI - (C.ma + C.mc))
/-- The variance of `m I` given the sum. -/
def vm : ℝ≥0 := C.vI*(C.V+C.V)/(C.vI+(C.V+C.V))
theorem vm_ne : C.vm ≠ 0 := by have := C.hvI; have := C.hVV; have := C.hS; unfold vm; positivity

/-- **The law of `m I` given the sum.** -/
theorem mid (δ : ℝ) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ I, ENNReal.ofReal (C.rat δ I) * φ (C.m I) ∂C.L = ∫⁻ x, φ x ∂gaussianReal (C.mm δ) C.vm := by
  let g : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (gaussianPDFReal (C.ma + C.mc) (C.V + C.V) (δ - x) / C.dn δ) * φ x
  have hg : Measurable g := (((measurable_gaussianPDFReal _ _).comp (measurable_const.sub measurable_id)).div_const _).ennreal_ofReal.mul hφ
  have h1 : ∫⁻ I, ENNReal.ofReal (C.rat δ I) * φ (C.m I) ∂C.L = ∫⁻ x, g x ∂C.L.map C.m := (lintegral_map hg C.hm).symm
  rw [h1, C.law, gaussianReal_of_var_ne_zero _ C.hvI, lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hg,
    gaussianReal_of_var_ne_zero _ C.vm_ne, lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hφ]
  refine lintegral_congr fun x => ?_
  show ENNReal.ofReal _ * (ENNReal.ofReal _ * _) = ENNReal.ofReal _ * _
  rw [← mul_assoc, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 2
  rw [mul_div_assoc', regress C.mI (C.ma + C.mc) C.hvI C.hVV, mul_div_right_comm]
  show C.dn δ / C.dn δ * _ = _
  rw [div_self (C.dn_pos δ).ne', one_mul]
  simp only [mm, vm]
  push_cast
  rfl

theorem rat_mass (δ : ℝ) : ∫⁻ I, ENNReal.ofReal (C.rat δ I) ∂C.L = 1 := by
  have := C.mid δ (φ := fun _ => 1) measurable_const
  simpa using this

instance (δ : ℝ) : IsProbabilityMeasure (C.κ δ) := by
  refine ⟨?_⟩
  have := C.lint_κ δ (Φ := fun _ => 1) measurable_const
  simpa [C.rat_mass δ] using this

theorem rat_int (δ : ℝ) : Integrable (C.rat δ) C.L ∧ ∫ I, C.rat δ I ∂C.L = 1 := by
  have h := C.rat_mass δ
  refine ⟨⟨(C.rat_meas δ).aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (C.rat_nonneg δ)), h]; exact ENNReal.one_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (C.rat_nonneg δ)) (C.rat_meas δ).aestronglyMeasurable, h, ENNReal.toReal_one]

/-- The law of `m I` under the conditional law. -/
theorem κ_mid (δ : ℝ) : (C.κ δ).map (fun y => C.m y.1) = gaussianReal (C.mm δ) C.vm := by
  have hm := C.hm
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  rw [lintegral_map hφ (by fun_prop), C.lint_κ δ (Φ := fun y => φ (C.m y.1)) (by fun_prop), ← C.mid δ hφ]
  refine lintegral_congr fun I => ?_
  show _ * ∫⁻ _a, φ (C.m I) ∂_ = _
  rw [lintegral_const, measure_univ, mul_one]

end Cut
end IGBlueprint.Lib.N81_3Fin
