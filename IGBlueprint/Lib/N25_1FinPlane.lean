import IGBlueprint.Lib.N25_1FinProper
import IGBlueprint.Lib.N22_1FinLocalB

/-!
# Node 25.1: the characters of the plane field

The plane field with an unknown multiple of the period `r`: the characters of allowed tests, the
law of mean-zero pairings, and a criterion for decorrelation from the reduced field on a window.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real RealInnerProductSpace

namespace IGBlueprint.Lib.N25_1Fin

open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm LQGMetric.MarkovExt LQGMetric.MarkovGerm
  LQGMetric.MarkovGauss N21_2Fin

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {r : ℝ}
  {h : Ω → PlaneField}

theorem planeCov_eq_norm (ψ : TestC0) : planeCov ψ.1 ψ.1 = ‖pr ψ‖ ^ 2 := by
  rw [norm_pr_sq]
  unfold planeCov logCov
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  show _ = _
  ring

theorem pin_congr {V : Window} (hV : (points V).Nonempty) (hr : 0 < r) (g : Fld V) :
    fieldCongr r g ((Gauge.turns r).pin g) := by
  rw [N25_2Pin.pin_turns hV hr]; exact N25_2Pin.canon_congr r g

theorem resonant_zero {V : Window} {φ : Test V} (h : mass φ = 0) : resonant r φ :=
  ⟨0, by simp [h]⟩

/-- The characters of allowed tests are those of the plane field with period `r`. -/
def PlaneChar (r : ℝ) (P : Measure Ω) (h : Ω → PlaneField) : Prop :=
  ∀ χ : TestC, resonant r χ →
    ∫ x, cis (h x χ) ∂P = if mass χ = 0 then charGaussian 0 (planeCov χ χ) else 0

omit [IsProbabilityMeasure P] in
theorem planeChar_of_reduce (hr : 0 < r) (hh : Measurable h)
    (hl : P.map (fun x => reduceField r (h x)) = wpField r) : PlaneChar r P h := by
  intro χ hχ
  have : Fact (points (⊤ : Window)).Nonempty := ⟨⟨0, trivial⟩⟩
  have hm : Measurable fun x => reduceField r (h x) := (measurable_reduce r).comp hh
  rw [← (N22_1Fin.isWPField_wpField hr).2 χ hχ, ← hl,
    integral_map hm.aemeasurable (measurable_character hr hχ).aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun x => (character_reduce hr hχ (h x)).symm)

omit [IsProbabilityMeasure P] in
/-- Characters of the plane field. -/
theorem planeChar_of_law (hr : 0 < r) (hh : Measurable h)
    (hl : P.map h = (Background.plane r).law) : PlaneChar r P h := by
  intro χ hχ
  have hne : (points (⊤ : Window)).Nonempty := ⟨0, trivial⟩
  have hlaw : (Background.plane r).law =
      (wpField r).map (fun x : WPField r => (Gauge.turns r).localize ⊤ x.rep) := by
    unfold Background.law
    exact ite_eq_left rfl
  have hm : Measurable fun x : WPField r => (Gauge.turns r).localize ⊤ x.rep :=
    (N25_2Pin.measurable_pin_turns hne hr).comp
      ((N2_3R.measurable_restrictField le_rfl).comp (measurable_rep hr))
  have h1 : ∫ x, cis (h x χ) ∂P = ∫ g, cis (g χ) ∂(P.map h) :=
    (integral_map hh.aemeasurable (measurable_cis_pair χ).aestronglyMeasurable).symm
  rw [h1, hl, hlaw, integral_map hm.aemeasurable (measurable_cis_pair χ).aestronglyMeasurable,
    ← (N22_1Fin.isWPField_wpField hr).2 χ hχ]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show cis _ = cis (x.rep χ)
  have e : restrictField ⊤ x.rep = x.rep := N25_2.fld_ext fun φ => by
    rw [N2_3R.restrictField_apply le_rfl]
    congr 1
    ext z
    rw [N2_3R.asTest_eq le_rfl]
    exact congrFun (InteractingSLE.GFF.coe_testIncl le_rfl _) z
  show cis ((Gauge.turns r).pin (restrictField ⊤ x.rep) χ) = _
  rw [e]
  exact (cis_respects hχ _ _ (pin_congr hne hr _)).symm

theorem charGaussian_zero (v : ℝ) : charGaussian 0 v = egau v := by
  unfold charGaussian egau
  rw [Complex.ofReal_exp]; congr 1; push_cast; ring

omit [IsProbabilityMeasure P] in
theorem plane_char_zero (hl : PlaneChar r P h) (χ : TestC0) :
    ∫ x, cis (h x χ.1) ∂P = egau (‖pr χ‖ ^ 2) := by
  have hm : mass χ.1 = 0 := χ.2
  rw [hl _ (resonant_zero hm), ite_eq_left hm, charGaussian_zero, planeCov_eq_norm]

def smul0 (t : ℝ) (χ : TestC0) : TestC0 :=
  ⟨t • χ.1, by
    show ∫ z, t * χ.1 z = 0
    rw [integral_const_mul, χ.2, mul_zero]⟩

theorem integrable_testC (χ : TestC) : Integrable (χ : ℂ → ℝ) :=
  χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport

def sub0 (χ ψ : TestC0) : TestC0 :=
  ⟨χ.1 - ψ.1, by
    show ∫ z, (χ.1 z - ψ.1 z) = 0
    rw [integral_sub (integrable_testC _) (integrable_testC _), χ.2, ψ.2, sub_zero]⟩

theorem pr_smul (t : ℝ) (χ : TestC0) : pr (smul0 t χ) = t • pr χ := by
  unfold pr
  rw [← MemLp.toLp_const_smul]
  exact MemLp.toLp_congr _ _ (Eventually.of_forall fun ω => map_smul (gm ω) _ _)

theorem pr_sub (χ ψ : TestC0) : pr (sub0 χ ψ) = pr χ - pr ψ := by
  unfold pr
  rw [← MemLp.toLp_sub]
  exact MemLp.toLp_congr _ _ (Eventually.of_forall fun ω => map_sub (gm ω) _ _)

/-- A mean-zero pairing of the plane field is Gaussian with the norm of its vector. -/
theorem plane_map (hh : Measurable h) (hl : PlaneChar r P h)
    (χ : TestC0) : P.map (fun x => h x χ.1) = gaussianReal 0 ((‖pr χ‖ ^ 2).toNNReal) := by
  have hm : Measurable fun x => h x χ.1 := (measurable_distOn_apply χ.1).comp hh
  have : IsProbabilityMeasure (P.map fun x => h x χ.1) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply_real, integral_map hm.aemeasurable (by fun_prop), charFun_gaussianReal]
  have h1 := plane_char_zero hl (smul0 t χ)
  have h2 : ∫ x, Complex.exp (t * (h x χ.1 : ℝ) * Complex.I) ∂P =
      ∫ x, cis (h x (smul0 t χ).1) ∂P := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show _ = cis (h x (t • χ.1))
    rw [map_smul, smul_eq_mul]; unfold cis; push_cast; rfl
  rw [h2, h1, pr_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, egau, Complex.ofReal_exp,
    Real.coe_toNNReal _ (sq_nonneg _)]
  congr 1; push_cast; ring

theorem plane_memLp (hh : Measurable h) (hl : PlaneChar r P h)
    (χ : TestC0) : MemLp (fun x => h x χ.1) 2 P := by
  have hm : Measurable fun x => h x χ.1 := (measurable_distOn_apply χ.1).comp hh
  have h1 : MemLp id 2 (P.map fun x => h x χ.1) := by
    rw [plane_map hh hl]; exact memLp_id_gaussianReal 2
  exact h1.comp_measurePreserving ⟨hm, rfl⟩

theorem plane_norm (hh : Measurable h) (hl : PlaneChar r P h)
    (χ : TestC0) : ‖(plane_memLp hh hl χ).toLp _‖ = ‖pr χ‖ := by
  have hm : Measurable fun x => h x χ.1 := (measurable_distOn_apply χ.1).comp hh
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have h1 : ∫ x, h x χ.1 ^ 2 ∂P = ‖pr χ‖ ^ 2 := by
    have h2 := integral_map (μ := P) (φ := fun x => h x χ.1) hm.aemeasurable
      (f := fun y : ℝ => y ^ 2) (by fun_prop)
    rw [← h2, plane_map hh hl]
    have h3 := variance_id_gaussianReal (μ := 0) (v := (‖pr χ‖ ^ 2).toNNReal)
    rw [variance_of_integral_eq_zero (by fun_prop) (by simp),
      Real.coe_toNNReal _ (sq_nonneg _)] at h3
    exact h3
  rw [← h1]
  refine integral_congr_ae ?_
  filter_upwards [(plane_memLp hh hl χ).coeFn_toLp] with x hx
  rw [hx]; simp [sq]

/-! ### Decorrelation from the reduced field -/

theorem cos_eq (y : ℝ) : ((Real.cos y : ℝ) : ℂ) = (cis y + cis (-y)) / 2 := by
  unfold cis
  rw [Complex.ofReal_cos, Complex.cos]; congr 2; push_cast; ring_nf

theorem sin_eq (y : ℝ) : ((Real.sin y : ℝ) : ℂ) = (cis (-y) - cis y) * Complex.I / 2 := by
  unfold cis
  rw [Complex.ofReal_sin, Complex.sin]; congr 3; push_cast; ring_nf

theorem setIntegral_cis_of_char {O : Window} [Fact (points O).Nonempty] (hr : 0 < r)
    {X : Ω → ModField O r} (hX : Measurable X) {Y : Ω → ℝ} (hY : Measurable Y) {c : ℝ}
    (hc : 0 ≤ c)
    (h1 : ∀ φ : Test O, resonant r φ →
      ∫ x, (X x).character φ * cis (Y x) ∂P = c * ∫ x, (X x).character φ ∂P)
    (h2 : ∀ φ : Test O, resonant r φ →
      ∫ x, (X x).character φ * cis (-Y x) ∂P = c * ∫ x, (X x).character φ ∂P)
    {A : Set (ModField O r)} (hA : MeasurableSet A) :
    ∫ x in X ⁻¹' A, cis (Y x) ∂P = P.real (X ⁻¹' A) • (c : ℂ) := by
  have hchm : ∀ φ : Test O, resonant r φ → Measurable fun x => (X x).character φ := fun φ hφ =>
    (measurable_character hr hφ).comp hX
  have hchn : ∀ (φ : Test O) x, ‖(X x).character φ‖ ≤ 1 := fun φ x => (norm_cis _).le
  have hi : ∀ (φ : Test O), resonant r φ → ∀ g : Ω → ℂ, Measurable g → (∀ x, ‖g x‖ ≤ 1) →
      Integrable (fun x => (X x).character φ * g x) P := fun φ hφ g hg hg1 =>
    (integrable_const (1 : ℝ)).mono' ((hchm φ hφ).mul hg).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [norm_mul]; nlinarith [hchn φ x, norm_nonneg ((X x).character φ), norm_nonneg (g x), hg1 x])
  -- a bounded weight with proportional characters has proportional integrals
  have key : ∀ (w : Ω → ℝ) (a : ℝ), Measurable w → (∀ x, 0 ≤ w x) → (∀ x, w x ≤ 2) → 0 ≤ a →
      (∀ φ : Test O, resonant r φ →
        ∫ x, (X x).character φ * (w x : ℂ) ∂P = a * ∫ x, (X x).character φ ∂P) →
      ∫ x in X ⁻¹' A, w x ∂P = a * P.real (X ⁻¹' A) := by
    intro w a hw hw0 hw2 ha hwa
    have hwi : Integrable w P := (integrable_const (2 : ℝ)).mono' hw.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hw0 x)]; exact hw2 x)
    have hfin : IsFiniteMeasure (P.withDensity fun x => ENNReal.ofReal (w x)) :=
      isFiniteMeasure_withDensity_ofReal hwi.2
    have e : (P.withDensity fun x => ENNReal.ofReal (w x)).map X =
        ENNReal.ofReal a • P.map X := by
      have : IsFiniteMeasure (ENNReal.ofReal a • P.map X) := by
        have : IsProbabilityMeasure (P.map X) :=
          (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
        exact ⟨by simp [ENNReal.ofReal_lt_top]⟩
      refine finite_law hr fun φ hφ => ?_
      rw [integral_smul_measure, integral_map hX.aemeasurable
        (measurable_character hr hφ).aestronglyMeasurable, integral_map hX.aemeasurable
        (measurable_character hr hφ).aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ENNReal.toReal_ofReal ha,
        Complex.real_smul, ← hwa φ hφ]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      show (ENNReal.ofReal (w x)).toReal • _ = _
      rw [ENNReal.toReal_ofReal (hw0 x), Complex.real_smul, mul_comm]
    have h3 := congrArg (fun μ : Measure (ModField O r) => (μ A).toReal) e
    simp only [Measure.map_apply hX hA, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal ha, withDensity_apply _ (hX hA)] at h3
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hw0) hw.aestronglyMeasurable, h3]
    rfl
  have hcism : Measurable fun x => cis (Y x) := measurable_cis.comp hY
  have hcism' : Measurable fun x => cis (-Y x) := measurable_cis.comp hY.neg
  have hcos := key (fun x => 1 + Real.cos (Y x)) (1 + c) (by fun_prop)
    (fun x => by linarith [Real.neg_one_le_cos (Y x)]) (fun x => by linarith [Real.cos_le_one (Y x)])
    (by linarith) fun φ hφ => by
      have e : ∀ x, (X x).character φ * ((1 + Real.cos (Y x) : ℝ) : ℂ) = (X x).character φ * 1 +
          (((X x).character φ * cis (Y x)) / 2 + ((X x).character φ * cis (-Y x)) / 2) :=
        fun x => by rw [Complex.ofReal_add, cos_eq, Complex.ofReal_one]; ring
      simp only [e]
      have i1 := (hi φ hφ _ hcism fun x => (norm_cis _).le).div_const 2
      have i2 := (hi φ hφ _ hcism' fun x => (norm_cis _).le).div_const 2
      have i3 : Integrable (fun x => (X x).character φ * cis (Y x) / 2 +
        (X x).character φ * cis (-Y x) / 2) P := i1.add i2
      rw [integral_add (hi φ hφ (fun _ => 1) measurable_const (by simp)) i3, integral_add i1 i2,
        integral_div, integral_div, h1 φ hφ, h2 φ hφ]
      simp only [mul_one]; push_cast; ring
  have hsin := key (fun x => 1 + Real.sin (Y x)) 1 (by fun_prop)
    (fun x => by linarith [Real.neg_one_le_sin (Y x)]) (fun x => by linarith [Real.sin_le_one (Y x)])
    zero_le_one fun φ hφ => by
      have e : ∀ x, (X x).character φ * ((1 + Real.sin (Y x) : ℝ) : ℂ) = (X x).character φ * 1 +
          (((X x).character φ * cis (-Y x)) * (Complex.I / 2) -
            ((X x).character φ * cis (Y x)) * (Complex.I / 2)) :=
        fun x => by rw [Complex.ofReal_add, sin_eq, Complex.ofReal_one]; ring
      simp only [e]
      have i1 := (hi φ hφ _ hcism fun x => (norm_cis _).le).mul_const (Complex.I / 2)
      have i2 := (hi φ hφ _ hcism' fun x => (norm_cis _).le).mul_const (Complex.I / 2)
      have i3 : Integrable (fun x => (X x).character φ * cis (-Y x) * (Complex.I / 2) -
        (X x).character φ * cis (Y x) * (Complex.I / 2)) P := i2.sub i1
      rw [integral_add (hi φ hφ (fun _ => 1) measurable_const (by simp)) i3, integral_sub i2 i1,
        integral_mul_const, integral_mul_const, integral_mul_const, h1 φ hφ, h2 φ hφ]
      simp only [mul_one]; push_cast; ring
  have hcosi : Integrable (fun x => Real.cos (Y x)) P :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x => Real.abs_cos_le_one _)
  have hsini : Integrable (fun x => Real.sin (Y x)) P :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x => Real.abs_sin_le_one _)
  rw [integral_add (integrable_const _).integrableOn hcosi.integrableOn, setIntegral_const,
    smul_eq_mul, mul_one] at hcos
  rw [integral_add (integrable_const _).integrableOn hsini.integrableOn, setIntegral_const,
    smul_eq_mul, mul_one] at hsin
  have e : ∀ x, cis (Y x) = ((Real.cos (Y x) : ℝ) : ℂ) + ((Real.sin (Y x) : ℝ) : ℂ) * Complex.I :=
    fun x => by unfold cis; rw [Complex.exp_mul_I]; push_cast; rfl
  simp only [e]
  have j1 : Integrable (fun x => ((Real.cos (Y x) : ℝ) : ℂ)) (P.restrict (X ⁻¹' A)) :=
    hcosi.integrableOn.ofReal
  have j2 : Integrable (fun x => ((Real.sin (Y x) : ℝ) : ℂ) * Complex.I) (P.restrict (X ⁻¹' A)) :=
    (hsini.integrableOn (s := X ⁻¹' A)).ofReal.mul_const _
  rw [integral_add j1 j2, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal,
    show ∫ x in X ⁻¹' A, Real.cos (Y x) ∂P = c * P.real (X ⁻¹' A) by linarith,
    show ∫ x in X ⁻¹' A, Real.sin (Y x) ∂P = 0 by linarith, Complex.real_smul]
  push_cast; ring

end IGBlueprint.Lib.N25_1Fin
