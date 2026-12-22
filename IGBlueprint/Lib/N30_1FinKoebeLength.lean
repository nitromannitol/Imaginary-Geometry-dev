import IGBlueprint.Lib.N30_1FinKoebeInner
import IGBlueprint.Lib.KoebeArea
import InteractingSLE.Spec.Sobolev.CondMean
import InteractingSLE.Spec.Sec6.TraceDisk

/-!
# Length and area (`GoalLength`)

The area of the image of `1 < |ζ| < q` in polar coordinates (`length_area_polar`), Cauchy-Schwarz on
every circle (`length_cs`), and `∫ ds / s = log q`: if the bound failed on every circle, integration
over `s` would contradict the area.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal

namespace IGBlueprint.Lib.N30_1FinKoebe

/-- The energy of `a` on the circle of radius `s`. -/
def circE (a : ℂ → ℂ) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal s * ENNReal.ofReal (‖deriv a (circleMap 0 s θ)‖ ^ 2)

theorem length_measurable (a : ℂ → ℂ) : Measurable fun p : ℝ × ℝ =>
    ENNReal.ofReal p.1 * ENNReal.ofReal (‖deriv a (circleMap 0 p.1 p.2)‖ ^ 2) := by
  have h : Continuous fun p : ℝ × ℝ => circleMap 0 p.1 p.2 := by
    simp only [circleMap]; fun_prop
  exact (ENNReal.measurable_ofReal.comp measurable_fst).mul
    (ENNReal.measurable_ofReal.comp ((((measurable_deriv a).comp h.measurable).norm).pow_const 2))

theorem circE_measurable (a : ℂ → ℂ) : Measurable (circE a) :=
  Measurable.lintegral_prod_right' (length_measurable a)

/-- The area of the image in polar coordinates. -/
theorem length_area_polar {q : ℝ} {a : ℂ → ℂ} (hd : DifferentiableOn ℂ a (Ann 1 q))
    (hi : InjOn a (Ann 1 q)) : volume (a '' Ann 1 q) = ∫⁻ s in Ioo 1 q, circE a s := by
  have hU := isOpen_ann 1 q
  rw [KoebeArea.volume_image_eq_lintegral hU hd hU.measurableSet Subset.rfl hi,
    ← lintegral_indicator hU.measurableSet, ← Complex.lintegral_comp_polarCoord_symm]
  have hF : ∀ p : ℝ × ℝ, p ∈ polarCoord.target → ENNReal.ofReal p.1 •
      (Ann 1 q).indicator (fun z => ENNReal.ofReal (‖deriv a z‖ ^ 2)) (Complex.polarCoord.symm p) =
      (Ioo 1 q ×ˢ univ).indicator (fun p : ℝ × ℝ =>
        ENNReal.ofReal p.1 * ENNReal.ofReal (‖deriv a (circleMap 0 p.1 p.2)‖ ^ 2)) p := by
    intro p hp
    have hp0 : 0 < p.1 := hp.1
    have e : Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
      simp [circleMap, Complex.exp_mul_I]
    have hn : ‖circleMap 0 p.1 p.2‖ = p.1 := by rw [norm_circleMap_zero, abs_of_pos hp0]
    rw [e, smul_eq_mul]
    by_cases h : p.1 ∈ Ioo 1 q
    · rw [indicator_of_mem (show circleMap 0 p.1 p.2 ∈ Ann 1 q from
        ⟨by rw [hn]; exact h.1, by rw [hn]; exact h.2⟩), indicator_of_mem
        (show p ∈ Ioo 1 q ×ˢ univ from ⟨h, mem_univ _⟩)]
    · rw [indicator_of_notMem (fun h' : circleMap 0 p.1 p.2 ∈ Ann 1 q => h
        ⟨by rw [← hn]; exact h'.1, by rw [← hn]; exact h'.2⟩), mul_zero,
        indicator_of_notMem fun h' => h h'.1]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hF, polarCoord_target,
    setLIntegral_indicator (measurableSet_Ioo.prod MeasurableSet.univ), prod_inter_prod, univ_inter,
    inter_eq_left.2 (show Ioo (1 : ℝ) q ⊆ Ioi 0 from fun x hx => zero_lt_one.trans hx.1),
    Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod _ (length_measurable a).aemeasurable]
  rfl

/-- Cauchy-Schwarz on one circle. -/
theorem length_cs {q s : ℝ} {a : ℂ → ℂ} (hd : DifferentiableOn ℂ a (Ann 1 q)) (h1 : 1 < s)
    (h2 : s < q) :
    ENNReal.ofReal ((∫ θ in (0 : ℝ)..2 * π, s * ‖deriv a (circleMap 0 s θ)‖) ^ 2 / s) ≤
      ENNReal.ofReal (2 * π) * circE a s := by
  have hs0 : 0 < s := by linarith
  set f : ℝ → ℝ := fun θ => ‖deriv a (circleMap 0 s θ)‖ with hf
  have hfc : Continuous f :=
    (((hd.deriv (isOpen_ann 1 q)).continuousOn.mono (sphere_sub_ann h1 h2)).comp_continuous
      (continuous_circleMap _ _) fun θ => circleMap_mem_sphere _ hs0.le θ).norm
  have hf0 : ∀ θ, 0 ≤ f θ := fun θ => norm_nonneg _
  have hper : Function.Periodic f (2 * π) := fun θ => by simp only [hf, periodic_circleMap 0 s θ]
  have e1 := InteractingSLE.Sec6.lintegral_Ioo_pi_eq hfc hper hf0
  have hI : 0 ≤ ∫ θ in (0 : ℝ)..2 * π, f θ :=
    intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ => hf0 θ
  have cs := InteractingSLE.Sobolev.sq_lintegral_mul_le' (volume.restrict (Ioo (-π) π))
    (f := fun θ => ENNReal.ofReal (f θ)) (g := fun _ => 1)
    (ENNReal.measurable_ofReal.comp hfc.measurable).aemeasurable aemeasurable_const
  simp only [mul_one, one_pow, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, Real.volume_Ioo, one_mul] at cs
  rw [e1, ← ENNReal.ofReal_pow hI, show π - -π = 2 * π by ring] at cs
  have e2 : circE a s = ENNReal.ofReal s * ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (f θ) ^ 2 := by
    rw [circE, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    simp only [hf, ENNReal.ofReal_pow (norm_nonneg _)]
  have e3 : (∫ θ in (0 : ℝ)..2 * π, s * ‖deriv a (circleMap 0 s θ)‖) ^ 2 / s =
      s * (∫ θ in (0 : ℝ)..2 * π, f θ) ^ 2 := by
    rw [intervalIntegral.integral_const_mul, mul_pow, sq s]
    field_simp
    rfl
  rw [e3, e2, ENNReal.ofReal_mul hs0.le, mul_left_comm]
  rw [mul_comm (∫⁻ _ in _, _)] at cs
  exact mul_le_mul_right cs _

theorem length_log {q c : ℝ} (hq : 1 < q) (hc : 0 ≤ c) :
    ∫⁻ s in Ioo 1 q, ENNReal.ofReal (c / s) = ENNReal.ofReal (c * Real.log q) := by
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hq.le]
    simp only [div_eq_mul_inv]
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos one_pos (by linarith), div_one]
  · refine (ContinuousOn.integrableOn_Icc (a := 1) (b := q) ?_).mono_set Ioo_subset_Icc_self
    exact continuousOn_const.div continuousOn_id fun s hs => (zero_lt_one.trans_le hs.1).ne'
  · exact ae_restrict_of_forall_mem measurableSet_Ioo fun s hs =>
      div_nonneg hc (zero_lt_one.trans hs.1).le

theorem goalLength : GoalLength := by
  intro q a b hq had hai hbd hbi hba hbb
  set A := volume.real (a '' Ann 1 q)
  set B := volume.real (b '' Ann 1 q)
  have hA : volume (a '' Ann 1 q) = ENNReal.ofReal A := (ofReal_measureReal hba.measure_lt_top.ne).symm
  have hB : volume (b '' Ann 1 q) = ENNReal.ofReal B := (ofReal_measureReal hbb.measure_lt_top.ne).symm
  have hA0 : 0 ≤ A := measureReal_nonneg
  have hB0 : 0 ≤ B := measureReal_nonneg
  have hlog : 0 < Real.log q := Real.log_pos hq
  have hpi := Real.pi_pos
  set c := 2 * π / Real.log q * (A + B) with hc
  have hc0 : 0 ≤ c := by positivity
  by_contra hcon
  push Not at hcon
  have hlt : ∀ s ∈ Ioo 1 q, ENNReal.ofReal (c / s) <
      ENNReal.ofReal (2 * π) * (circE a s + circE b s) := by
    intro s hs
    have hs0 : 0 < s := zero_lt_one.trans hs.1
    have h := hcon s hs.1 hs.2
    refine lt_of_lt_of_le ?_ (mul_add (ENNReal.ofReal (2 * π)) _ _ ▸
      add_le_add (length_cs had hs.1 hs.2) (length_cs hbd hs.1 hs.2))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div]
    exact (ENNReal.ofReal_lt_ofReal_iff (div_pos (hc0.trans_lt h) hs0)).2
      (div_lt_div_of_pos_right h hs0)
  have hint := setLIntegral_strict_mono (μ := volume) (measurableSet_Ioo (a := (1 : ℝ)) (b := q))
    (by simp [hq]) (((circE_measurable a).add (circE_measurable b)).const_mul _)
    (by rw [length_log hq hc0]; exact ENNReal.ofReal_ne_top) (Eventually.of_forall hlt)
  simp only [Pi.add_apply] at hint
  rw [length_log hq hc0, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left (circE_measurable a), ← length_area_polar had hai,
    ← length_area_polar hbd hbi, hA, hB, ← ENNReal.ofReal_add hA0 hB0,
    ← ENNReal.ofReal_mul (by positivity)] at hint
  refine absurd hint (not_lt.2 (le_of_eq ?_))
  rw [hc]
  congr 1
  field_simp

end IGBlueprint.Lib.N30_1FinKoebe
