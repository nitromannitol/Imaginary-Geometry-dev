import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Node 11.4: measures within a bounded factor of each other

A change of weight with a bounded exponent, seen after a map, changes the image measure by a
bounded factor; and a measure within a bounded factor of a reference has a bounded logarithmic
density, jointly measurable when both are kernels. Used for the departure stroke: the exterior
law of the departure comparison need not be jointly measurable, the reference is the law of the
front under the replaced data.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace IGBlueprint.Lib.N11_4Ext

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem map_withDensity_le {μ : Measure X} {F : X → Y} (hF : Measurable F) {g h : X → ℝ}
    {C : ℝ} (hgh : ∀ᵐ x ∂μ, g x ≤ C + h x) :
    (μ.withDensity fun x => ENNReal.ofReal (Real.exp (g x))).map F ≤
      ENNReal.ofReal (Real.exp C) •
        (μ.withDensity fun x => ENNReal.ofReal (Real.exp (h x))).map F := by
  have h1 : (μ.withDensity fun x => ENNReal.ofReal (Real.exp (g x))) ≤
      ENNReal.ofReal (Real.exp C) •
        μ.withDensity fun x => ENNReal.ofReal (Real.exp (h x)) := by
    rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    refine withDensity_mono ?_
    filter_upwards [hgh] with x hx
    rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hx)
  have h2 := Measure.map_mono h1 hF
  rw [Measure.map_smul] at h2
  exacts [h2, hF.aemeasurable]

/-- Two kernels within the factor `exp C` of each other: a jointly measurable logarithmic
density bounded by `C`. -/
theorem exists_logDensity {T : Type*} [MeasurableSpace T]
    [MeasurableSpace.CountableOrCountablyGenerated T X]
    (κ₁ κ₀ : Kernel T X) [IsFiniteKernel κ₁] [IsFiniteKernel κ₀] {C : ℝ} (hC : 0 ≤ C)
    (h10 : ∀ t, κ₁ t ≤ ENNReal.ofReal (Real.exp C) • κ₀ t)
    (h01 : ∀ t, κ₀ t ≤ ENNReal.ofReal (Real.exp C) • κ₁ t) :
    ∃ u : T → X → ℝ, Measurable (Function.uncurry u) ∧ (∀ t x, |u t x| ≤ C) ∧
      ∀ t, κ₁ t = (κ₀ t).withDensity fun x => ENNReal.ofReal (Real.exp (u t x)) := by
  set f : T → X → ℝ≥0∞ := fun t x => Kernel.rnDeriv κ₁ κ₀ t x with hf
  have hfm : Measurable (Function.uncurry f) := Kernel.measurable_rnDeriv κ₁ κ₀
  refine ⟨fun t x => max (-C) (min C (Real.log (f t x).toReal)), ?_, ?_, ?_⟩
  · exact measurable_const.max (measurable_const.min
      (Real.measurable_log.comp hfm.ennreal_toReal))
  · intro t x
    exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  intro t
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp C) with hc
  have hft : Measurable (f t) := hfm.comp measurable_prodMk_left
  have hac : κ₁ t ≪ κ₀ t :=
    (Measure.absolutelyContinuous_of_le (h10 t)).trans Measure.smul_absolutelyContinuous
  have hrn : f t =ᵐ[κ₀ t] (κ₁ t).rnDeriv (κ₀ t) := Kernel.rnDeriv_eq_rnDeriv_measure
  have h1 : (κ₀ t).withDensity (f t) = κ₁ t := by
    rw [withDensity_congr_ae hrn]
    exact Measure.withDensity_rnDeriv_eq _ _ hac
  have hup : ∀ᵐ x ∂κ₀ t, f t x ≤ c := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (g := fun _ => c) hft
      fun s hs _ => ?_
    rw [← withDensity_apply _ hs, h1, setLIntegral_const, ← smul_eq_mul,
      ← Measure.smul_apply]
    exact h10 t s
  have hlo : ∀ᵐ x ∂κ₀ t, 1 ≤ c * f t x := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (f := fun _ => (1 : ℝ≥0∞))
      measurable_const fun s hs _ => ?_
    rw [setLIntegral_one, lintegral_const_mul _ hft, ← withDensity_apply _ hs, h1,
      ← smul_eq_mul, ← Measure.smul_apply]
    exact h01 t s
  refine h1.symm.trans (withDensity_congr_ae ?_)
  filter_upwards [hup, hlo] with x hx hx'
  have htop : f t x ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx
  have h0 : f t x ≠ 0 := by
    intro h
    rw [h, mul_zero] at hx'
    exact absurd hx' (by simp)
  have hpos : 0 < (f t x).toReal := ENNReal.toReal_pos h0 htop
  have hle : (f t x).toReal ≤ Real.exp C := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hx
    rwa [ENNReal.toReal_ofReal (Real.exp_nonneg _)] at this
  have hge : 1 ≤ Real.exp C * (f t x).toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop) hx'
    rwa [ENNReal.toReal_one, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_nonneg _)] at this
  have hl1 : Real.log (f t x).toReal ≤ C := (Real.log_le_iff_le_exp hpos).2 hle
  have hl0 : -C ≤ Real.log (f t x).toReal := by
    refine (Real.le_log_iff_exp_le hpos).2 ?_
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀' (Real.exp_pos _)]
    exact hge
  rw [min_eq_right hl1, max_eq_right hl0, Real.exp_log hpos, ENNReal.ofReal_toReal htop]

/-- Two logarithmic densities against one reference whose measures are within `exp ε` of each
other differ by at most `ε` almost everywhere. -/
theorem ae_abs_sub_le {μ : Measure X} [IsFiniteMeasure μ] {u v : X → ℝ} {ε C : ℝ}
    (hu : Measurable u) (hv : Measurable v) (huC : ∀ x, u x ≤ C) (hvC : ∀ x, v x ≤ C)
    (h1 : (μ.withDensity fun x => ENNReal.ofReal (Real.exp (u x))) ≤
      ENNReal.ofReal (Real.exp ε) • μ.withDensity fun x => ENNReal.ofReal (Real.exp (v x)))
    (h2 : (μ.withDensity fun x => ENNReal.ofReal (Real.exp (v x))) ≤
      ENNReal.ofReal (Real.exp ε) • μ.withDensity fun x => ENNReal.ofReal (Real.exp (u x))) :
    ∀ᵐ x ∂μ, |u x - v x| ≤ ε := by
  have key : ∀ a b : X → ℝ, Measurable a → Measurable b → (∀ x, a x ≤ C) →
      (μ.withDensity fun x => ENNReal.ofReal (Real.exp (a x))) ≤
        ENNReal.ofReal (Real.exp ε) •
          μ.withDensity (fun x => ENNReal.ofReal (Real.exp (b x))) →
      ∀ᵐ x ∂μ, a x ≤ ε + b x := by
    intro a b ha hb haC h
    have hfa : Measurable fun x => ENNReal.ofReal (Real.exp (a x)) :=
      (Real.measurable_exp.comp ha).ennreal_ofReal
    have hfb : Measurable fun x => ENNReal.ofReal (Real.exp (b x)) :=
      (Real.measurable_exp.comp hb).ennreal_ofReal
    have : ∀ᵐ x ∂μ, ENNReal.ofReal (Real.exp (a x)) ≤
        ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal (Real.exp (b x)) := by
      refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hfa fun s hs _ => ?_
      rw [lintegral_const_mul _ hfb, ← withDensity_apply _ hs, ← withDensity_apply _ hs,
        ← smul_eq_mul, ← Measure.smul_apply]
      exact h s
    filter_upwards [this] with x hx
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
      ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _)] at hx
    exact Real.exp_le_exp.1 hx
  filter_upwards [key u v hu hv huC h1, key v u hv hu hvC h2] with x hx hy
  exact abs_le.2 ⟨by linarith, by linarith⟩

end IGBlueprint.Lib.N11_4Ext
