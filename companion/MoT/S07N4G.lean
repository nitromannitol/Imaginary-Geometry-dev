import MoT.S07N4A
import MoT.S07N4F

/-!
# 7.4, part G: the killed reverse driver from a killed Bessel path

From `Y = z₀/γ + b + ∫ (1 - w/k)/Y` the gap is `Z = ± γ Y`, the force point `V = ± z₀ - 2 ∫ 1/Z` and the driver `U = V - Z`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S07N4

/-- The force point. -/
def mkV (γ z₀ : ℝ) (s : Side) (Y : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := s.sign * z₀ - 2 * (s.sign / γ) * ∫ r in (0 : ℝ)..t, (Y r.toNNReal)⁻¹

/-- The driver. -/
def mkU (γ z₀ : ℝ) (s : Side) (Y : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := mkV γ z₀ s Y t - s.sign * γ * Y t

variable {γ w z₀ : ℝ} {s : Side} {b Y : ℝ≥0 → ℝ} {ζ : ℝ≥0}

theorem mk_gap (t : ℝ≥0) : mkV γ z₀ s Y t - mkU γ z₀ s Y t = s.sign * γ * Y t := by rw [mkU]; ring

theorem inv_sign (s : Side) : (s.sign)⁻¹ = s.sign := by cases s <;> simp [Side.sign]

theorem mk_inv (t : ℝ≥0) : (mkV γ z₀ s Y t - mkU γ z₀ s Y t)⁻¹ = s.sign / γ * (Y t)⁻¹ := by
  rw [mk_gap, mul_inv, mul_inv, inv_sign, div_eq_mul_inv]

theorem mk_int (t : ℝ≥0) : ∫ x in (0 : ℝ)..t, (mkV γ z₀ s Y x.toNNReal - mkU γ z₀ s Y x.toNNReal)⁻¹ =
    s.sign / γ * ∫ r in (0 : ℝ)..t, (Y r.toNNReal)⁻¹ := by
  simp only [mk_inv]; exact intervalIntegral.integral_const_mul _ _

theorem Kill.start (h : Kill (1 - w / γ ^ 2) (z₀ / γ) b Y ζ) (hb : b 0 = 0) : Y 0 = z₀ / γ := by
  have := h.eq 0 h.life.le
  simpa [hb] using this

theorem Kill.marked (h : Kill (1 - w / γ ^ 2) (z₀ / γ) b Y ζ) (hγ : 0 < γ) :
    S07A.RevMarked (fun t => mkU γ z₀ s Y t.toNNReal) (fun t => mkV γ z₀ s Y t.toNNReal) 0 ζ := by
  have hζ : (0 : ℝ) ≤ ζ := ζ.2
  have hY0 : ∀ t, 0 ≤ Y t := fun t => by
    rcases lt_or_ge t ζ with ht | ht
    · exact (h.pos t ht).le
    · exact (h.after t ht).ge
  have hYc : Continuous fun t : ℝ => Y t.toNNReal := h.cont.comp continuous_real_toNNReal
  have hs0 : s.sign ≠ 0 := fun e => by have := sign_mul_self s; simp [e] at this
  have hV : ContinuousOn (fun t : ℝ => mkV γ z₀ s Y t.toNNReal) (Icc 0 ζ) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval' h.int (a := 0) left_mem_uIcc
    rw [uIcc_of_le hζ] at h1
    refine ((continuousOn_const (c := s.sign * z₀)).sub (h1.const_mul (2 * (s.sign / γ)))).congr fun t ht => ?_
    simp only [mkV, Real.coe_toNNReal t ht.1]; rfl
  refine ⟨hζ, ?_, hV, ?_, ?_, ?_, fun r hr => ?_⟩
  · exact hV.sub (hYc.continuousOn.const_mul _)
  · cases s
    · right; intro r _
      rw [mk_gap]; simp only [Side.sign]; nlinarith [mul_nonneg hγ.le (hY0 r.toNNReal)]
    · left; intro r _
      rw [mk_gap]; simp only [Side.sign]; nlinarith [mul_nonneg hγ.le (hY0 r.toNNReal)]
  · refine measure_mono_null (t := {(ζ : ℝ)}) (fun r hr => ?_) Real.volume_singleton
    obtain ⟨h1, h2⟩ := hr
    rw [mk_gap] at h2
    have h3 : Y r.toNNReal = 0 := by simpa [hs0, hγ.ne'] using h2
    by_contra hne
    have : r < ζ := lt_of_le_of_ne h1.2 hne
    exact absurd h3 (h.pos _ ((Real.toNNReal_lt_iff_lt_coe h1.1).2 this)).ne'
  · have h1 := (intervalIntegrable_iff_integrableOn_Icc_of_le hζ).1 h.int
    refine (h1.const_mul |s.sign / γ|).congr (ae_of_all _ fun r => ?_)
    simp only [← abs_inv, mk_inv, abs_mul, abs_of_nonneg (inv_nonneg.2 (hY0 r.toNNReal))]
  · have e := mk_int (γ := γ) (z₀ := z₀) (s := s) (Y := Y) r.toNNReal
    rw [Real.coe_toNNReal r hr.1] at e
    show mkV γ z₀ s Y r.toNNReal = mkV γ z₀ s Y (0 : ℝ).toNNReal - 2 * _
    rw [e]; simp only [mkV, Real.coe_toNNReal r hr.1]; simp; ring

theorem Kill.drive (h : Kill (1 - w / γ ^ 2) (z₀ / γ) b Y ζ) (hγ : 0 < γ) (hb : b 0 = 0) {t : ℝ≥0} (ht : t ≤ ζ) :
    mkU γ z₀ s Y t = mkU γ z₀ s Y 0 + γ * (-s.sign * b t) -
      (γ ^ 2 + 2 - w) * ∫ x in (0 : ℝ)..t, (mkV γ z₀ s Y x.toNNReal - mkU γ z₀ s Y x.toNNReal)⁻¹ := by
  have e := h.eq t ht
  simp only [div_eq_mul_inv (1 - w / γ ^ 2)] at e
  rw [intervalIntegral.integral_const_mul] at e
  have hg := hγ.ne'
  rw [mk_int, mkU, mkU, mkV, mkV, h.start hb, e]
  simp only [NNReal.coe_zero, intervalIntegral.integral_same]
  generalize (∫ r in (0 : ℝ)..t, (Y r.toNNReal)⁻¹) = J
  field_simp
  ring

theorem Kill.startU (h : Kill (1 - w / γ ^ 2) (z₀ / γ) b Y ζ) (hγ : 0 < γ) (hb : b 0 = 0) : mkU γ z₀ s Y 0 = 0 := by
  have hg := hγ.ne'
  rw [mkU, mkV, h.start hb]
  simp only [NNReal.coe_zero, intervalIntegral.integral_same]
  field_simp
  ring

/-! ## Adaptedness -/

theorem measurable_primitive {α : Type*} [MeasurableSpace α] {F : ℝ≥0 → α → ℝ} (t : ℝ≥0) (hm : ∀ s ≤ t, Measurable (F s))
    (hc : ∀ x, Continuous (F · x)) : Measurable fun x => ∫ r in (0 : ℝ)..t, (F r.toNNReal x)⁻¹ := by
  have h1 : Measurable (Function.uncurry fun (r : ℝ) (x : α) => F (min r.toNNReal t) x) :=
    measurable_uncurry_of_continuous_of_measurable (fun x => (hc x).comp (by fun_prop)) fun r => hm _ (min_le_right _ _)
  have h2 : Measurable fun q : α × ℝ => (F (min q.2.toNNReal t) q.1)⁻¹ := (h1.comp measurable_swap).inv
  have h3 := (h2.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) t))).measurable
  convert h3 using 2 with x
  rw [intervalIntegral.integral_of_le t.coe_nonneg]
  refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
  show _ = (F (min r.toNNReal t) x)⁻¹
  rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hr.2)]

end MoT.S07N4
