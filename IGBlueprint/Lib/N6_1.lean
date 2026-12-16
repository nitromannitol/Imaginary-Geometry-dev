import IGBlueprint.Lib.N25_2
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Node 6.1: deterministic and measure-theoretic steps of the printed route

IG.tex 2270-2311. Two self-contained steps of the proof:

* `loewner_energy`: the Loewner identity of step 3. For real points `x < y` not yet swallowed,
  `∫₀ᵗ (1/(g_s(y) - W_s) - 1/(g_s(x) - W_s))² ds
     = log ((g_t(y) - g_t(x))/(y - x)) - (log g_t'(y) + log g_t'(x))/2`,
  from `∂ₜ g = 2/(g - W)` and `∂ₜ g' = -2 g'/(g - W)²`.
* `tv_weight_le`: the last step. If `ν` has density `ρ` with respect to the probability
  measure `μ`, then `tv μ ν ≤ √(∫ ρ² dμ - 1)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N6_1

open IGBlueprint

/-- **The Loewner energy identity** (step 3 of the printed proof). `gx, gy` are the Loewner
images of the real points `x < y`, `dx, dy` their spatial derivatives, `W` the driver. -/
theorem loewner_energy {W gx gy dx dy : ℝ → ℝ} {x y t : ℝ} (ht : 0 ≤ t)
    (hW : ContinuousOn W (Icc 0 t)) (hgx : ContinuousOn gx (Icc 0 t))
    (hgy : ContinuousOn gy (Icc 0 t)) (hdx : ContinuousOn dx (Icc 0 t))
    (hdy : ContinuousOn dy (Icc 0 t))
    (hgx' : ∀ s ∈ Ioo 0 t, HasDerivAt gx (2 / (gx s - W s)) s)
    (hgy' : ∀ s ∈ Ioo 0 t, HasDerivAt gy (2 / (gy s - W s)) s)
    (hdx' : ∀ s ∈ Ioo 0 t, HasDerivAt dx (-2 * dx s / (gx s - W s) ^ 2) s)
    (hdy' : ∀ s ∈ Ioo 0 t, HasDerivAt dy (-2 * dy s / (gy s - W s) ^ 2) s)
    (hax : ∀ s ∈ Icc 0 t, gx s - W s ≠ 0) (hay : ∀ s ∈ Icc 0 t, gy s - W s ≠ 0)
    (hlt : ∀ s ∈ Icc 0 t, gx s < gy s)
    (hpx : ∀ s ∈ Icc 0 t, 0 < dx s) (hpy : ∀ s ∈ Icc 0 t, 0 < dy s)
    (h0x : gx 0 = x) (h0y : gy 0 = y) (h1x : dx 0 = 1) (h1y : dy 0 = 1) :
    ∫ s in (0 : ℝ)..t, (1 / (gy s - W s) - 1 / (gx s - W s)) ^ 2 =
      Real.log ((gy t - gx t) / (y - x)) - (Real.log (dy t) + Real.log (dx t)) / 2 := by
  let f : ℝ → ℝ := fun s => Real.log (gy s - gx s) - (Real.log (dy s) + Real.log (dx s)) / 2
  have hf : ContinuousOn f (Icc 0 t) := by
    refine ((hgy.sub hgx).log fun s hs => (sub_pos.2 (hlt s hs)).ne').sub
      (((hdy.log fun s hs => (hpy s hs).ne').add (hdx.log fun s hs => (hpx s hs).ne')).div_const 2)
  have hderiv : ∀ s ∈ Ioo 0 t,
      HasDerivAt f ((1 / (gy s - W s) - 1 / (gx s - W s)) ^ 2) s := by
    intro s hs
    have hs' : s ∈ Icc 0 t := Ioo_subset_Icc_self hs
    have ha := hay s hs'
    have hb := hax s hs'
    have hab : gy s - gx s ≠ 0 := (sub_pos.2 (hlt s hs')).ne'
    have hy0 := (hpy s hs').ne'
    have hx0 := (hpx s hs').ne'
    have h := ((((hgy' s hs).sub (hgx' s hs)).log hab).sub
      ((((hdy' s hs).log hy0).add ((hdx' s hs).log hx0)).div_const 2))
    refine h.congr_deriv ?_
    simp only [Pi.sub_apply]
    rw [show gy s - gx s = (gy s - W s) - (gx s - W s) by ring] at hab ⊢
    generalize gy s - W s = A at ha hab ⊢
    generalize gx s - W s = B at hb hab ⊢
    field_simp
    ring
  have hint : IntervalIntegrable (fun s => (1 / (gy s - W s) - 1 / (gx s - W s)) ^ 2) volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht]
    exact (((continuousOn_const.div (hgy.sub hW) hay).sub
      (continuousOn_const.div (hgx.sub hW) hax)).pow 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hf hderiv hint]
  have hyx : 0 < y - x := by
    have := hlt 0 ⟨le_rfl, ht⟩
    rw [h0x, h0y] at this
    linarith
  have hgt : 0 < gy t - gx t := sub_pos.2 (hlt t ⟨ht, le_rfl⟩)
  simp only [f, h0x, h0y, h1x, h1y, Real.log_one, add_zero, zero_div, sub_zero]
  rw [Real.log_div hgt.ne' hyx.ne']
  ring

/-- `(∫ |f|)² ≤ ∫ f²` on a probability space. -/
theorem sq_integral_abs_le {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) (h2 : Integrable (fun x => f x ^ 2) μ) :
    (∫ x, |f x| ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  have hm : MemLp (fun x => |f x|) 2 μ :=
    (memLp_two_iff_integrable_sq hf.norm).2 (by simpa only [Real.norm_eq_abs, sq_abs] using h2)
  have hv := variance_nonneg (fun x => |f x|) μ
  rw [variance_eq_sub hm] at hv
  have e : ∫ x, ((fun x => |f x|) ^ 2) x ∂μ = ∫ x, f x ^ 2 ∂μ := by
    congr 1
    funext x
    simp only [Pi.pow_apply, sq_abs]
  rw [e] at hv
  linarith

/-- **Total variation from the second moment of the density.** -/
theorem tv_weight_le {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {ρ : Ω → ℝ} (hρ0 : ∀ x, 0 ≤ ρ x) (hint : Integrable ρ μ)
    (hint2 : Integrable (fun x => ρ x ^ 2) μ) (h1 : ∫ x, ρ x ∂μ = 1) :
    tv μ (weight μ ρ) ≤ √(∫ x, ρ x ^ 2 ∂μ - 1) := by
  have hf : Integrable (fun x => 1 - ρ x) μ := (integrable_const 1).sub hint
  have hf2 : Integrable (fun x => (1 - ρ x) ^ 2) μ := by
    have h := ((integrable_const (1 : ℝ)).sub (hint.const_mul 2)).add hint2
    refine h.congr (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hsq : ∫ x, (1 - ρ x) ^ 2 ∂μ = ∫ x, ρ x ^ 2 ∂μ - 1 := by
    have e : (fun x => (1 - ρ x) ^ 2) = fun x => (1 - 2 * ρ x) + ρ x ^ 2 := by
      funext x; ring
    rw [e, integral_add (f := fun x => 1 - 2 * ρ x) ((integrable_const 1).sub (hint.const_mul 2))
      hint2, integral_sub (f := fun _ => (1 : ℝ)) (g := fun x => 2 * ρ x) (integrable_const 1)
      (hint.const_mul 2), integral_const_mul, h1]
    simp
    ring
  have hL1 : ∫ x, |1 - ρ x| ∂μ ≤ √(∫ x, ρ x ^ 2 ∂μ - 1) := by
    rw [← hsq]
    have h := Real.abs_le_sqrt (sq_integral_abs_le μ hf.aestronglyMeasurable hf2)
    rwa [abs_of_nonneg (integral_nonneg fun x => abs_nonneg _)] at h
  refine N25_2.tv_le fun A hA => ?_
  have eμ : (μ A).toReal = ∫ x in A, (1 : ℝ) ∂μ := by
    simp [Measure.real_def]
  have eν : ((weight μ ρ) A).toReal = ∫ x in A, ρ x ∂μ := by
    rw [weight, withDensity_apply _ hA,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hρ0) hint.aestronglyMeasurable.restrict]
  rw [eμ, eν, ← integral_sub (integrable_const 1).integrableOn hint.integrableOn]
  refine (abs_integral_le_integral_abs).trans (le_trans ?_ hL1)
  exact setIntegral_le_integral hf.abs (ae_of_all _ fun x => abs_nonneg _)

end IGBlueprint.Lib.N6_1
