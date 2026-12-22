import IGBlueprint.Lib.N30_5FinMkLim
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Node 30.5, `MeshNor`: the means at the two ends of a cell

`Y` is normal on `C` given `L` (mean `a`, variance `v`) and given the larger `H` (mean `b`, variance `w`). Then

* `integral_cis_diff`: `∫_C cis (t (b - a)) exp (t² (v - w) / 2) = P C`;
* `integral_sin_four`: `∫_C sin (t (b - a) / 2) ^ 4 ≤ (2 t² exp (2 t² Λ))² ∫_C (v - w)²` if `0 ≤ w ≤ v ≤ Λ` on `C`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_5Fin
open IGBlueprint

theorem cis_addR (x y : ℝ) : cis (x + y) = cis x * cis y := by
  simp only [cis]; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem cis_re (x : ℝ) : (cis x).re = Real.cos x := by rw [cis, Complex.exp_ofReal_mul_I_re]

section Cell
variable {Ω : Type} {G L H : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem integrable_cisR {Y : Ω → ℝ} (hY : AEMeasurable Y P) (t : ℝ) : Integrable (fun y => cis (t * Y y)) P :=
  Integrable.of_bound (C := 1) (continuous_cisR.measurable.comp_aemeasurable (hY.const_mul t)).aestronglyMeasurable
    (Eventually.of_forall fun _ => (norm_cisR _).le)

omit [IsProbabilityMeasure P] in
/-- A factor read from `G` is taken out of the conditional mean. -/
theorem condExp_mulC {g f : Ω → ℂ} (hg : StronglyMeasurable[G] g) (hgf : Integrable (fun x => g x * f x) P)
    (hf : Integrable f P) : P[fun x => g x * f x | G] =ᵐ[P] fun x => g x * (P[f | G]) x :=
  condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hg hgf hf

theorem integral_mulC (hG : G ≤ mΩ) {g f : Ω → ℂ} (hg : StronglyMeasurable[G] g)
    (hgf : Integrable (fun x => g x * f x) P) (hf : Integrable f P) :
    ∫ x, g x * f x ∂P = ∫ x, g x * (P[f | G]) x ∂P := by
  rw [← integral_condExp hG]
  exact integral_congr_ae (condExp_mulC hg hgf hf)

/-- The character of the difference of the two conditional means. -/
theorem integral_cis_diff (hLH : L ≤ H) (hH : H ≤ mΩ) {C : Set Ω} (hC : MeasurableSet[L] C)
    {Y a b v w : Ω → ℝ} {Λ : ℝ} (hY : AEMeasurable Y P) (ha : Measurable[L] a) (hv : Measurable[L] v) (t : ℝ)
    (hvΛ : ∀ᵐ x ∂P, x ∈ C → v x ≤ Λ)
    (hL : ∀ᵐ x ∂P, x ∈ C → (P[fun y => cis (t * Y y) | L]) x = charGaussian (t * a x) (t ^ 2 * v x))
    (hHc : ∀ᵐ x ∂P, x ∈ C → (P[fun y => cis (t * Y y) | H]) x = charGaussian (t * b x) (t ^ 2 * w x)) :
    ∫ x in C, cis (t * (b x - a x)) * (Real.exp (t ^ 2 * (v x - w x) / 2) : ℂ) ∂P = (P.real C : ℂ) := by
  have hf := integrable_cisR hY t
  have hCm : MeasurableSet C := hH _ (hLH _ hC)
  let g : Ω → ℂ := C.indicator fun x => cis (-(t * a x)) * (Real.exp (t ^ 2 * v x / 2) : ℂ)
  have hg : StronglyMeasurable[L] g := by
    let := L
    refine (Measurable.indicator ?_ hC).stronglyMeasurable
    exact (continuous_cisR.measurable.comp (measurable_const.mul ha).neg).mul
      (Complex.measurable_ofReal.comp (Real.measurable_exp.comp ((measurable_const.mul hv).div_const 2)))
  have hgf : Integrable (fun x => g x * cis (t * Y x)) P := by
    refine Integrable.of_bound (C := Real.exp (t ^ 2 * Λ / 2))
      ((hg.mono (hLH.trans hH)).aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
    filter_upwards [hvΛ] with x hx
    rw [norm_mul, norm_cisR, mul_one]
    by_cases hxC : x ∈ C
    · simp only [g, indicator_of_mem hxC]
      rw [norm_mul, norm_cisR, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      have := mul_le_mul_of_nonneg_left (hx hxC) (sq_nonneg t)
      linarith
    · simp only [g, indicator_of_notMem hxC, norm_zero]
      positivity
  have h1 := integral_mulC (hLH.trans hH) hg hgf hf
  have h2 := integral_mulC hH (hg.mono hLH) hgf hf
  have h3 : ∫ x, g x * (P[fun y => cis (t * Y y) | L]) x ∂P = ∫ x, C.indicator (fun _ => (1 : ℂ)) x ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hL] with x hx
    by_cases hxC : x ∈ C
    · simp only [g, indicator_of_mem hxC]
      rw [hx hxC, charG_cis, mul_mul_mul_comm, ← cis_addR, ← Complex.ofReal_mul, ← Real.exp_add]
      simp [cis]
    · simp only [g, indicator_of_notMem hxC, zero_mul]
  have h4 : ∫ x, g x * (P[fun y => cis (t * Y y) | H]) x ∂P =
      ∫ x in C, cis (t * (b x - a x)) * (Real.exp (t ^ 2 * (v x - w x) / 2) : ℂ) ∂P := by
    rw [← integral_indicator hCm]
    refine integral_congr_ae ?_
    filter_upwards [hHc] with x hx
    by_cases hxC : x ∈ C
    · simp only [g, indicator_of_mem hxC]
      rw [hx hxC, charG_cis, mul_mul_mul_comm, ← cis_addR, ← Complex.ofReal_mul, ← Real.exp_add]
      congr 2
      · ring
      · congr 2; ring
    · simp only [g, indicator_of_notMem hxC, zero_mul]
  rw [← h4, ← h2, h1, h3, integral_indicator hCm]
  simp

/-- `8 s² = 3 - 4 cos + cos 2`, with the weights of the characters. -/
theorem sin_four_le (θ : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    4 * Real.sin (θ / 2) ^ 4 ≤ (3 - 4 * (Real.cos θ * Real.exp u) + Real.cos (2 * θ) * Real.exp (4 * u)) +
      4 * (Real.exp (4 * u) - 1) ^ 2 := by
  have h1 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have := Real.cos_two_mul (θ / 2)
    have h := Real.sin_sq_add_cos_sq (θ / 2)
    rw [mul_div_cancel₀ θ two_ne_zero] at this
    linarith
  have h2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
  have h3 : Real.exp (4 * u) = Real.exp u ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  have h4 : 1 ≤ Real.exp u := Real.one_le_exp hu
  have h5 : 4 * (Real.exp u - 1) ≤ Real.exp u ^ 4 - 1 := by nlinarith [sq_nonneg (Real.exp u ^ 2 - 1), sq_nonneg (Real.exp u - 1)]
  rw [h2, h1, h3]
  have h0 : Real.sin (θ / 2) ^ 4 = (Real.sin (θ / 2) ^ 2) ^ 2 := by ring
  rw [h0]
  generalize hs : Real.sin (θ / 2) ^ 2 = s
  have hs0 : 0 ≤ s := by rw [← hs]; positivity
  generalize hA : Real.exp u ^ 4 - 1 = A at h5 ⊢
  have h6 : Real.exp u ^ 4 = A + 1 := by linarith
  rw [h6]
  have h7 : 0 ≤ A := le_trans (by linarith) h5
  nlinarith [mul_nonneg hs0 (sub_nonneg.2 h4), mul_nonneg (sq_nonneg s) h7, sq_nonneg (s - A)]

theorem exp_sub_one_sq_le {t d Λ : ℝ} (hd : 0 ≤ d) (hΛ : d ≤ Λ) :
    (Real.exp (4 * (t ^ 2 * d / 2)) - 1) ^ 2 ≤ (2 * t ^ 2 * Real.exp (2 * t ^ 2 * Λ)) ^ 2 * d ^ 2 := by
  have h0 : 0 ≤ 4 * (t ^ 2 * d / 2) := by positivity
  rw [← mul_pow]
  refine pow_le_pow_left₀ (sub_nonneg.2 (Real.one_le_exp h0)) ?_ 2
  have h1 : Real.exp (4 * (t ^ 2 * d / 2)) - 1 ≤ 4 * (t ^ 2 * d / 2) * Real.exp (4 * (t ^ 2 * d / 2)) := by
    have h2 := Real.add_one_le_exp (-(4 * (t ^ 2 * d / 2)))
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (4 * (t ^ 2 * d / 2))).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h3
    linarith
  have h2 : Real.exp (4 * (t ^ 2 * d / 2)) ≤ Real.exp (2 * t ^ 2 * Λ) := by
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left hΛ (sq_nonneg t)
    linarith
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 h0).trans (le_of_eq (by ring)))

/-- **The fourth moment of the difference of the means at the two ends of a cell.** -/
theorem integral_sin_four (hLH : L ≤ H) (hH : H ≤ mΩ) {C : Set Ω} (hC : MeasurableSet[L] C)
    {Y a b v w : Ω → ℝ} {Λ : ℝ} (hY : AEMeasurable Y P) (ha : Measurable[L] a) (hv : Measurable[L] v)
    (hb : Measurable[H] b) (hw : Measurable[H] w)
    (hvw : ∀ᵐ x ∂P, x ∈ C → 0 ≤ w x ∧ w x ≤ v x ∧ v x ≤ Λ)
    (hL : ∀ t : ℝ, ∀ᵐ x ∂P, x ∈ C → (P[fun y => cis (t * Y y) | L]) x = charGaussian (t * a x) (t ^ 2 * v x))
    (hHc : ∀ t : ℝ, ∀ᵐ x ∂P, x ∈ C → (P[fun y => cis (t * Y y) | H]) x = charGaussian (t * b x) (t ^ 2 * w x))
    (t : ℝ) :
    ∫ x in C, Real.sin (t * (b x - a x) / 2) ^ 4 ∂P ≤
      (2 * t ^ 2 * Real.exp (2 * t ^ 2 * Λ)) ^ 2 * ∫ x in C, (v x - w x) ^ 2 ∂P := by
  have hCm : MeasurableSet C := hH _ (hLH _ hC)
  have ha' := ha.mono (hLH.trans hH) le_rfl
  have hv' := hv.mono (hLH.trans hH) le_rfl
  have hb' := hb.mono hH le_rfl
  have hw' := hw.mono hH le_rfl
  have hr := (ae_restrict_iff' hCm).2 hvw
  have hci : ∀ s : ℝ, Integrable
      (fun x => cis (s * (b x - a x)) * (Real.exp (s ^ 2 * (v x - w x) / 2) : ℂ)) (P.restrict C) := fun s => by
    refine Integrable.of_bound (C := Real.exp (s ^ 2 * Λ / 2)) ?_ ?_
    · exact ((continuous_cisR.measurable.comp (measurable_const.mul (hb'.sub ha'))).mul
        (Complex.measurable_ofReal.comp (Real.measurable_exp.comp
          ((measurable_const.mul (hv'.sub hw')).div_const 2)))).aestronglyMeasurable
    · filter_upwards [hr] with x hx
      rw [norm_mul, norm_cisR, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      have := mul_le_mul_of_nonneg_left (show v x - w x ≤ Λ by linarith) (sq_nonneg s)
      linarith
  have hre : ∀ s x, (cis (s * (b x - a x)) * (Real.exp (s ^ 2 * (v x - w x) / 2) : ℂ)).re =
      Real.cos (s * (b x - a x)) * Real.exp (s ^ 2 * (v x - w x) / 2) := fun s x => by
    rw [Complex.re_mul_ofReal, cis_re]
  have hcos : ∀ s : ℝ, ∫ x in C, Real.cos (s * (b x - a x)) * Real.exp (s ^ 2 * (v x - w x) / 2) ∂P =
      P.real C := fun s => by
    have h1 := integral_cis_diff hLH hH hC hY ha hv s (hvw.mono fun x hx hxC => (hx hxC).2.2) (hL s) (hHc s)
    have h2 := Complex.reCLM.integral_comp_comm (hci s)
    rw [h1] at h2
    simpa only [Complex.reCLM_apply, hre, Complex.ofReal_re] using h2
  have hcosi : ∀ s : ℝ, Integrable
      (fun x => Real.cos (s * (b x - a x)) * Real.exp (s ^ 2 * (v x - w x) / 2)) (P.restrict C) := fun s =>
    (hci s).re.congr (Eventually.of_forall fun x => hre s x)
  have hdi : Integrable (fun x => (v x - w x) ^ 2) (P.restrict C) := by
    refine Integrable.of_bound (C := Λ ^ 2) ((hv'.sub hw').pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hr] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h2t : ∀ x, Real.cos (2 * t * (b x - a x)) * Real.exp ((2 * t) ^ 2 * (v x - w x) / 2) =
      Real.cos (2 * (t * (b x - a x))) * Real.exp (4 * (t ^ 2 * (v x - w x) / 2)) := fun x => by
    congr 2 <;> ring
  have hK1 : Integrable (fun x => 3 - 4 * (Real.cos (t * (b x - a x)) * Real.exp (t ^ 2 * (v x - w x) / 2)))
      (P.restrict C) := (integrable_const (3 : ℝ)).sub ((hcosi t).const_mul 4)
  have hK : Integrable (fun x => 3 - 4 * (Real.cos (t * (b x - a x)) * Real.exp (t ^ 2 * (v x - w x) / 2)) +
      Real.cos (2 * t * (b x - a x)) * Real.exp ((2 * t) ^ 2 * (v x - w x) / 2)) (P.restrict C) :=
    hK1.add (hcosi (2 * t))
  have hD := hdi.const_mul (4 * (2 * t ^ 2 * Real.exp (2 * t ^ 2 * Λ)) ^ 2)
  have hmono : ∫ x in C, 4 * Real.sin (t * (b x - a x) / 2) ^ 4 ∂P ≤
      ∫ x in C, ((3 - 4 * (Real.cos (t * (b x - a x)) * Real.exp (t ^ 2 * (v x - w x) / 2)) +
        Real.cos (2 * t * (b x - a x)) * Real.exp ((2 * t) ^ 2 * (v x - w x) / 2)) +
        4 * (2 * t ^ 2 * Real.exp (2 * t ^ 2 * Λ)) ^ 2 * (v x - w x) ^ 2) ∂P := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity) (hK.add hD) ?_
    filter_upwards [hr] with x hx
    have h1 := sin_four_le (t * (b x - a x)) (u := t ^ 2 * (v x - w x) / 2)
      (by have := mul_nonneg (sq_nonneg t) (sub_nonneg.2 hx.2.1); linarith)
    have h2 := exp_sub_one_sq_le (t := t) (d := v x - w x) (Λ := Λ) (by linarith) (by linarith)
    simp only [h2t]
    linarith
  rw [integral_add hK hD, integral_add hK1 (hcosi (2 * t)),
    integral_sub (integrable_const _) ((hcosi t).const_mul 4), integral_const_mul, integral_const_mul,
    integral_const_mul, hcos, hcos, integral_const] at hmono
  simp only [measureReal_restrict_apply_univ, smul_eq_mul] at hmono
  linarith

end Cell
end IGBlueprint.Lib.N30_5Fin
