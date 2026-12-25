import MoT.S04L2A
import MoT.S04L1

/-!
# L2, part B: Brownian motion without drift reaches every level; the laws as images of Wiener measure
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S04L2

open S04L1 QuantumZipper.Williams

theorem isBrownianReal_wienerP : IsBrownianReal (fun t (w : HalfPath) => w t) Lev.wiener := wiener_eq ▸ isWiener_wiener

instance instProbWiener : IsProbabilityMeasure Lev.wiener := isBrownianReal_wienerP.isGaussianProcess.isProbabilityMeasure

theorem ae_zero : ∀ᵐ w ∂Lev.wiener, (w : HalfPath) 0 = 0 := isBrownianReal_wienerP.eval_zero_ae_eq_zero

/-- The occupation density at a negative level. -/
theorem occDens_neg {σ μ : ℝ} (hσ : 0 < σ) (hμ : 0 < μ) {y : ℝ} (hy : y < 0) :
    occDens σ μ y = Real.exp (2 * μ * y / σ ^ 2) * occDens σ μ 0 := by
  rw [occDens_zero_eq_inv_mu hσ hμ, ← occDens_eq_inv_mu hσ hμ (neg_pos.2 hy), occDens, occDens, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun m hm => ?_
  have hm : 0 < m := hm
  simp only [gaussianPDFReal, coe_occVar σ hm.le]
  rw [mul_left_comm (Real.exp _), ← Real.exp_add]
  congr 2
  field_simp
  ring

/-- **Brownian motion without drift from `b > 0` reaches zero almost surely**: with the drift `μ > 0` it does so with probability
`exp (-2μb/v)`, and without drift it lies lower. -/
theorem ae_exists_zero {v b : ℝ} (hv : 0 < v) (hb : 0 < b) : ∀ᵐ w ∂Lev.wiener, ∃ t : ℝ≥0, b + √v * (w : HalfPath) t = 0 := by
  have hσ : 0 < √v := Real.sqrt_pos.2 hv
  let g : ℝ≥0 → HalfPath → ℝ := fun t w => w t - w 0
  have hg : GoodBM g Lev.wiener :=
    { pre := isBrownianReal_wienerP.toIsPreBrownianReal.congr fun t => by
        filter_upwards [ae_zero] with w hw
        simp [g, hw]
      meas := fun t => (measurable_evalP t).sub (measurable_evalP 0)
      cont := fun w => w.continuous.sub continuous_const
      zero := fun w => sub_self _ }
  set S : Set HalfPath := {w | ∃ t, dpath (√v) 0 g w t = -b}
  have hS : MeasurableSet S := measurableSet_exists_dpath_eq hg _ _ _
  have hle : ∀ μ : ℝ, 0 < μ → Real.exp (2 * μ * -b / √v ^ 2) ≤ Lev.wiener.real S := by
    intro μ hμ
    obtain ⟨h0, h⟩ := prob_hit_neg hg hσ hμ (neg_lt_zero.2 hb)
    rw [occDens_neg hσ hμ (neg_lt_zero.2 hb), mul_div_cancel_right₀ _ h0.ne'] at h
    rw [← h]
    refine measureReal_mono ?_
    rintro w ⟨t, ht⟩
    refine exists_eq_of_le (w := dpath (√v) 0 g w) (continuous_dpath hg _ _ w) (by simp [dpath, g]) hb (t := t) ?_
    have : 0 ≤ μ * (t : ℝ) := by positivity
    simp only [dpath] at ht ⊢
    linarith
  have h1 : 1 ≤ Lev.wiener.real S := by
    have hc : Tendsto (fun μ : ℝ => Real.exp (2 * μ * -b / √v ^ 2)) (𝓝[>] 0) (𝓝 1) := by
      have : Continuous fun μ : ℝ => Real.exp (2 * μ * -b / √v ^ 2) := by fun_prop
      have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using h
    exact le_of_tendsto hc (eventually_mem_nhdsWithin.mono fun μ hμ => hle μ hμ)
  have h2 : S ∈ ae Lev.wiener := by
    rw [mem_ae_iff_prob_eq_one hS, ← ENNReal.toReal_eq_one_iff]
    exact le_antisymm measureReal_le_one h1
  filter_upwards [h2, ae_zero] with w ⟨t, ht⟩ hw
  refine ⟨t, ?_⟩
  simp only [dpath, g, hw] at ht
  linarith

/-! ## The laws as images of Wiener measure -/

/-- The motion with drift from `b`, as a function of the drift and the Brownian path. -/
def drP (v b : ℝ) (q : ℝ × HalfPath) : HalfPath := ⟨fun t => b + √v * q.2 t + q.1 * t, by fun_prop⟩

/-- The norm of the drifted three-dimensional motion, as a function of the drift and the Brownian paths. -/
def cpP (v : ℝ) (q : ℝ × HalfPath × HalfPath × HalfPath) : HalfPath :=
  ⟨fun t => √((√v * q.2.1 t + q.1 * t) ^ 2 + v * q.2.2.1 t ^ 2 + v * q.2.2.2 t ^ 2), by fun_prop⟩

theorem continuous_drP (v b : ℝ) : Continuous (drP v b) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  show Continuous fun p : (ℝ × HalfPath) × ℝ≥0 => b + √v * p.1.2 p.2 + p.1.1 * p.2
  fun_prop

theorem continuous_cpP (v : ℝ) : Continuous (cpP v) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  show Continuous fun p : (ℝ × HalfPath × HalfPath × HalfPath) × ℝ≥0 =>
    √((√v * p.1.2.1 p.2 + p.1.1 * p.2) ^ 2 + v * p.1.2.2.1 p.2 ^ 2 + v * p.1.2.2.2 p.2 ^ 2)
  fun_prop

theorem measurable_drP (v b d : ℝ) : Measurable fun w => drP v b (d, w) :=
  ((continuous_drP v b).comp (Continuous.prodMk_right d)).measurable

theorem measurable_cpP (v d : ℝ) : Measurable fun w => cpP v (d, w) :=
  ((continuous_cpP v).comp (Continuous.prodMk_right d)).measurable

theorem driftLaw_eq (v d b : ℝ) : Lev.driftLaw v d b = Lev.wiener.map fun w => drP v b (d, w) := by
  rw [Lev.driftLaw]
  congr 1
  funext w
  ext t
  exact toC_apply (f := fun t => b + √v * w t + d * t) (by fun_prop) t

theorem condPosLaw_eq (v d : ℝ) :
    Lev.condPosLaw v d = (Lev.wiener.prod (Lev.wiener.prod Lev.wiener)).map fun w => cpP v (d, w) := by
  rw [Lev.condPosLaw]
  congr 1
  funext w
  ext t
  exact toC_apply (f := fun t => √((√v * w.1 t + d * t) ^ 2 + v * w.2.1 t ^ 2 + v * w.2.2 t ^ 2)) (by fun_prop) t

instance instProbDrift (v d b : ℝ) : IsProbabilityMeasure (Lev.driftLaw v d b) := by
  rw [driftLaw_eq]; infer_instance

instance instProbCondPos (v d : ℝ) : IsProbabilityMeasure (Lev.condPosLaw v d) := by
  rw [condPosLaw_eq]; infer_instance

theorem ae_driftLaw_zero (v d b : ℝ) : ∀ᵐ w ∂Lev.driftLaw v d b, (w : HalfPath) 0 = b := by
  rw [driftLaw_eq, ae_map_iff (measurable_drP v b d).aemeasurable (measurableSet_eq_fun (measurable_evalP 0) measurable_const)]
  filter_upwards [ae_zero] with w hw
  simp [drP, hw]

theorem ae_condPosLaw {v d : ℝ} (hv : 0 < v) (hd : 0 ≤ d) :
    ∀ᵐ y ∂Lev.condPosLaw v d, (y : HalfPath) 0 = 0 ∧ ∀ u : ℝ≥0, 0 < u → 0 < y u := by
  rw [← condPosFrom_zero hv.le]
  filter_upwards [ae_condPosFrom_zero v d le_rfl, ae_pos hv hd le_rfl] with y h0 h1
  exact ⟨h0, h1⟩

end MoT.S04L2
