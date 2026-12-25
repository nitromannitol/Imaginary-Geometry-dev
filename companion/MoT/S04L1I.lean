import MoT.S04L1C
import MoT.S04L1H

/-!
# L1, part I: the density of the motion killed at zero

The law of the value at `t` on the event of survival up to `t` is found from the probabilities of survival for all drifts `m > 0`: they give
`∫ sinh(a z)` for all `a`, and moment generating functions determine a measure.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S04L1

/-- The law of the value at `t`, without drift, on survival. -/
def muK (v y : ℝ) (t : ℝ≥0) : Measure ℝ := (Lev.wiener.restrict (lin v 0 y ⁻¹' alive t)).map fun w => lin v 0 y w t

theorem measurable_lin_eval (v d y : ℝ) (t : ℝ≥0) : Measurable fun w => lin v d y w t :=
  (measurable_eval t).comp (measurable_lin_right v d y)

instance (v y : ℝ) (t : ℝ≥0) : IsFiniteMeasure (muK v y t) := by unfold muK; infer_instance

theorem lintegral_muK (v y : ℝ) (t : ℝ≥0) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂muK v y t = E1 v 0 y fun w => (alive t).indicator (fun w => f (w t)) w := by
  have hA : MeasurableSet (lin v 0 y ⁻¹' alive t) := measurable_lin_right v 0 y (measurableSet_alive t)
  rw [muK, lintegral_map hf (measurable_lin_eval v 0 y t), ← lintegral_indicator hA]
  rfl

theorem ae_muK_pos (v y : ℝ) (t : ℝ≥0) : ∀ᵐ z ∂muK v y t, 0 < z := by
  have hA : MeasurableSet (lin v 0 y ⁻¹' alive t) := measurable_lin_right v 0 y (measurableSet_alive t)
  rw [muK, ae_map_iff (measurable_lin_eval v 0 y t).aemeasurable measurableSet_Ioi]
  filter_upwards [ae_restrict_mem hA] with w hw
  exact hw t le_rfl

/-- The variance. -/
def vr (v : ℝ) (t : ℝ≥0) : ℝ≥0 := v.toNNReal * t

theorem vr_ne {v : ℝ} (hv : 0 < v) {t : ℝ≥0} (ht : 0 < t) : vr v t ≠ 0 := mul_ne_zero (Real.toNNReal_pos.2 hv).ne' ht.ne'

theorem gaussian_eq {v : ℝ} (hv : 0 < v) {t : ℝ≥0} (ht : 0 < t) (m : ℝ) :
    gaussianReal m (vr v t) = volume.withDensity fun y => ENNReal.ofReal (gKer v t (y - m)) := by
  rw [gaussianReal_of_var_ne_zero _ (vr_ne hv ht)]
  congr 1; funext y; exact gKer_eq hv t m y

theorem muK_le {v : ℝ} (hv : 0 < v) (y : ℝ) {t : ℝ≥0} (ht : 0 < t) : muK v y t ≤ gaussianReal y (vr v t) := by
  have h1 : Lev.wiener.map (fun w => lin v 0 y w t) = gaussianReal y (vr v t) := by
    have h2 : (fun w => lin v 0 y w t) = (fun c => y + √v * c) ∘ fun w : HalfPath => w t := by
      funext w; simp [lin]
    rw [h2, ← Measure.map_map (by fun_prop) (measurable_eval t), map_eval, (measurePreserving_gauss hv ht y).map_eq,
      gaussian_eq hv ht]
  rw [← h1]
  exact Measure.map_mono Measure.restrict_le_self (measurable_lin_eval v 0 y t)

theorem integrable_exp_muK {v : ℝ} (hv : 0 < v) (y : ℝ) {t : ℝ≥0} (ht : 0 < t) (a : ℝ) :
    Integrable (fun z => Real.exp (a * z)) (muK v y t) :=
  (integrable_exp_mul_gaussianReal a).mono_measure (muK_le hv y ht)

/-- Survival for ever is survival up to `t` and then from there on. -/
theorem E1_alive_markov {v d : ℝ} (y : ℝ) (t : ℝ≥0) {Φ : ℝ × HalfPath → ℝ≥0∞} (hΦ : Measurable Φ) :
    E1 v d y (fun w => aliveInf.indicator (fun w => Φ (w t, shiftPath t w)) w) =
      E1 v d y fun w => (alive t).indicator (fun w => E1 v d (w t) fun w' => aliveInf.indicator (fun w' => Φ (w t, w')) w') w := by
  let F : HalfPath × HalfPath → ℝ≥0∞ := fun p => (alive t ×ˢ aliveInf).indicator (fun p => Φ (p.1 t, p.2)) p
  have hF : Measurable F := (hΦ.comp (((measurable_eval t).comp measurable_fst).prodMk measurable_snd)).indicator
    ((measurableSet_alive t).prod measurableSet_aliveInf)
  have hFin : ∀ p ∈ alive t ×ˢ aliveInf, F p = Φ (p.1 t, p.2) := fun p hp => indicator_of_mem hp _
  have hFout : ∀ p ∉ alive t ×ˢ aliveInf, F p = 0 := fun p hp => indicator_of_notMem hp _
  have hs : ∀ w : HalfPath, stopPath t w t = w t := fun w => by simp [stopPath]
  have h := E1_markov v d y t hF
  have h1 : ∀ w : HalfPath, F (stopPath t w, shiftPath t w) = aliveInf.indicator (fun w => Φ (w t, shiftPath t w)) w := by
    intro w
    have hi := mem_aliveInf_iff t w
    by_cases hw : w ∈ aliveInf
    · rw [indicator_of_mem hw]
      rw [hFin _ (hi.1 hw)]
      simp only [hs]
    · rw [indicator_of_notMem hw]
      exact hFout _ fun h => hw (hi.2 h)
  have h2 : ∀ w : HalfPath, (E1 v d (w t) fun w' => F (stopPath t w, w')) =
      (alive t).indicator (fun w => E1 v d (w t) fun w' => aliveInf.indicator (fun w' => Φ (w t, w')) w') w := by
    intro w
    by_cases hw : w ∈ alive t
    · rw [indicator_of_mem hw]
      congr 1; funext w'
      by_cases hw' : w' ∈ aliveInf
      · rw [indicator_of_mem hw']
        rw [hFin _ ⟨(stop_mem_alive t w).2 hw, hw'⟩]
        simp only [hs]
      · rw [indicator_of_notMem hw']
        exact hFout _ fun h => hw' h.2
    · rw [indicator_of_notMem hw]
      have : (fun w' => F (stopPath t w, w')) = fun _ => 0 := by
        funext w'
        exact hFout _ fun h => hw ((stop_mem_alive t w).1 h.1)
      rw [this, E1, lintegral_zero]
  simp only [h1, h2] at h
  exact h

/-- The integrals of `sinh`. -/
theorem integral_sinh_muK {v : ℝ} (hv : 0 < v) {y : ℝ} (hy : 0 < y) {t : ℝ≥0} (ht : 0 < t) {a : ℝ} (ha : 0 < a) :
    ∫ z, (Real.exp (a * z) - Real.exp (-a * z)) ∂muK v y t =
      Real.exp (v * t * a ^ 2 / 2) * (Real.exp (a * y) - Real.exp (-a * y)) := by
  have hm : 0 < a * v := mul_pos ha hv
  have hsurv : ∀ z : ℝ, 0 < z → E1 v (a * v) z (aliveInf.indicator 1) = ENNReal.ofReal (1 - Real.exp (-2 * a * z)) := by
    intro z hz
    rw [E1_aliveInf hv hm hz]
    congr 3; field_simp
  have hf : Measurable fun z : ℝ => ENNReal.ofReal (1 - Real.exp (-2 * a * z)) := by fun_prop
  have h1 : ENNReal.ofReal (1 - Real.exp (-2 * a * y)) =
      ∫⁻ z, ENNReal.ofReal (tilt v (a * v) t y z) * ENNReal.ofReal (1 - Real.exp (-2 * a * z)) ∂muK v y t := by
    have hmt : Measurable fun z : ℝ => ENNReal.ofReal (tilt v (a * v) t y z) * ENNReal.ofReal (1 - Real.exp (-2 * a * z)) := by
      unfold tilt; fun_prop
    rw [← hsurv y hy, lintegral_muK v y t hmt, ← E1_tilt hv (a * v) y t hf]
    refine (E1_alive_markov y t (Φ := fun _ => 1) measurable_const).trans ?_
    unfold E1
    refine lintegral_congr fun w => ?_
    by_cases hw : lin v (a * v) y w ∈ alive t
    · simp only [indicator_of_mem hw]
      exact hsurv _ (hw t le_rfl)
    · simp only [indicator_of_notMem hw]
  have e : ∀ z, tilt v (a * v) t y z * (1 - Real.exp (-2 * a * z)) =
      Real.exp (-(a * y) - v * t * a ^ 2 / 2) * (Real.exp (a * z) - Real.exp (-a * z)) := by
    intro z
    have e1 : tilt v (a * v) t y z = Real.exp (-(a * y) - v * t * a ^ 2 / 2) * Real.exp (a * z) := by
      unfold tilt; rw [← Real.exp_add]; congr 1; field_simp; ring
    have e2 : Real.exp (a * z) * Real.exp (-2 * a * z) = Real.exp (-a * z) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e1]
    linear_combination (-Real.exp (-(a * y) - v * t * a ^ 2 / 2)) * e2
  have hint : Integrable (fun z => Real.exp (a * z) - Real.exp (-a * z)) (muK v y t) :=
    (integrable_exp_muK hv y ht a).sub (integrable_exp_muK hv y ht (-a))
  have hnn : ∀ z : ℝ, 0 < z → 0 ≤ Real.exp (a * z) - Real.exp (-a * z) := fun z hz => by
    have : Real.exp (-a * z) ≤ Real.exp (a * z) := Real.exp_le_exp.2 (by nlinarith [mul_pos ha hz])
    linarith
  have h2 : ENNReal.ofReal (1 - Real.exp (-2 * a * y)) = ENNReal.ofReal (∫ z, Real.exp (-(a * y) - v * t * a ^ 2 / 2) *
      (Real.exp (a * z) - Real.exp (-a * z)) ∂muK v y t) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hint.const_mul _), h1]
    · refine lintegral_congr fun z => ?_
      rw [← e, ENNReal.ofReal_mul (by unfold tilt; positivity)]
    · filter_upwards [ae_muK_pos v y t] with z hz
      exact mul_nonneg (Real.exp_pos _).le (hnn z hz)
  have hpos1 : 0 ≤ 1 - Real.exp (-2 * a * y) := by
    have : Real.exp (-2 * a * y) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [mul_pos ha hy])
    linarith
  have hpos2 : 0 ≤ ∫ z, Real.exp (-(a * y) - v * t * a ^ 2 / 2) * (Real.exp (a * z) - Real.exp (-a * z)) ∂muK v y t :=
    integral_nonneg_of_ae (by
      filter_upwards [ae_muK_pos v y t] with z hz
      exact mul_nonneg (Real.exp_pos _).le (hnn z hz))
  have h3 := (ENNReal.ofReal_eq_ofReal_iff hpos1 hpos2).1 h2
  rw [integral_const_mul] at h3
  have e2 : Real.exp (v * t * a ^ 2 / 2) * (Real.exp (a * y) - Real.exp (-a * y)) =
      Real.exp (a * y + v * t * a ^ 2 / 2) * (1 - Real.exp (-2 * a * y)) := by
    have e1 : Real.exp (a * y + v * t * a ^ 2 / 2) = Real.exp (v * t * a ^ 2 / 2) * Real.exp (a * y) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (a * y) * Real.exp (-2 * a * y) = Real.exp (-a * y) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e1]
    linear_combination (Real.exp (v * t * a ^ 2 / 2)) * e2
  rw [e2, h3, ← mul_assoc, ← Real.exp_add]
  simp

/-- The reflection principle, as an identity of measures. -/
theorem muK_add {v : ℝ} (hv : 0 < v) {y : ℝ} (hy : 0 < y) {t : ℝ≥0} (ht : 0 < t) :
    muK v y t + gaussianReal (-y) (vr v t) = (muK v y t).map (fun z => -z) + gaussianReal y (vr v t) := by
  have hneg : ∀ a, Integrable (fun z => Real.exp (a * z)) ((muK v y t).map fun z => -z) := fun a => by
    rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    simpa [Function.comp_def] using integrable_exp_muK hv y ht (-a)
  have hg : ∀ m a, Integrable (fun z => Real.exp (a * z)) (gaussianReal m (vr v t)) := fun m a =>
    integrable_exp_mul_gaussianReal a
  have hgi : ∀ m a, ∫ z, Real.exp (a * z) ∂gaussianReal m (vr v t) = Real.exp (m * a + v * t * a ^ 2 / 2) := fun m a => by
    have := congrFun (mgf_id_gaussianReal (μ := m) (v := vr v t)) a
    simp only [mgf, id, vr, NNReal.coe_mul, Real.coe_toNNReal v hv.le] at this ⊢
    exact this
  have hodd : ∀ a : ℝ, ∫ z, Real.exp (a * z) ∂muK v y t - ∫ z, Real.exp (-a * z) ∂muK v y t =
      Real.exp (v * t * a ^ 2 / 2) * (Real.exp (a * y) - Real.exp (-a * y)) := by
    intro a
    rcases lt_trichotomy a 0 with h | rfl | h
    · have h1 := integral_sinh_muK hv hy ht (neg_pos.2 h)
      rw [integral_sub (integrable_exp_muK hv y ht _) (integrable_exp_muK hv y ht _)] at h1
      simp only [neg_neg, neg_sq] at h1
      linarith
    · simp
    · have h1 := integral_sinh_muK hv hy ht h
      rwa [integral_sub (integrable_exp_muK hv y ht _) (integrable_exp_muK hv y ht _)] at h1
  have hmgf : mgf id (muK v y t + gaussianReal (-y) (vr v t)) = mgf id ((muK v y t).map (fun z => -z) + gaussianReal y (vr v t)) := by
    funext a
    simp only [mgf, id]
    rw [integral_add_measure (integrable_exp_muK hv y ht a) (hg _ _), integral_add_measure (hneg a) (hg _ _),
      integral_map (by fun_prop) (by fun_prop), hgi, hgi]
    have h1 := hodd a
    have h2 : ∀ z : ℝ, a * -z = -a * z := fun z => by ring
    simp only [h2]
    rw [mul_sub, ← Real.exp_add, ← Real.exp_add] at h1
    rw [show -y * a + v * t * a ^ 2 / 2 = v * t * a ^ 2 / 2 + -a * y by ring,
      show y * a + v * t * a ^ 2 / 2 = v * t * a ^ 2 / 2 + a * y by ring]
    linarith
  have hset : integrableExpSet id (muK v y t + gaussianReal (-y) (vr v t)) = univ := by
    ext a
    simp only [integrableExpSet, id, mem_ofPred_eq, mem_univ, iff_true]
    exact (integrable_exp_muK hv y ht a).add_measure (hg _ _)
  refine Measure.ext_of_complexMGF_id_eq ?_
  have h := eqOn_complexMGF_of_mgf' hmgf (by
    constructor <;> intro h0
    · have := congrArg (fun μ : Measure ℝ => μ univ) h0; simp at this
    · have := congrArg (fun μ : Measure ℝ => μ univ) h0; simp at this)
  rw [hset] at h
  funext z
  exact h (by simp)

end MoT.S04L1
