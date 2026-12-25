import MoT.S04L1F
import MoT.S04L1I

/-!
# L1, part J: the killed kernel; for `d > 0` the motion from `x > 0` conditioned on survival is `R^{v,d}` from `x`
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S04L1

theorem gKer_le {v t : ℝ} (hv : 0 < v) (ht : 0 < t) {y z : ℝ} (hy : 0 < y) (hz : 0 < z) :
    gKer v t (z + y) ≤ gKer v t (z - y) := by
  unfold gKer
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  nlinarith [mul_pos hy hz]

theorem muK_eq {v : ℝ} (hv : 0 < v) {y : ℝ} (hy : 0 < y) {t : ℝ≥0} (ht : 0 < t) :
    muK v y t = (volume.restrict (Ioi 0)).withDensity fun z => ENNReal.ofReal (gKer v t (z - y) - gKer v t (z + y)) := by
  have ht' : (0 : ℝ) < t := ht
  have hg1 : Measurable fun z => ENNReal.ofReal (gKer v t (z - y)) := (measurable_gKer2 v t (by fun_prop)).ennreal_ofReal
  have hg2 : Measurable fun z => ENNReal.ofReal (gKer v t (z - -y)) := (measurable_gKer2 v t (by fun_prop)).ennreal_ofReal
  ext s hs
  have hs' : MeasurableSet (s ∩ Ioi 0) := hs.inter measurableSet_Ioi
  have h := congrArg (fun μ : Measure ℝ => μ (s ∩ Ioi 0)) (muK_add hv hy ht)
  have h0 : ((muK v y t).map fun z => -z) (s ∩ Ioi 0) = 0 := by
    rw [Measure.map_apply (by fun_prop) hs']
    refine measure_mono_null (fun z hz => ?_) (ae_iff.1 (ae_muK_pos v y t))
    have h1 : 0 < -z := hz.2
    show ¬ 0 < z
    linarith
  have h1 : muK v y t (s ∩ Ioi 0) = muK v y t s := by
    refine measure_congr ?_
    filter_upwards [ae_muK_pos v y t] with z hz
    exact propext ⟨fun h => h.1, fun h => ⟨h, hz⟩⟩
  simp only [Measure.add_apply, h0, zero_add, h1, gaussian_eq hv ht] at h
  rw [withDensity_apply _ hs', withDensity_apply _ hs'] at h
  rw [withDensity_apply _ hs, Measure.restrict_restrict hs]
  have hfin : ∫⁻ z in s ∩ Ioi 0, ENNReal.ofReal (gKer v t (z - -y)) ≠ ∞ := by
    rw [← withDensity_apply _ hs', ← gaussian_eq hv ht]; exact measure_ne_top _ _
  refine (ENNReal.add_left_inj hfin).1 (h.trans ?_)
  rw [← lintegral_add_right _ hg2]
  refine setLIntegral_congr_fun hs' fun z hz => ?_
  have hle := gKer_le hv ht' hy hz.2
  rw [sub_neg_eq_add, ← ENNReal.ofReal_add (sub_nonneg.2 hle) (gKer_nonneg _ _ _), sub_add_cancel]

theorem measurable_pKill (v d t y : ℝ) : Measurable (pKill v d t y) := by
  unfold pKill
  exact (by fun_prop : Measurable fun z : ℝ => Real.exp (d * (z - y) / v - d ^ 2 * t / (2 * v))).mul
    ((measurable_gKer2 v t (by fun_prop)).sub (measurable_gKer2 v t (by fun_prop)))

/-- **The killed kernel**: `p_t^d(y,·)` is the density of the value at `t` on survival up to `t`. -/
theorem E1_killed {v : ℝ} (hv : 0 < v) (d : ℝ) {y : ℝ} (hy : 0 < y) {t : ℝ≥0} (ht : 0 < t) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    E1 v d y (fun w => (alive t).indicator (fun w => f (w t)) w) = ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (pKill v d t y z) * f z := by
  have hm : Measurable fun z => ENNReal.ofReal (tilt v d t y z) * f z :=
    (by unfold tilt; fun_prop : Measurable fun z => ENNReal.ofReal (tilt v d t y z)).mul hf
  have hd : Measurable fun z => ENNReal.ofReal (gKer v t (z - y) - gKer v t (z + y)) :=
    ((measurable_gKer2 v t (by fun_prop)).sub (measurable_gKer2 v t (by fun_prop))).ennreal_ofReal
  rw [E1_tilt hv d y t hf, ← lintegral_muK v y t hm, muK_eq hv hy ht, lintegral_withDensity_eq_lintegral_mul _ hd hm]
  refine lintegral_congr fun z => ?_
  dsimp only [Pi.mul_apply]
  rw [mul_left_comm, ← mul_assoc, ← ENNReal.ofReal_mul (by unfold tilt; positivity)]
  rfl

/-- The probability of survival for ever. -/
def srv (v d y : ℝ) : ℝ := 1 - Real.exp (-2 * d * y / v)

theorem srv_pos {v d y : ℝ} (hv : 0 < v) (hd : 0 < d) (hy : 0 < y) : 0 < srv v d y := by
  have : -2 * d * y / v < 0 := div_neg_of_neg_of_pos (by nlinarith [mul_pos hd hy]) hv
  have : Real.exp (-2 * d * y / v) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 this
  unfold srv; linarith

/-- The motion from `y`, conditioned to survive. -/
def cond (v d y : ℝ) : Measure HalfPath :=
  (ENNReal.ofReal (srv v d y))⁻¹ • (Lev.wiener.restrict (lin v d y ⁻¹' aliveInf)).map (lin v d y)

theorem lintegral_cond (v d y : ℝ) {G : HalfPath → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ w, G w ∂cond v d y = (ENNReal.ofReal (srv v d y))⁻¹ * E1 v d y (aliveInf.indicator G) := by
  have hA := measurable_lin_right v d y measurableSet_aliveInf
  rw [cond, lintegral_smul_measure, lintegral_map hG (measurable_lin_right v d y), ← lintegral_indicator hA]
  rfl

theorem isProbabilityMeasure_cond {v d y : ℝ} (hv : 0 < v) (hd : 0 < d) (hy : 0 < y) : IsProbabilityMeasure (cond v d y) := by
  constructor
  have h := lintegral_cond v d y (G := 1) measurable_one
  rw [E1_aliveInf hv hd hy] at h
  simp only [Pi.one_apply, lintegral_one] at h
  rw [h]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (srv_pos hv hd hy)).ne' ENNReal.ofReal_ne_top

theorem isQMarkov_cond {v d : ℝ} (hv : 0 < v) (hd : 0 < d) : IsQMarkov v d (Ioi 0) (cond v d) := by
  intro x hx t ht Φ hΦ
  have hx : 0 < x := hx
  have ht' : (0 : ℝ) < t := ht
  have hm1 : Measurable fun w : HalfPath => Φ (w t, shiftPath t w) :=
    hΦ.comp ((measurable_eval t).prodMk (measurable_shiftPath t))
  have hm2 : Measurable fun p : ℝ × HalfPath => aliveInf.indicator (fun w' => Φ (p.1, w')) p.2 := by
    have h1 : Measurable ((Prod.snd ⁻¹' aliveInf).indicator Φ) := hΦ.indicator (measurable_snd measurableSet_aliveInf)
    exact h1
  have hm3 : Measurable fun z : ℝ => E1 v d z fun w' => aliveInf.indicator (fun w' => Φ (z, w')) w' :=
    measurable_E1 v d measurable_id hm2
  rw [lintegral_cond v d x hm1]
  have h := E1_alive_markov (v := v) (d := d) x t hΦ
  have e : E1 v d x (aliveInf.indicator fun w => Φ (w t, shiftPath t w)) = _ := h
  have hk := E1_killed hv d hx ht hm3
  rw [e, hk, ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (srv_pos hv hd hx)).ne')]
  refine setLIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
  have hz : 0 < z := hz
  have hΦz : Measurable fun w => Φ (z, w) := hΦ.comp measurable_prodMk_left
  have hsx := srv_pos hv hd hx
  have hsz := srv_pos hv hd hz
  have hz0 := (ENNReal.ofReal_pos.2 hsz).ne'
  have hpk : 0 ≤ pKill v d t x z := by
    unfold pKill
    have := gKer_le hv ht' hx hz
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 this)
  have hq : qKer v d t x z = (srv v d x)⁻¹ * pKill v d t x z * srv v d z := by
    have hs : ∀ u, sFun v d u = v / (2 * d) * srv v d u := fun u => by simp [sFun, hd.ne', srv]
    rw [qKer, ite_eq_right hx.ne', hs, hs]
    field_simp
  rw [lintegral_cond v d z hΦz, hq, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_inv_of_pos hsx]
  have hc : ENNReal.ofReal (srv v d z) * (ENNReal.ofReal (srv v d z))⁻¹ = 1 := ENNReal.mul_inv_cancel hz0 ENNReal.ofReal_ne_top
  calc _ = (ENNReal.ofReal (srv v d x))⁻¹ * ENNReal.ofReal (pKill v d t x z) * 1 *
        E1 v d z (aliveInf.indicator fun w => Φ (z, w)) := by rw [mul_one, mul_assoc]
    _ = _ := by rw [← hc]; ring

theorem cond_eq {v d x : ℝ} (hv : 0 < v) (hd : 0 < d) (hx : 0 < x) : cond v d x = condPosFrom v d x :=
  law_unique hv subset_rfl Ioi_subset_Ici_self Ioi_subset_Ici_self subset_rfl (isQMarkov_cond hv hd)
    (fun _ hy => isProbabilityMeasure_cond hv hd hy) (isQMarkov_condPosFrom hv d) (fun y _ => isProbabilityMeasure' v d y)
    hx hx.le

/-- The motion with drift `d > 0` from `y > 0` on survival, in terms of `R^{v,d}` from `y`. -/
theorem E1_survive {v d y : ℝ} (hv : 0 < v) (hd : 0 < d) (hy : 0 < y) {G : HalfPath → ℝ≥0∞} (hG : Measurable G) :
    E1 v d y (aliveInf.indicator G) = ENNReal.ofReal (srv v d y) * ∫⁻ w, G w ∂condPosFrom v d y := by
  rw [← cond_eq hv hd hy, lintegral_cond v d y hG, ← mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 (srv_pos hv hd hy)).ne' ENNReal.ofReal_ne_top, one_mul]

end MoT.S04L1
