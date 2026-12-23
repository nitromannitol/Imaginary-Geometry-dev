import IGBlueprint.Lib.N35_3FinDefs
import IGBlueprint.Lib.N35_3FinDetHar
import IGBlueprint.Lib.N21_1DiskLog
import IGBlueprint.Lib.N21_3Had
import IGBlueprint.Lib.N21_3ModeRad
import IGBlueprint.Lib.RadGen

/-!
# Node 35.3: a half disc at `1` which is in the radial domain stays away from the driver point

Along the flow `log |g_t|` grows at the rate of the Poisson kernel seen from the driver point. On the
half disc its increments are positive harmonic functions which vanish on the circle, so the kernel is
at most a constant times the distance to the circle, uniformly in time. The same comparison bounds
`1 - |g_t|` from below. The quotient is the square of the distance to the driver point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric InnerProductSpace
open scoped NNReal Real

namespace IGBlueprint.Lib.N35_3

open IGBlueprint IGBlueprint.Lib

/-- `log |g_t(z)|`. -/
def logMod35 (W : Angle) (t : ℝ≥0) (z : ℂ) : ℝ := Real.log ‖radialMap W t z‖

variable {W : Angle} {τ : ℝ≥0}

theorem norm_radialMap_mono35 {z : ℂ} (hz : z ∈ radialDomain W τ) {s t : ℝ≥0} (hst : s ≤ t)
    (ht : t ≤ τ) : ‖radialMap W s z‖ ≤ ‖radialMap W t z‖ := by
  obtain ⟨y, hy⟩ := hz
  rw [N21_3.radialMap_eq_of_le hy (hst.trans ht), N21_3.radialMap_eq_of_le hy ht]
  have hS : SolOn W 0 τ y := fun r hr => ⟨hy.2.1 hr, hy.2.2 r hr⟩
  exact hS.norm_mono ⟨s.coe_nonneg, NNReal.coe_le_coe.2 (hst.trans ht)⟩
    ⟨t.coe_nonneg, NNReal.coe_le_coe.2 ht⟩ (NNReal.coe_le_coe.2 hst)

theorem radialMap_time_zero35 {z : ℂ} (hz : z ∈ D) : radialMap W 0 z = z := by
  have h : DiskSol W 0 z (fun _ => z) := by
    refine ⟨rfl, fun _ _ => hz, fun u hu => ?_⟩
    have e : Icc (0:ℝ) ((0:ℝ≥0):ℝ) = {0} := by simp
    have hu0 : u = 0 := by rw [e] at hu; exact hu
    rw [e, hu0]
    rw [hasDerivWithinAt_iff_tendsto_slope, diff_self, nhdsWithin_empty]
    exact tendsto_bot
  exact radialMap_eq h

theorem radialMap_ne_zero35 {z : ℂ} (hz : z ∈ radialDomain W τ) (h0 : z ≠ 0) {t : ℝ≥0}
    (ht : t ≤ τ) : radialMap W t z ≠ 0 := by
  obtain ⟨y, hy⟩ := hz
  rw [N21_3.radialMap_eq_of_le hy ht]
  exact N21_3.diskSol_ne_zero hy h0 ⟨t.coe_nonneg, NNReal.coe_le_coe.2 ht⟩

theorem norm_radialMap_lt35 {z : ℂ} (hz : z ∈ radialDomain W τ) {t : ℝ≥0} (ht : t ≤ τ) :
    ‖radialMap W t z‖ < 1 :=
  mem_ball_zero_iff.1 (radialMap_mem (N21_3.radialDomain_anti ht hz))

/-- The rate of `log |g_t|`. -/
theorem hasDeriv_logMod35 {z : ℂ} (hz : z ∈ radialDomain W τ) (h0 : z ≠ 0) {s : ℝ≥0}
    (hs : s ≤ τ) :
    HasDerivWithinAt (fun t : ℝ => logMod35 W t.toNNReal z)
      ((1 - ‖radialMap W s z‖^2)/‖radialMap W s z - cis (W s)‖^2) (Icc 0 (τ:ℝ)) s := by
  obtain ⟨y, hy⟩ := hz
  have hsI : (s:ℝ) ∈ Icc (0:ℝ) τ := ⟨s.coe_nonneg, NNReal.coe_le_coe.2 hs⟩
  have h := N21_3.hasDerivWithinAt_log_norm_diskSol hy h0 hsI
  have he : ∀ t ∈ Icc (0:ℝ) τ, logMod35 W t.toNNReal z = Real.log ‖y t‖ := fun t ht => by
    rw [logMod35, N21_3.radialMap_eq_of_le hy (Real.toNNReal_le_iff_le_coe.2 ht.2),
      Real.coe_toNNReal _ ht.1]
  refine (h.congr he (he _ hsI)).congr_deriv ?_
  rw [re_radQ_eq, norm_one_sub_mul_cis, norm_mul, norm_cis, mul_one, Real.toNNReal_coe,
    N21_3.radialMap_eq_of_le hy hs, norm_sub_rev]

/-- The exponential chart of the disk near `1`. -/
def ex35 (ζ : ℂ) : ℂ := Complex.exp (Complex.I * ζ)

theorem norm_ex35 (ζ : ℂ) : ‖ex35 ζ‖ = Real.exp (-ζ.im) := by
  rw [ex35, Complex.norm_exp]
  simp

theorem harmonic_logMod35 (hW : Continuous W) {r : ℝ}
    (hmap : ∀ ζ ∈ ball (0:ℂ) r ∩ H, ex35 ζ ∈ radialDomain W τ) {t : ℝ≥0} (ht : t ≤ τ) :
    HarmonicOnNhd (fun ζ => logMod35 W t (ex35 ζ)) (ball (0:ℂ) r ∩ H) := by
  have hWt : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (t:ℝ)) :=
    (hW.comp continuous_real_toNNReal).continuousOn
  have hO : IsOpen (ball (0:ℂ) r ∩ H) := isOpen_ball.inter QuantumZipper.isOpen_H
  have hd : DifferentiableOn ℂ (fun ζ => radialMap W t (ex35 ζ)) (ball (0:ℂ) r ∩ H) := by
    intro ζ hζ
    have h1 := (_root_.IGBlueprint.Lib.N21_1Pair.radialMap_deriv_inverse hWt
      (N21_3.radialDomain_anti ht (hmap ζ hζ))).differentiableAt
    have h2 : DifferentiableAt ℂ ex35 ζ := by
      unfold ex35
      fun_prop
    exact (h1.comp ζ h2).differentiableWithinAt
  intro ζ hζ
  exact (hd.analyticAt (hO.mem_nhds hζ)).harmonicAt_log_norm
    (radialMap_ne_zero35 (hmap ζ hζ) (Complex.exp_ne_zero _) ht)

/-- The size of `log |g_t|` in the chart. -/
theorem logMod_bounds35 {ζ : ℂ} (hζ : ex35 ζ ∈ radialDomain W τ) {s t : ℝ≥0} (hst : s ≤ t)
    (ht : t ≤ τ) : -ζ.im ≤ logMod35 W s (ex35 ζ) ∧
      logMod35 W s (ex35 ζ) ≤ logMod35 W t (ex35 ζ) ∧ logMod35 W t (ex35 ζ) < 0 := by
  have hD : ex35 ζ ∈ D := by
    have h := N21_3.radialDomain_anti (zero_le (a := τ)) hζ
    obtain ⟨y, hy⟩ := h
    rw [← hy.1]
    exact hy.2.1 ⟨le_rfl, le_rfl⟩
  have hp : ∀ {a : ℝ≥0}, a ≤ τ → 0 < ‖radialMap W a (ex35 ζ)‖ := fun ha =>
    norm_pos_iff.2 (radialMap_ne_zero35 hζ (Complex.exp_ne_zero _) ha)
  refine ⟨?_, Real.log_le_log (hp (hst.trans ht)) (norm_radialMap_mono35 hζ hst ht),
    Real.log_neg (hp ht) (norm_radialMap_lt35 hζ ht)⟩
  have h1 := norm_radialMap_mono35 hζ (zero_le (a := s)) (hst.trans ht)
  rw [radialMap_time_zero35 hD, norm_ex35] at h1
  have h2 := Real.log_le_log (Real.exp_pos _) h1
  rwa [Real.log_exp] at h2

/-- Comparison of the increments of `log |g_t|` at two points. -/
theorem increment_compare35 (hW : Continuous W) {r : ℝ} (hr : 0 < r)
    (hmap : ∀ ζ ∈ ball (0:ℂ) r ∩ H, ex35 ζ ∈ radialDomain W τ) {s t : ℝ≥0} (hst : s ≤ t)
    (ht : t ≤ τ) {w w₀ : ℂ} (hw : ‖w‖ ≤ r/4) (hwi : 0 < w.im) (hw₀ : ‖w₀‖ ≤ r/4)
    (hw₀i : 0 < w₀.im) :
    (logMod35 W t (ex35 w) - logMod35 W s (ex35 w)) * w₀.im ≤
      108 * (w.im * (logMod35 W t (ex35 w₀) - logMod35 W s (ex35 w₀))) := by
  refine halfDisc_compare35 (u := fun ζ => logMod35 W t (ex35 ζ) - logMod35 W s (ex35 ζ)) hr
    ((harmonic_logMod35 hW hmap ht).sub (harmonic_logMod35 hW hmap (hst.trans ht)))
    (fun ζ hζ => sub_nonneg.2 (logMod_bounds35 (hmap ζ hζ) hst ht).2.1) (fun x _ => ?_)
    hw hwi hw₀ hw₀i
  have h1 : Tendsto (fun ζ : ℂ => ζ.im) (𝓝[ball 0 r ∩ H] (x:ℂ)) (𝓝 0) := by
    have := (Complex.continuous_im.tendsto (x:ℂ)).mono_left
      (nhdsWithin_le_nhds (s := ball 0 r ∩ H))
    rwa [Complex.ofReal_im] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ζ hζ
    exact sub_nonneg.2 (logMod_bounds35 (hmap ζ hζ) hst ht).2.1
  · filter_upwards [self_mem_nhdsWithin] with ζ hζ
    have := logMod_bounds35 (hmap ζ hζ) hst ht
    show logMod35 W t (ex35 ζ) - logMod35 W s (ex35 ζ) ≤ ζ.im
    linarith [this.1, this.2.2]

/-- Comparison of `log |g_t|` itself. -/
theorem logMod_compare35 (hW : Continuous W) {r : ℝ} (hr : 0 < r)
    (hmap : ∀ ζ ∈ ball (0:ℂ) r ∩ H, ex35 ζ ∈ radialDomain W τ) {w w₀ : ℂ} (hw : ‖w‖ ≤ r/4)
    (hwi : 0 < w.im) (hw₀ : ‖w₀‖ ≤ r/4) (hw₀i : 0 < w₀.im) :
    -logMod35 W τ (ex35 w) * w₀.im ≤ 108 * (w.im * -logMod35 W τ (ex35 w₀)) := by
  refine halfDisc_compare35 (u := fun ζ => -logMod35 W τ (ex35 ζ)) hr
    ((harmonic_logMod35 hW hmap le_rfl).neg)
    (fun ζ hζ => neg_nonneg.2 (logMod_bounds35 (hmap ζ hζ) le_rfl le_rfl).2.2.le) (fun x _ => ?_)
    hw hwi hw₀ hw₀i
  have h1 : Tendsto (fun ζ : ℂ => ζ.im) (𝓝[ball 0 r ∩ H] (x:ℂ)) (𝓝 0) := by
    have := (Complex.continuous_im.tendsto (x:ℂ)).mono_left
      (nhdsWithin_le_nhds (s := ball 0 r ∩ H))
    rwa [Complex.ofReal_im] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ζ hζ
    exact neg_nonneg.2 (logMod_bounds35 (hmap ζ hζ) le_rfl le_rfl).2.2.le
  · filter_upwards [self_mem_nhdsWithin] with ζ hζ
    have := logMod_bounds35 (hmap ζ hζ) le_rfl le_rfl
    show -logMod35 W τ (ex35 ζ) ≤ ζ.im
    linarith [this.1]

end IGBlueprint.Lib.N35_3
