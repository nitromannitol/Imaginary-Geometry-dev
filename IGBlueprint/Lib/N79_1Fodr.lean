import IGBlueprint.Lib.N79_1FodrDrv
import IGBlueprint.Lib.N46_3FinMea

/-!
# Node 79.1, second line: `DriveStep`

A traversal of the disc has a continuous radial driver, which is measurable in the curve. On a measurable null set the curve is replaced by the
radius (`inner_ray`), so that every curve is a traversal; the driver is then measurable by `N46_3Fin.Mf.drv_meas`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N79_1Fodr

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_1Foa (left Inner Driven DriveStep)
open IGBlueprint.Lib.N23_1Fin (logIncr)

/-- The radius. -/
def ray (v t : ℝ) : ℂ := (Real.exp (-t) : ℂ) * cis v

theorem ray_norm (v t : ℝ) : ‖ray v t‖ = Real.exp (-t) := by
  rw [ray, norm_mul, norm_cis, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

theorem ray_cont (v : ℝ) : Continuous (ray v) := by unfold ray; fun_prop

/-- Below the radius the disc is free. -/
theorem ray_left {v s t ρ : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hρ : ρ ∈ Icc (0 : ℝ) 1) (h : s < t ∨ ρ < 1) : (ρ : ℂ) * ray v t ∈ left (ray v) s := by
  have h0 := Real.exp_pos (-t)
  have h1 : Real.exp (-t) ≤ Real.exp (-s) := Real.exp_le_exp.2 (by linarith)
  have h2 : ρ * Real.exp (-t) < Real.exp (-s) := by
    rcases h with h | h
    · have : Real.exp (-t) < Real.exp (-s) := Real.exp_lt_exp.2 (by linarith)
      nlinarith [hρ.1, hρ.2]
    · nlinarith [hρ.1, hρ.2]
  have h3 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h4 : ball (0 : ℂ) (Real.exp (-s)) ⊆ D \ ray v '' Icc 0 s := fun z hz => by
    have hz' := mem_ball_zero_iff.1 hz
    refine ⟨mem_ball_zero_iff.2 (hz'.trans_le h3), ?_⟩
    rintro ⟨r, hr, rfl⟩
    rw [ray_norm, Real.exp_lt_exp] at hz'
    linarith [hr.2]
  refine (convex_ball (0:ℂ) _).isPreconnected.subset_connectedComponentIn (mem_ball_self (Real.exp_pos _)) h4 (mem_ball_zero_iff.2 ?_)
  rwa [norm_mul, ray_norm, Complex.norm_real, Real.norm_of_nonneg hρ.1]

/-- **The radius is a traversal.** -/
theorem inner_ray (v : ℝ) : Inner v (ray v) where
  cont := (ray_cont v).continuousOn
  start := by simp [ray]
  mem t ht := ⟨by rw [ray_norm]; exact Real.exp_le_one_iff.2 (by linarith), norm_pos_iff.1 (by rw [ray_norm]; exact Real.exp_pos _)⟩
  lim := by
    rw [tendsto_zero_iff_norm_tendsto_zero, show (fun t => ‖ray v t‖) = fun t => Real.exp (-t) from funext (ray_norm v)]
    exact Real.tendsto_exp_neg_atTop_nhds_zero
  strict s t hs hst := by
    refine ⟨connectedComponentIn_mono _ (sdiff_subset_sdiff_right (image_mono (Icc_subset_Icc_right hst.le))), fun h => ?_⟩
    have h1 := h (ray_left (v := v) (ρ := 1) hs hst.le ⟨zero_le_one, le_rfl⟩ (.inl hst))
    rw [Complex.ofReal_one, one_mul] at h1
    exact (connectedComponentIn_subset _ _ h1).2 ⟨t, ⟨hs.trans hst.le, le_rfl⟩, rfl⟩
  near a b ha hab := by
    refine ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, fun u hu ε hε => ?_⟩
    have h1 : max 0 (1 - ε / 2) < 1 := max_lt one_pos (by linarith)
    refine ⟨fun r => (max 0 (1 - ε / 2) : ℝ) * ray v r, (continuous_const.mul (ray_cont v)).continuousOn,
      fun r hr => ray_left (by linarith) hr.1 ⟨le_max_left _ _, h1.le⟩ (.inr h1), fun r hr => ?_⟩
    have h2 : 0 ≤ r := by linarith [hr.1]
    rw [dist_eq_norm, show ((max 0 (1 - ε / 2) : ℝ) : ℂ) * ray v r - ray v r = ((max 0 (1 - ε / 2) - 1 : ℝ) : ℂ) * ray v r by push_cast; ring, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith), ray_norm]
    have h3 : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h4 := le_max_right 0 (1 - ε / 2)
    nlinarith [Real.exp_pos (-r)]

variable {T : Type} [MeasurableSpace T]

/-- **The logarithm of the extended traversal is measurable in the curve.** -/
theorem Lv_meas (v : ℝ) {c : T → ℝ → ℂ} (h : ∀ t, Measurable fun x => c x t) (t : ℝ) : Measurable fun x => Lv v (c x) t := by
  have h1 : Measurable fun x => logIncr (fun r : ℝ≥0 => c x r) t.toNNReal := by
    refine (StronglyMeasurable.limUnder (l := atTop) fun k : ℕ => Measurable.stronglyMeasurable ?_).measurable
    exact Finset.measurable_sum _ fun i _ => Complex.measurable_log.comp ((h _).div (h _))
  exact measurable_const.add h1

/-- **The driver of the second line.** -/
theorem driveStep : DriveStep := by
  intro T _ μ _ v c hc hI
  classical
  set N := toMeasurable μ {x | ¬ Inner v (c x)} with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : μ N = 0 := (measure_toMeasurable _).trans hI
  let b : T → ℝ → ℂ := fun x => if x ∈ N then ray v else c x
  have hb : ∀ x, Inner v (b x) := fun x => by
    by_cases hx : x ∈ N
    · simp only [b, hx, if_true]; exact inner_ray v
    · simp only [b, hx, if_false]; exact not_not.1 fun h => hx (subset_toMeasurable _ _ h)
  have hbm : ∀ t, Measurable fun x => b x t := fun t => by
    have e : (fun x => b x t) = fun x => if x ∈ N then ray v t else c x t := funext fun x => by
      by_cases hx : x ∈ N <;> simp [b, hx]
    rw [e]; exact Measurable.ite hNm measurable_const (hc t)
  have hw : ∀ x, ∃ w, (lf v (b x)).drives w := fun x => (N45_1Fin.n45_1 _ (In.lf_valid (hb x))).2.1.exists
  choose w hw using hw
  have M : N46_3Fin.Mf (fun x => lf v (b x)) w := ⟨Lv_meas v hbm, fun x => In.lf_valid (hb x), hw⟩
  refine ⟨fun x r => w x r, fun t => M.drv_meas measurable_const, ?_⟩
  have h1 : ∀ᵐ x ∂μ, x ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  filter_upwards [h1] with x hx
  have h2 := driven_of (hb x) (hw x)
  rwa [show b x = c x by simp only [b, hx, if_false]] at h2

end IGBlueprint.Lib.N79_1Fodr
