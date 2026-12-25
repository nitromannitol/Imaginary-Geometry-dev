import MoT.S04B1D
import MoT.S04B1Def

/-!
# B1, part F: the Bessel equation on one path

For a continuous path `X` on `[0,∞)`: the clock `clk X`, and `mgf X_y = U_y - U_0 - c ∫₀^y (kv/4) U` (the driving path before the time
change). If `b (clk X y) = mgf X y` for `y ≤ x`, then `U` read in the clock solves the Bessel equation driven by `b` up to `clk X x`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace MoT.S04B1

variable {γ v d : ℝ} {X : ℝ → ℝ}

/-- `U = e^{γX/2}`. -/
def uu (γ : ℝ) (X : ℝ → ℝ) (x : ℝ) : ℝ := Real.exp (γ / 2 * X x)

/-- The clock from time zero. -/
def clk (γ v : ℝ) (X : ℝ → ℝ) (y : ℝ≥0) : ℝ := ∫ r in (0 : ℝ)..y, speed γ v X r

/-- `U_y - U_0 - c ∫₀^y (kv/4) U`. -/
def mgf (γ v d : ℝ) (X : ℝ → ℝ) (y : ℝ≥0) : ℝ :=
  uu γ X y - uu γ X 0 - coef γ v d * ∫ r in (0 : ℝ)..y, γ ^ 2 * v / 4 * uu γ X r

theorem speed_eq (γ v : ℝ) (X : ℝ → ℝ) (x : ℝ) : speed γ v X x = γ ^ 2 * v / 4 * uu γ X x ^ 2 := by
  rw [speed, uu, ← Real.exp_nat_mul]; congr 2; push_cast; ring

theorem uu_pos (γ : ℝ) (X : ℝ → ℝ) (x : ℝ) : 0 < uu γ X x := Real.exp_pos _

theorem speed_pos (hγ : 0 < γ) (hv : 0 < v) (x : ℝ) : 0 < speed γ v X x := by unfold speed; positivity

theorem continuous_uu (hX : Continuous X) : Continuous (uu γ X) := by unfold uu; fun_prop

theorem continuous_speed (hX : Continuous X) : Continuous (speed γ v X) := by unfold speed; fun_prop

theorem continuous_clk (hX : Continuous X) : Continuous (clk γ v X) :=
  (intervalIntegral.continuous_primitive (fun _ _ => (continuous_speed hX).intervalIntegrable _ _) 0).comp NNReal.continuous_coe

theorem continuous_mgf (hX : Continuous X) : Continuous (mgf γ v d X) := by
  have h := continuous_uu (γ := γ) hX
  exact ((h.comp NNReal.continuous_coe).sub continuous_const).sub (continuous_const.mul
    ((intervalIntegral.continuous_primitive (fun _ _ => (continuous_const.mul h).intervalIntegrable _ _) 0).comp NNReal.continuous_coe))

theorem clk_zero : clk γ v X 0 = 0 := by simp [clk]

theorem strictMono_clk (hγ : 0 < γ) (hv : 0 < v) (hX : Continuous X) : StrictMono (clk γ v X) := by
  intro s t hst
  have hc := continuous_speed (γ := γ) (v := v) hX
  have := intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 s) (hc.intervalIntegrable s t) (μ := volume)
  have h1 := intervalIntegral.intervalIntegral_pos_of_pos (hc.intervalIntegrable (μ := volume) s t) (fun r => speed_pos hγ hv r) (NNReal.coe_lt_coe.2 hst)
  simp only [clk]; linarith

theorem clk_nonneg (hγ : 0 < γ) (hv : 0 < v) (y : ℝ≥0) : 0 ≤ clk γ v X y :=
  intervalIntegral.integral_nonneg y.coe_nonneg fun r _ => (speed_pos hγ hv r).le

theorem clock_eq_clk (y : ℝ≥0) : clock γ v (Ici 0) X y = clk γ v X y := by
  rw [clock, clk, intervalIntegral.integral_of_le y.coe_nonneg, ← integral_Icc_eq_integral_Ioc, Ici_inter_Iic]

/-- `U` in the time of the clock, at `s = τ(y)`. -/
theorem inClock_clk (hγ : 0 < γ) (hv : 0 < v) (hX : Continuous X) (y u : ℝ≥0) (h : clk γ v X y = u) :
    inClock γ v (Ici 0) X u = uu γ X y := by
  have hex : ∃ x ∈ Ici (0 : ℝ), clock γ v (Ici 0) X x = u := ⟨y, y.2, by rw [clock_eq_clk, h]⟩
  rw [inClock, dite_eq_left hex]
  obtain ⟨h1, h2⟩ := hex.choose_spec
  have h3 : clk γ v X ⟨hex.choose, h1⟩ = clk γ v X y := (clock_eq_clk ⟨hex.choose, h1⟩).symm.trans (h2.trans h.symm)
  have h4 := (strictMono_clk hγ hv hX).injective h3
  rw [uu, ← h4]; rfl

theorem inClock_of_forall_lt {I : Set ℝ} {u : ℝ≥0} (h : ∀ x ∈ I, clock γ v I X x < u) : inClock γ v I X u = 0 := by
  rw [inClock, dite_eq_right]
  rintro ⟨x, hx, h2⟩
  exact (h x hx).ne h2

/-- `V = inClock` is continuous on the closed range `[0, τ(y)]`. -/
theorem continuousOn_inClock (hγ : 0 < γ) (hv : 0 < v) (hX : Continuous X) (y : ℝ≥0) :
    ContinuousOn (fun r : ℝ => inClock γ v (Ici 0) X r.toNNReal) (Icc 0 (clk γ v X y)) := by
  intro r hr
  have h1 : ((r.toNNReal : ℝ≥0) : ℝ) < clk γ v X (y + 1) := by
    rw [Real.coe_toNNReal r hr.1]; exact hr.2.trans_lt (strictMono_clk hγ hv hX (lt_add_one y))
  have h2 := continuousAt_read (continuous_clk hX) (strictMono_clk hγ hv hX) clk_zero
    ((continuous_uu (γ := γ) hX).comp NNReal.continuous_coe) (fun y u h => inClock_clk hγ hv hX y u h) h1
  exact (ContinuousAt.comp (f := Real.toNNReal) h2 continuous_real_toNNReal.continuousAt).continuousWithinAt

theorem inClock_pos (hγ : 0 < γ) (hv : 0 < v) (hX : Continuous X) (y : ℝ≥0) {r : ℝ≥0} (hr : (r : ℝ) ≤ clk γ v X y) :
    0 < inClock γ v (Ici 0) X r := by
  obtain ⟨z, -, hz⟩ := surj_clock (continuous_clk hX) clk_zero hr
  rw [inClock_clk hγ hv hX z r hz]; exact uu_pos _ _ _

theorem intervalIntegrable_inv_inClock (hγ : 0 < γ) (hv : 0 < v) (hX : Continuous X) (y : ℝ≥0) :
    IntervalIntegrable (fun r : ℝ => (inClock γ v (Ici 0) X r.toNNReal)⁻¹) volume 0 (clk γ v X y) := by
  have h0 : 0 ≤ clk γ v X y := clk_nonneg hγ hv _
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le h0]
  refine (continuousOn_inClock hγ hv hX y).inv₀ fun r hr => (inClock_pos hγ hv hX y ?_).ne'
  rw [Real.coe_toNNReal r hr.1]; exact hr.2

/-- Change of variables: `∫₀^{τ(y)} dτ/U = ∫₀^y (kv/4) U dx`. -/
theorem integral_inv_inClock (hγ : 0 < γ) (hv : 0 < v) (hX : Continuous X) (y : ℝ≥0) :
    ∫ r in (0 : ℝ)..clk γ v X y, (inClock γ v (Ici 0) X r.toNNReal)⁻¹ = ∫ r in (0 : ℝ)..y, γ ^ 2 * v / 4 * uu γ X r := by
  set f : ℝ → ℝ := fun x => ∫ r in (0 : ℝ)..x, speed γ v X r
  have hc := continuous_speed (γ := γ) (v := v) hX
  have hd : ∀ x, HasDerivAt f (speed γ v X x) x := fun x => (hc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hf : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have hfc : ∀ x (hx : 0 ≤ x), f x = clk γ v X ⟨x, hx⟩ := fun x hx => rfl
  have hmono := (strictMono_clk (γ := γ) (v := v) hγ hv hX).monotone
  have himg : f '' uIcc (0 : ℝ) y ⊆ Icc 0 (clk γ v X y) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [uIcc_of_le y.coe_nonneg] at hx
    rw [hfc x hx.1]
    exact ⟨clk_nonneg hγ hv _, hmono hx.2⟩
  have h1 := intervalIntegral.integral_comp_mul_deriv'' (a := (0 : ℝ)) (b := y) (f := f) (f' := speed γ v X)
    (g := fun r => (inClock γ v (Ici 0) X r.toNNReal)⁻¹) hf.continuousOn (fun x _ => (hd x).hasDerivWithinAt) hc.continuousOn
    (((continuousOn_inClock hγ hv hX y).inv₀ fun r hr => (inClock_pos hγ hv hX y (by
      rw [Real.coe_toNNReal r hr.1]; exact hr.2)).ne').mono himg)
  have h0 : f 0 = 0 := by simp [f]
  rw [h0] at h1
  change _ = ∫ r in (0 : ℝ)..clk γ v X y, (inClock γ v (Ici 0) X r.toNNReal)⁻¹ at h1
  rw [← h1]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le y.coe_nonneg] at hx
  have h2 : inClock γ v (Ici 0) X (f x).toNNReal = uu γ X x := by
    refine inClock_clk hγ hv hX ⟨x, hx.1⟩ _ ?_
    rw [Real.coe_toNNReal _ (himg ⟨x, by rw [uIcc_of_le y.coe_nonneg]; exact hx, rfl⟩).1]; rfl
  simp only [Function.comp, h2, speed_eq]
  have := (uu_pos γ X x).ne'
  field_simp

/-- **The equation on one path.** -/
theorem solvesUpTo_of_mgf (hγ : 0 < γ) (hv : 0 < v) (hX : Continuous X) {b : ℝ≥0 → ℝ} (x : ℝ≥0)
    (hb : ∀ y ≤ x, ∀ s : ℝ≥0, clk γ v X y = s → b s = mgf γ v d X y) :
    SolvesUpTo (coef γ v d) (uu γ X 0) b (inClock γ v (Ici 0) X) (clk γ v X x) := by
  intro s hs
  obtain ⟨y, hy, hys⟩ := surj_clock (continuous_clk hX) clk_zero hs
  refine ⟨by rw [← hys]; exact intervalIntegrable_inv_inClock hγ hv hX y, ?_⟩
  simp only [div_eq_mul_inv]
  rw [intervalIntegral.integral_const_mul, ← hys, integral_inv_inClock hγ hv hX y, inClock_clk hγ hv hX y s hys, hb y hy s hys, mgf]
  ring

/-- Passage to a finite total clock `ζ`: if `V` and `b` are continuous, `∫₀^∞ U < ∞`, the equation holds up to and including `ζ`. -/
theorem solvesUpTo_total (hγ : 0 < γ) (hv : 0 < v) (hX : Continuous X) {b : ℝ≥0 → ℝ} (hbc : Continuous b)
    (hVc : Continuous (inClock γ v (Ici 0) X)) {ζ : ℝ} (hζ : Tendsto (clk γ v X) atTop (𝓝 ζ))
    (hU : IntegrableOn (uu γ X) (Ici 0)) (h : ∀ x, SolvesUpTo (coef γ v d) (uu γ X 0) b (inClock γ v (Ici 0) X) (clk γ v X x)) :
    SolvesUpTo (coef γ v d) (uu γ X 0) b (inClock γ v (Ici 0) X) ζ := by
  have hlt := lt_of_tendsto_clock (strictMono_clk hγ hv hX) hζ
  have hζ0 : 0 ≤ ζ := by have := hlt 0; rw [clk_zero] at this; exact this.le
  have hint : IntegrableOn (fun r : ℝ => (inClock γ v (Ici 0) X r.toNNReal)⁻¹) (Ioc 0 ζ) := by
    refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_right (l := atTop) (b := fun n : ℕ => clk γ v X n)
      (I := γ ^ 2 * v / 4 * ∫ x in Ici 0, uu γ X x) (fun n => ?_) (hζ.comp tendsto_natCast_atTop_atTop) (Eventually.of_forall fun n => ?_)
    · have h0 : 0 ≤ clk γ v X n := clk_nonneg hγ hv _
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h0).1 (intervalIntegrable_inv_inClock hγ hv hX n)
    · have h0 : 0 ≤ clk γ v X n := clk_nonneg hγ hv _
      rw [setIntegral_congr_fun (g := fun r : ℝ => (inClock γ v (Ici 0) X r.toNNReal)⁻¹) measurableSet_Ioc fun r hr => by
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 (inClock_pos hγ hv hX n (by rw [Real.coe_toNNReal r hr.1.le]; exact hr.2)))]]
      rw [← intervalIntegral.integral_of_le h0, integral_inv_inClock hγ hv hX n, intervalIntegral.integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg _)]
      exact setIntegral_mono_set hU (ae_of_all _ fun x => (uu_pos γ X x).le)
        (Eventually.of_forall fun x (hx : x ∈ Ioc _ _) => hx.1.le)
  intro s hs
  rcases hs.lt_or_eq with hs | hs
  · obtain ⟨y, hy⟩ := ((tendsto_order.1 hζ).1 _ hs).exists
    exact h y s hy.le
  · refine ⟨by rw [hs]; exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hζ0).2 hint, ?_⟩
    -- both sides are continuous along `clk n → ζ`
    have hInt : IntegrableOn (fun r : ℝ => coef γ v d / inClock γ v (Ici 0) X r.toNNReal) (Icc 0 ζ) := by
      simp only [div_eq_mul_inv]
      exact ((integrableOn_Icc_iff_integrableOn_Ioc (by simp)).2 hint).const_mul _
    have hcI := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := ζ)
      (f := fun r : ℝ => coef γ v d / inClock γ v (Ici 0) X r.toNNReal) (by rwa [uIcc_of_le hζ0])
    set t : ℕ → ℝ≥0 := fun n => (clk γ v X n).toNNReal
    have htc : ∀ n, ((t n : ℝ≥0) : ℝ) = clk γ v X n := fun n => Real.coe_toNNReal _ (clk_nonneg hγ hv _)
    have ht : Tendsto t atTop (𝓝 s) := by
      have : Tendsto t atTop (𝓝 ζ.toNNReal) := (continuous_real_toNNReal.tendsto _).comp (hζ.comp tendsto_natCast_atTop_atTop)
      rwa [← hs, Real.toNNReal_coe] at this
    have h1 : Tendsto (fun n => ∫ r in (0 : ℝ)..t n, coef γ v d / inClock γ v (Ici 0) X r.toNNReal) atTop
        (𝓝 (∫ r in (0 : ℝ)..s, coef γ v d / inClock γ v (Ici 0) X r.toNNReal)) := by
      have h2 := hcI ζ (by rw [uIcc_of_le hζ0]; exact ⟨hζ0, le_rfl⟩)
      rw [hs]
      refine h2.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩)
      · simp only [htc]; exact hζ.comp tendsto_natCast_atTop_atTop
      · rw [uIcc_of_le hζ0]; exact ⟨(t n).2, by rw [htc]; exact (hlt _).le⟩
    refine tendsto_nhds_unique ((hVc.tendsto s).comp ht) (((tendsto_const_nhds.add ((hbc.tendsto s).comp ht)).add h1).congr fun n => ?_)
    exact ((h n (t n) (htc n).le).2).symm

end MoT.S04B1
