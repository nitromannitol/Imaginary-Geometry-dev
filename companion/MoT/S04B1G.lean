import MoT.S04B1C
import MoT.S04B1E
import MoT.S04B1F

/-!
# B1, part G: the driving Brownian motion

`drv Y w` is the driving path of `U` in the time of the clock, continued by the path `w` after a finite total clock. It is the pointwise limit
of the time changed processes of part C with the truncation `H = truncH n` and the noise `w_{t/(n+1)}` (`tendsto_drv`), hence a Brownian
motion (`isPreBrownianReal_drv`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE
open scoped NNReal ENNReal

namespace MoT.S04B1

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {γ v d x₀ : ℝ}

theorem tendsto_coe_top : Tendsto (fun y : ℝ≥0 => (y : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 tendsto_id

/-! ### Agreement with the truncated processes -/

theorem continuous_driftPath {b : ℝ≥0 → ℝ} (hb : Continuous b) : Continuous (driftPath v d x₀ b) := by
  unfold driftPath; fun_prop

theorem expP_eq (B : ℝ≥0 → Ω → ℝ) (r : ℝ) (ω : Ω) : expP v d x₀ (γ / 2) B r.toNNReal ω = uu γ (driftPath v d x₀ (B · ω)) r := rfl

theorem expP_eq' (B : ℝ≥0 → Ω → ℝ) (y : ℝ≥0) (ω : Ω) : expP v d x₀ (γ / 2) B y ω = uu γ (driftPath v d x₀ (B · ω)) y := by
  rw [← expP_eq, Real.toNNReal_coe]

theorem uu_zero {b : ℝ≥0 → ℝ} (hb : b 0 = 0) : uu γ (driftPath v d x₀ b) 0 = Real.exp (γ / 2 * x₀) := by simp [uu, driftPath, hb]

theorem coef_mul (hγ : 0 < γ) (hv : 0 < v) (u : ℝ) : (d * (γ / 2) + v * (γ / 2) ^ 2 / 2) * u = coef γ v d * (γ ^ 2 * v / 4 * u) := by
  unfold coef dim; field_simp; ring

theorem martH_eq (hγ : 0 < γ) (hv : 0 < v) {B : ℝ≥0 → Ω → ℝ} {ω : Ω} (hB0 : B 0 ω = 0) {R : ℝ} {y : ℝ≥0}
    (hR : ∀ r : ℝ, 0 ≤ r → r ≤ y → uu γ (driftPath v d x₀ (B · ω)) r ≤ R) :
    martH v d x₀ (γ / 2) (truncH R) B y ω = mgf γ v d (driftPath v d x₀ (B · ω)) y ∧
      brkH v d x₀ (γ / 2) (truncH R) B y ω = clk γ v (driftPath v d x₀ (B · ω)) y := by
  set Y := driftPath v d x₀ (B · ω)
  have hab : ∀ r : ℝ, 0 ≤ r → r ≤ y → |uu γ Y r| ≤ R := fun r h0 h1 => by rw [abs_of_pos (uu_pos _ _ _)]; exact hR r h0 h1
  have hid : ∀ r : ℝ, 0 ≤ r → r ≤ y → truncH R (uu γ Y r) = uu γ Y r := fun r h0 h1 => (truncH_eventuallyEq (hab r h0 h1)).eq_of_nhds
  constructor
  · rw [martH, mgf, expP_eq', hid y y.coe_nonneg le_rfl, ← uu_zero (γ := γ) (v := v) (d := d) (b := (B · ω)) hB0,
      hid 0 le_rfl y.coe_nonneg, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le y.coe_nonneg] at hr
    simp only [expP_eq]
    rw [genH_truncH _ _ _ (hab r hr.1 hr.2), coef_mul hγ hv]
  · rw [brkH, clk]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le y.coe_nonneg] at hr
    simp only [expP_eq]
    rw [brH_truncH _ _ (hab r hr.1 hr.2), speed_eq]
    ring

/-! ### The driving path -/

/-- The total clock is infinite, or finite with `U → 0` integrably. -/
def Good (γ v : ℝ) (Y : ℝ → ℝ) : Prop :=
  Tendsto (clk γ v Y) atTop atTop ∨ (Tendsto (uu γ Y) atTop (𝓝 0) ∧ IntegrableOn (uu γ Y) (Ici 0) ∧ IntegrableOn (speed γ v Y) (Ici 0))

open Classical in
/-- The driving path in the time of the clock, continued by `w` after the total clock. -/
def drv (γ v d : ℝ) (Y : ℝ → ℝ) (w : HalfPath) (u : ℝ≥0) : ℝ :=
  if h : ∃ y, clk γ v Y y = u then mgf γ v d Y h.choose
  else limUnder atTop (mgf γ v d Y) + (w ((u : ℝ) - limUnder atTop (clk γ v Y)).toNNReal - w 0)

theorem drv_clk (hγ : 0 < γ) (hv : 0 < v) {Y : ℝ → ℝ} (hY : Continuous Y) (w : HalfPath) (y u : ℝ≥0) (h : clk γ v Y y = u) :
    drv γ v d Y w u = mgf γ v d Y y := by
  have hex : ∃ y, clk γ v Y y = u := ⟨y, h⟩
  rw [drv, dite_eq_left hex, (strictMono_clk hγ hv hY).injective (hex.choose_spec.trans h.symm)]

theorem tendsto_total {Y : ℝ → ℝ} (h1 : IntegrableOn (speed γ v Y) (Ici 0)) :
    Tendsto (clk γ v Y) atTop (𝓝 (∫ y in Ici 0, speed γ v Y y)) := by
  rw [integral_Ici_eq_integral_Ioi]
  exact intervalIntegral_tendsto_integral_Ioi 0 (h1.mono_set Ioi_subset_Ici_self) tendsto_coe_top

theorem exists_tendsto_mgf {Y : ℝ → ℝ} (h0 : Tendsto (uu γ Y) atTop (𝓝 0)) (h1 : IntegrableOn (uu γ Y) (Ici 0)) :
    ∃ L, Tendsto (mgf γ v d Y) atTop (𝓝 L) := by
  have h2 := intervalIntegral_tendsto_integral_Ioi 0 ((h1.mono_set Ioi_subset_Ici_self).const_mul (γ ^ 2 * v / 4)) tendsto_coe_top
  exact ⟨_, ((h0.comp tendsto_coe_top).sub_const _).sub (h2.const_mul _)⟩

theorem drv_after (hγ : 0 < γ) (hv : 0 < v) {Y : ℝ → ℝ} (hY : Continuous Y) (w : HalfPath) {ζ L : ℝ} (hζ : Tendsto (clk γ v Y) atTop (𝓝 ζ))
    (hL : Tendsto (mgf γ v d Y) atTop (𝓝 L)) {u : ℝ≥0} (hu : ζ ≤ u) : drv γ v d Y w u = L + (w ((u : ℝ) - ζ).toNNReal - w 0) := by
  have hex : ¬ ∃ y, clk γ v Y y = u := by
    rintro ⟨y, hy⟩
    have := lt_of_tendsto_clock (strictMono_clk hγ hv hY) hζ y
    rw [hy] at this; exact absurd hu (not_le.2 this)
  rw [drv, dite_eq_right hex, hζ.limUnder_eq, hL.limUnder_eq]

theorem continuous_drv (hγ : 0 < γ) (hv : 0 < v) {Y : ℝ → ℝ} (hY : Continuous Y) (hG : Good γ v Y) (w : HalfPath) :
    Continuous (drv γ v d Y w) := by
  have hT := continuous_clk (γ := γ) (v := v) hY
  have hs := strictMono_clk hγ hv hY
  rcases hG with h | ⟨h0, h1, h2⟩
  · refine continuous_iff_continuousAt.2 fun u => ?_
    obtain ⟨y, hy⟩ := (h.eventually_gt_atTop (u : ℝ)).exists
    exact continuousAt_read hT hs clk_zero (continuous_mgf (d := d) hY) (fun y u hu => drv_clk hγ hv hY w y u hu) hy
  · obtain ⟨L, hL⟩ := exists_tendsto_mgf (v := v) (d := d) h0 h1
    have hζ := tendsto_total h2
    refine continuous_read hT hs clk_zero (continuous_mgf (d := d) hY) (fun y u hu => drv_clk hγ hv hY w y u hu) hζ hL
      (k := fun u => w ((u : ℝ) - _).toNNReal - w 0) (by fun_prop) (fun u hu => ?_) fun u hu => drv_after hγ hv hY w hζ hL hu
    simp [hu]

/-- The levels of the noise. -/
def lev (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0) + 1)

theorem lev_pos (n : ℕ) : 0 < lev n := by unfold lev; positivity

theorem tendsto_lev : Tendsto lev atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- The approximating Brownian motions of part C. -/
def appr (γ v d x₀ : ℝ) (B : ℝ≥0 → Ω → ℝ) (n : ℕ) (u : ℝ≥0) (p : Ω × HalfPath) : ℝ :=
  noisy v d x₀ (γ / 2) (truncH n) B (lev n) (ZhanGT4.invClockT (noisyClock v d x₀ (γ / 2) (truncH n) B (lev n)) u p) p

theorem tendsto_drv (hγ : 0 < γ) (hv : 0 < v) {B : ℝ≥0 → Ω → ℝ} (hBc : ∀ ω, Continuous (B · ω)) (hB0 : ∀ ω, B 0 ω = 0) (p : Ω × HalfPath)
    (hG : Good γ v (driftPath v d x₀ (B · p.1))) (u : ℝ≥0) :
    Tendsto (fun n : ℕ => appr γ v d x₀ B n u p) atTop (𝓝 (drv γ v d (driftPath v d x₀ (B · p.1)) p.2 u)) := by
  set Y := driftPath v d x₀ (B · p.1) with hYdef
  have hY : Continuous Y := continuous_driftPath (hBc p.1)
  have hU := continuous_uu (γ := γ) hY
  set y : ℕ → ℝ≥0 := fun n => ZhanGT4.invClockT (noisyClock v d x₀ (γ / 2) (truncH n) B (lev n)) u p
  have hf := fun n : ℕ => noisyClock_facts (v := v) (d := d) (x₀ := x₀) (a := γ / 2) (B := B) hBc hv.le (contDiff_truncH n) (lev_pos n)
  have hy : ∀ n : ℕ, brkH v d x₀ (γ / 2) (truncH n) B (y n) p.1 + lev n * y n = u := fun n =>
    (ZhanGT4.invClock_eq_coe (C := noisyClock v d x₀ (γ / 2) (truncH n) B (lev n)) (c := lev n) (fun p => (hf n p).1) (fun p => (hf n p).2.2.1)
      (NNReal.coe_pos.2 (lev_pos n)) (fun p r => (hf n p).2.2.2 r) u p).2.1
  have hs := strictMono_clk hγ hv hY
  have hbd : ∀ x : ℝ≥0, ∀ᶠ n : ℕ in atTop, ∀ r : ℝ, 0 ≤ r → r ≤ x → uu γ Y r ≤ n := fun x => by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := x)).bddAbove_image hU.continuousOn
    filter_upwards [eventually_ge_atTop ⌈C⌉₊] with n hn r h0 h1
    exact (hC ⟨r, ⟨h0, h1⟩, rfl⟩).trans ((Nat.le_ceil C).trans (Nat.cast_le.2 hn))
  have hbefore : ∀ ys, clk γ v Y ys = u → Tendsto (fun n => appr γ v d x₀ B n u p) atTop (𝓝 (drv γ v d Y p.2 u)) := fun ys hys => by
    rw [drv_clk hγ hv hY p.2 ys u hys]
    refine tendsto_approx_before (Mn := fun (n : ℕ) y => martH v d x₀ (γ / 2) (truncH n) B y p.1)
      (Tn := fun (n : ℕ) y => brkH v d x₀ (γ / 2) (truncH n) B y p.1) (T := clk γ v Y) tendsto_lev (fun x => ?_)
      (fun n => brkH_mono hBc hv.le (contDiff_truncH n) p.1) (continuous_mgf hY) hs p.2.continuous hys hy
    filter_upwards [hbd x] with n hn y hyx
    exact martH_eq hγ hv (hB0 p.1) fun r h0 h1 => hn r h0 (h1.trans (NNReal.coe_le_coe.2 hyx))
  have hsur : ∀ y₁, (u : ℝ) < clk γ v Y y₁ → ∃ ys, clk γ v Y ys = u := fun y₁ h =>
    let ⟨ys, _, h⟩ := surj_clock (continuous_clk hY) clk_zero h.le; ⟨ys, h⟩
  rcases hG with h | ⟨h0, h1, h2⟩
  · obtain ⟨y₁, h₁⟩ := (h.eventually_gt_atTop (u : ℝ)).exists
    obtain ⟨ys, hys⟩ := hsur y₁ h₁
    exact hbefore ys hys
  · have hζ := tendsto_total h2
    rcases lt_or_ge (u : ℝ) (∫ y in Ici 0, speed γ v Y y) with hu | hu
    · obtain ⟨y₁, h₁⟩ := ((tendsto_order.1 hζ).1 _ hu).exists
      obtain ⟨ys, hys⟩ := hsur y₁ h₁
      exact hbefore ys hys
    · obtain ⟨L, hL⟩ := exists_tendsto_mgf (v := v) (d := d) h0 h1
      rw [drv_after hγ hv hY p.2 hζ hL hu]
      refine tendsto_approx_after (Mn := fun (n : ℕ) y => martH v d x₀ (γ / 2) (truncH n) B y p.1)
        (Tn := fun (n : ℕ) y => brkH v d x₀ (γ / 2) (truncH n) B y p.1) (T := clk γ v Y) tendsto_lev ?_ hs hζ hL p.2.continuous hu hy
      obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 h0).2 1 one_pos)
      filter_upwards [hbd N.toNNReal, eventually_ge_atTop 1] with n hn hn1 y
      refine martH_eq hγ hv (hB0 p.1) fun r hr0 _ => ?_
      rcases le_total r N with hr | hr
      · exact hn r hr0 (hr.trans (Real.le_coe_toNNReal N))
      · exact (hN r hr).le.trans (Nat.one_le_cast.2 hn1)

theorem isPreBrownianReal_drv (hγ : 0 < γ) (hv : 0 < v) {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (hBc : ∀ ω, Continuous (B · ω))
    (hBm : ∀ t, Measurable (B t)) (hB0 : ∀ ω, B 0 ω = 0) (hG : ∀ᵐ ω ∂P, Good γ v (driftPath v d x₀ (B · ω))) :
    IsPreBrownianReal (fun u p => drv γ v d (driftPath v d x₀ (B · p.1)) p.2 u) (P.prod wiener) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  refine isPreBrownianReal_of_tendsto (Xs := appr γ v d x₀ B)
    (fun n => isPreBrownianReal_timeChange hB hBc hBm hB0 hv.le (contDiff_truncH n) (hasCompactSupport_truncH n) (lev_pos n)) fun u => ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hG] with p hp
  exact tendsto_drv hγ hv hBc hB0 p hp u

/-! ### Almost every path is good -/

theorem ae_good (hγ : 0 < γ) (hv : 0 < v) (d x₀ : ℝ) :
    ∀ᵐ w : HalfPath ∂wiener, (0 ≤ d → Tendsto (clk γ v (driftPath v d x₀ w)) atTop atTop) ∧
      (d < 0 → Tendsto (uu γ (driftPath v d x₀ w)) atTop (𝓝 0) ∧ IntegrableOn (uu γ (driftPath v d x₀ w)) (Ici 0) ∧
        IntegrableOn (speed γ v (driftPath v d x₀ w)) (Ici 0)) := by
  filter_upwards [ae_tendsto_div, ae_tendsto_integral_exp (γ * Real.sqrt v)] with w h1 h2
  have hY := continuous_driftPath (v := v) (d := d) (x₀ := x₀) w.continuous
  refine ⟨fun hd => ?_, fun hd => ?_⟩
  · set C := γ ^ 2 * v / 4 * Real.exp (γ * x₀)
    have hC : 0 < C := by positivity
    refine tendsto_atTop_mono (fun y => ?_) ((h2.const_mul_atTop hC).comp tendsto_coe_top)
    simp only [Function.comp, clk]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on y.coe_nonneg ((continuous_const.mul (continuous_expPath _ w)).intervalIntegrable _ _)
      ((continuous_speed hY).intervalIntegrable _ _) fun r hr => ?_
    simp only [C, speed]
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have : 0 ≤ γ * (d * r.toNNReal) := by positivity
    simp only [driftPath]; nlinarith
  · obtain ⟨a1, a2⟩ := integrableOn_exp_of_drift hY hd (h1 v d x₀) (half_pos hγ)
    obtain ⟨a3, -⟩ := integrableOn_exp_of_drift hY hd (h1 v d x₀) hγ
    exact ⟨a2, a1, a3.const_mul _⟩

end MoT.S04B1
