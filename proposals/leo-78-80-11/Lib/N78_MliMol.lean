import IGBlueprint.Lib.N78_MliVar
import IGBlueprint.Lib.N25_2Bump
import LQGMetric.Field.MarkovWeyl3

/-!
# Node 78.1, limit step: a distribution as a limit of smooth functions

`ft n y` is the round bump of radius `(2n+2)⁻¹` at `y`, cut off near the boundary of `H`. For a fixed distribution `T` on `H` the
functions `y ↦ T (ft n y)` are continuous and tend to `T` tested against every test (`ft_lim`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set Function TopologicalSpace
open Metric (closedBall mem_closedBall_self mem_closedBall)
open LQGMetric LQGMetric.MarkovWeyl3 LQGMetric.MarkovWeyl2 LQGMetric.MarkovWeyl
open IGBlueprint.Lib.N29_7.Growth (bump tsupport_bump bump_apply bump_nonneg bump_zero_of integral_bump)
open scoped Distributions

namespace IGBlueprint.Lib.N78_Mli

open IGBlueprint

/-- The radii. -/
def es (n : ℕ) : ℝ := 1 / (2 * ((n : ℝ) + 1))

theorem es_pos (n : ℕ) : 0 < es n := by unfold es; positivity

theorem es_le (n : ℕ) : es n ≤ 1 := by
  unfold es; rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith

/-- The cut near the boundary of `H`. -/
def cf (n : ℕ) (y : ℂ) : ℝ := min 1 (max 0 (((n : ℝ) + 1) * y.im - 1)) * min 1 (max 0 ((n : ℝ) + 1 - ‖y‖))

theorem cf_cont (n : ℕ) : Continuous (cf n) := by unfold cf; fun_prop

theorem cf_mem (n : ℕ) (y : ℂ) : cf n y ∈ Icc (0 : ℝ) 1 := by
  have h : ∀ x : ℝ, min 1 (max 0 x) ∈ Icc (0 : ℝ) 1 := fun x => ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  exact ⟨mul_nonneg (h _).1 (h _).1, (mul_le_mul (h _).2 (h _).2 (h _).1 zero_le_one).trans (one_mul 1).le⟩

/-- The supports. -/
def KK (n : ℕ) : Compacts ℂ := ⟨closedBall 0 ((n : ℝ) + 2) ∩ {z | es n ≤ z.im},
  (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)⟩

theorem KK_sub (n : ℕ) : (KK n : Set ℂ) ⊆ H := fun _ hz => (es_pos n).trans_le hz.2

theorem cf_ball {n : ℕ} {y : ℂ} (h : cf n y ≠ 0) : closedBall y (es n) ⊆ KK n := by
  have h1 : 1 < ((n : ℝ) + 1) * y.im := by
    by_contra h0; push Not at h0
    exact h (by rw [cf, max_eq_left (by linarith), min_eq_right zero_le_one, zero_mul])
  have h2 : ‖y‖ < (n : ℝ) + 1 := by
    by_contra h0; push Not at h0
    exact h (by rw [cf, max_eq_left (a := (0 : ℝ)) (b := (n : ℝ) + 1 - ‖y‖) (by linarith), min_eq_right zero_le_one, mul_zero])
  intro x hx
  rw [mem_closedBall, dist_eq_norm] at hx
  have h3 := es_le n
  have h4 := (Complex.abs_im_le_norm (x - y)).trans hx
  have h5 : 2 * es n ≤ y.im := by
    have h6 : 2 * es n = 1 / ((n : ℝ) + 1) := by unfold es; field_simp
    rw [h6, div_le_iff₀ (by positivity)]; linarith
  refine ⟨?_, ?_⟩
  · rw [mem_closedBall_zero_iff]
    have := norm_le_norm_add_norm_sub' x y
    linarith
  · have := (abs_le.1 h4).1
    rw [Complex.sub_im] at this
    show es n ≤ x.im
    linarith

theorem bump_tr {ε : ℝ} (hε : 0 < ε) (y x : ℂ) : bump ε y x = bump ε 0 (x - y) := by
  rw [bump_apply hε, bump_apply hε, sub_zero]

theorem fa_contDiff (n : ℕ) (y : ℂ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x => cf n y * bump (es n) 0 (x - y) :=
  contDiff_const.mul ((bump (es n) 0).contDiff.comp (contDiff_id.sub contDiff_const))

theorem fa_zero (n : ℕ) (y : ℂ) : ∀ x ∉ (KK n : Set ℂ), cf n y * bump (es n) 0 (x - y) = 0 := fun x hx => by
  by_cases h : cf n y = 0
  · rw [h, zero_mul]
  · rw [bump_zero_of (es_pos n) (y := 0), mul_zero]
    rw [sub_zero]
    by_contra h1; push Not at h1
    exact hx (cf_ball h (by rw [mem_closedBall, dist_eq_norm]; exact h1.le))

/-- The cut bump as a test. -/
def ft (n : ℕ) (y : ℂ) : HTest :=
  TestFunction.ofSupportedInCLM ℝ (KK_sub n) (testFamK (KK n) (fun y x => cf n y * bump (es n) 0 (x - y)) (fa_contDiff n) (fa_zero n) y)

theorem ft_apply (n : ℕ) (y x : ℂ) : ft n y x = cf n y * bump (es n) 0 (x - y) := rfl

theorem ft_cont (n : ℕ) : Continuous (ft n) := by
  have hD : ∀ i : ℕ, Continuous fun p : ℂ × ℂ => iteratedFDeriv ℝ i (fun x => cf n p.1 * bump (es n) 0 (x - p.1)) p.2 := by
    intro i
    have e : (fun p : ℂ × ℂ => iteratedFDeriv ℝ i (fun x => cf n p.1 * bump (es n) 0 (x - p.1)) p.2)
        = fun p => cf n p.1 • iteratedFDeriv ℝ i (bump (es n) 0) (p.2 - p.1) := by
      funext p
      have h1 : (fun x => cf n p.1 * bump (es n) 0 (x - p.1)) = fun x => cf n p.1 • (fun x => bump (es n) 0 (x - p.1)) x := rfl
      rw [h1, iteratedFDeriv_const_smul_apply' (f := fun x => bump (es n) 0 (x - p.1))
        (((bump (es n) 0).contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt.of_le (by exact_mod_cast le_top)), iteratedFDeriv_comp_sub]
    rw [e]
    exact ((cf_cont n).comp continuous_fst).smul (((bump (es n) 0).contDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
      (continuous_snd.sub continuous_fst))
  exact (TestFunction.ofSupportedInCLM ℝ (KK_sub n)).continuous.comp (continuous_testFamK _ _ (fa_contDiff n) (fa_zero n) hD)

theorem ft_meas (n : ℕ) {X : Type} [MeasurableSpace X] {D : X → HField} (hD : Measurable D) : Measurable fun p : X × ℂ => D p.1 (ft n p.2) := by
  have := measurable_uncurry_of_continuous_of_measurable (u := fun (y : ℂ) (x : X) => D x (ft n y))
    (fun x => (map_continuous (D x)).comp (ft_cont n)) (fun y => (measurable_distOn_apply _).comp hD)
  exact this.comp measurable_swap

theorem ft_smul {n : ℕ} {y : ℂ} (h : cf n y ≠ 0) : ft n y = cf n y • bt (es n) y (es_pos n) ((cf_ball h).trans (KK_sub n)) :=
  TestFunction.ext fun x => by
    rw [ft_apply, ← bump_tr (es_pos n)]; rfl

theorem ft_zero {n : ℕ} {y : ℂ} (h : cf n y = 0) : ft n y = 0 := TestFunction.ext fun x => by rw [ft_apply, h, zero_mul]; rfl

/-- **Smoothing.** -/
theorem ft_lim (T : HField) (φ : HTest) : Tendsto (fun n => ∫ y, φ y * T (ft n y)) atTop (𝓝 (T φ)) := by
  have V : IsOpen H := QuantumZipper.isOpen_H
  set Kφ := tsupport (φ : ℂ → ℝ) with hKφ
  have hKc : IsCompact Kφ := φ.hasCompactSupport
  obtain ⟨δ, hδ, hδV⟩ := hKc.exists_cthickening_subset_open V φ.tsupport_subset
  let K' : Compacts ℂ := ⟨Metric.cthickening δ Kφ, hKc.cthickening⟩
  have hK'V : (K' : Set ℂ) ⊆ hWin := hδV
  obtain ⟨R, hR0⟩ := hKc.isBounded.subset_closedBall 0
  have hR : ∀ y, R < ‖y‖ → φ y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport fun h => by
    have := hR0 h; rw [mem_closedBall, dist_zero_right] at this; linarith
  have hφs : ∀ y, φ y ≠ 0 → y ∈ Kφ := fun y hy => subset_tsupport _ hy
  let L : 𝓓^{⊤}_{K'}(ℂ, ℝ) →L[ℝ] ℝ := T.comp (TestFunction.ofSupportedInCLM ℝ hK'V)
  have hqK : ∀ t : ℂ, closedBall (projB 0 δ t) R ⊆ (ballK0 (R + δ) : Set ℂ) := fun t =>
    Metric.closedBall_subset_closedBall' (by
      have := norm_projB_sub_le hδ 0 t; rw [sub_zero] at this; rw [dist_zero_right]; linarith)
  have hGs : ∀ t, Function.support (fun x => φ (x - projB 0 δ t)) ⊆ (K' : Set ℂ) :=
    fun t x hx => Metric.mem_cthickening_of_dist_le x (x - projB 0 δ t) δ Kφ (hφs _ hx) (by
      rw [dist_eq_norm, sub_sub_cancel]
      simpa using norm_projB_sub_le hδ 0 t)
  let G : ℂ → 𝓓^{⊤}_{K'}(ℂ, ℝ) := fun t => ContDiffMapSupportedIn.of_support_subset
    (φ.contDiff.comp (contDiff_id.sub contDiff_const)) (hGs t)
  have hGc : Continuous G := continuous_of_congr
    (continuous_transFam φ.contDiff hR hqK (continuous_projB 0 δ)) fun t x => rfl
  let c : ℂ → ℝ := fun t => L (G t)
  have hc : Continuous c := L.continuous.comp hGc
  have hc0 : c 0 = T φ := by
    show T (TestFunction.ofSupportedIn hK'V (G 0)) = T φ
    congr 1
    refine TestFunction.ext fun x => ?_
    show φ (x - projB 0 δ 0) = φ x
    rw [projB_eq hδ (by simpa using hδ.le), sub_zero]
  have key : ∀ n, es n ≤ δ → (∀ y ∈ Kφ, cf n y = 1) → ∫ y, φ y * T (ft n y) = ∫ t, bump (es n) 0 t * c t := by
    intro n hεδ hcf
    have hε := es_pos n
    have bz : ∀ x : ℂ, es n < ‖x‖ → bump (es n) 0 x = 0 := fun x hx => bump_zero_of hε (by rw [sub_zero]; exact hx.le)
    obtain ⟨FA, hFA, IA, hIA, hLA⟩ := exists_conv_pairing_on (K' := K') (bump (es n) 0).contDiff
      (S := es n) bz hR φ.continuous (fun y x hyx => by
        have h1 := hφs y (left_ne_zero_of_mul hyx)
        have h2 : ‖x - y‖ ≤ es n := not_lt.1 fun h => right_ne_zero_of_mul hyx (bz _ h)
        exact Metric.mem_cthickening_of_dist_le x y δ Kφ h1 (by rw [dist_eq_norm]; linarith))
    obtain ⟨FB, hFB, IB, hIB, hLB⟩ := exists_conv_pairing_on (K' := K') φ.contDiff
      (R := es n) hR bz (bump (es n) 0).continuous (fun t x htx => by
        have h1 : ‖t‖ ≤ es n := not_lt.1 fun h => left_ne_zero_of_mul htx (bz _ h)
        have h2 := hφs _ (right_ne_zero_of_mul htx)
        exact Metric.mem_cthickening_of_dist_le x (x - t) δ Kφ h2 (by rw [dist_eq_norm, sub_sub_cancel]; linarith))
    have hIAB : IA = IB := ContDiffMapSupportedIn.ext fun x => by
      rw [hIA, hIB]
      have := integral_sub_left_eq_self (fun t => bump (es n) 0 t * φ (x - t)) (volume : Measure ℂ) x
      simp only [sub_sub_cancel] at this
      rw [← this]
      exact integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
    have hA : ∀ y, L (FA y) = φ y * T (ft n y) := by
      intro y
      by_cases hy : φ y = 0
      · have : FA y = 0 := ContDiffMapSupportedIn.ext fun x => by rw [hFA, hy, zero_mul]; rfl
        rw [this, map_zero, hy, zero_mul]
      · rw [← smul_eq_mul, ← map_smul]
        show T (TestFunction.ofSupportedIn hK'V (FA y)) = _
        congr 1
        refine TestFunction.ext fun x => ?_
        show FA y x = φ y * ft n y x
        rw [hFA, ft_apply, hcf y (hφs y hy), one_mul]
    have hB : ∀ t, L (FB t) = bump (es n) 0 t * c t := by
      intro t
      by_cases ht : ‖t‖ ≤ es n
      · have hp : projB 0 δ t = t := projB_eq hδ (by rw [sub_zero]; linarith)
        have : FB t = bump (es n) 0 t • G t := ContDiffMapSupportedIn.ext fun x => by
          rw [hFB]
          show _ = bump (es n) 0 t * φ (x - projB 0 δ t)
          rw [hp]
        rw [this, map_smul, smul_eq_mul]
      · have h0 := bz t (not_le.1 ht)
        have : FB t = 0 := ContDiffMapSupportedIn.ext fun x => by rw [hFB, h0, zero_mul]; rfl
        rw [this, map_zero, h0, zero_mul]
    calc ∫ y, φ y * T (ft n y) = ∫ y, L (FA y) := integral_congr_ae (Eventually.of_forall fun y => (hA y).symm)
      _ = L IB := by rw [← hLA, hIAB]
      _ = ∫ t, bump (es n) 0 t * c t := by rw [hLB]; exact integral_congr_ae (Eventually.of_forall hB)
  rw [← hc0]
  refine Metric.tendsto_atTop.2 fun η hη => ?_
  obtain ⟨ε₀, hε₀, hcε⟩ := Metric.continuous_iff.mp hc 0 (η / 2) (half_pos hη)
  have he : Tendsto es atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2)
    rw [mul_zero] at h1
    refine h1.congr fun n => ?_
    unfold es; field_simp
  have hK1 : ∀ᶠ n : ℕ in atTop, ∀ y ∈ Kφ, cf n y = 1 := by
    obtain ⟨a, ha, haK⟩ : ∃ a : ℝ, 0 < a ∧ ∀ y ∈ Kφ, a ≤ y.im := by
      rcases Kφ.eq_empty_or_nonempty with h0 | hne
      · exact ⟨1, one_pos, fun y hy => by rw [h0] at hy; exact hy.elim⟩
      · obtain ⟨y₀, hy₀, hmin⟩ := hKc.exists_isMinOn hne Complex.continuous_im.continuousOn
        exact ⟨y₀.im, φ.tsupport_subset hy₀, fun y hy => hmin hy⟩
    have t1 : ∀ᶠ n : ℕ in atTop, R ≤ (n : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop R
    have t2 : ∀ᶠ n : ℕ in atTop, 2 / a ≤ (n : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
    filter_upwards [t1, t2] with n h1 h2 y hy
    have h3 : ‖y‖ ≤ R := by have := hR0 hy; rwa [mem_closedBall, dist_zero_right] at this
    rw [div_le_iff₀ ha] at h2
    have h4 := haK y hy
    have h5 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [cf, min_eq_left (le_max_of_le_right (by nlinarith)), min_eq_left (le_max_of_le_right (by linarith)), one_mul]
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((he.eventually (Iio_mem_nhds (lt_min hδ hε₀))).and hK1)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := hN n hn
  have hε := es_pos n
  have hεδ : es n ≤ δ := (lt_of_lt_of_le h1 (min_le_left _ _)).le
  have hεle : es n < ε₀ := lt_of_lt_of_le h1 (min_le_right _ _)
  have bz : ∀ x : ℂ, es n < ‖x‖ → bump (es n) 0 x = 0 := fun x hx => bump_zero_of hε (by rw [sub_zero]; exact hx.le)
  rw [key n hεδ h2]
  have hiρ : Integrable (bump (es n) 0) := integrable_of_vanish (bump (es n) 0).continuous (r := es n) bz
  have hint : Integrable fun t => bump (es n) 0 t * c t :=
    integrable_of_vanish ((bump (es n) 0).continuous.mul hc) (r := es n) fun t ht => by rw [bz t ht, zero_mul]
  have e : (∫ t, bump (es n) 0 t * c t) - c 0 = ∫ t, bump (es n) 0 t * (c t - c 0) := by
    simp_rw [mul_sub]
    rw [integral_sub hint (hiρ.mul_const _), integral_mul_const, integral_bump hε, one_mul]
  rw [dist_eq_norm, e]
  calc ‖∫ t, bump (es n) 0 t * (c t - c 0)‖ ≤ ∫ t, bump (es n) 0 t * (η / 2) := by
        refine norm_integral_le_of_norm_le (hiρ.mul_const _) (Eventually.of_forall fun t => ?_)
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (bump_nonneg hε 0 t)]
        by_cases ht : ‖t‖ ≤ es n
        · refine mul_le_mul_of_nonneg_left ?_ (bump_nonneg hε 0 t)
          have := hcε t (by rw [dist_zero_right]; linarith)
          rw [Real.norm_eq_abs, ← Real.dist_eq]; exact this.le
        · rw [bz t (not_le.1 ht), zero_mul, zero_mul]
    _ = η / 2 := by rw [integral_mul_const, integral_bump hε, one_mul]
    _ < η := half_lt_self hη

end IGBlueprint.Lib.N78_Mli
