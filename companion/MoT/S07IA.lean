import IGBlueprint.Lib.N30_2PatchReplay
import IGBlueprint.Lib.N4_1FieldLimit
import MoT.S07HDef

/-!
# S07I, file A: the physical chart far out is almost linear at the origin (deterministic)

For a generated ray, `Φ_t = Φ_T ∘ g_{t,T}`, and `e^{-T} Φ_T` is a normalized univalent map. On a compact subset of the disk `g_{t,T} → 0`
as `T → ∞`, so all the logarithms of `g_{t,T}` differ from those of `Φ_t` by the constant `T`, up to a small error (`flow_logs`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory IGBlueprint IGBlueprint.Lib
open scoped NNReal Real

namespace MoT.S07I

open QuantumZipper.CA.Koebe (koebeCovConst koebeCovConst_pos koebeDistExp koebeGrowthConst)

theorem pts : points dWin = ball (0 : ℂ) 1 := isOpen_ball.interior_eq

theorem abs_log_le {r ε : ℝ} (h : |r - 1| ≤ ε) (hε : ε ≤ 1 / 2) : |Real.log r| ≤ 2 * ε := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hr : 0 < r := by linarith
  have h3 := Real.log_le_sub_one_of_pos hr
  have h4 := Real.one_sub_inv_le_log_of_pos hr
  have h5 : r⁻¹ ≤ 1 + 2 * ε := by
    rw [inv_le_iff_one_le_mul₀ hr]; nlinarith
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem abs_log_norm_le {v : ℂ} {ε : ℝ} (h : ‖v - 1‖ ≤ ε) (hε : ε ≤ 1 / 2) : |Real.log ‖v‖| ≤ 2 * ε := by
  refine abs_log_le ((?_ : _ ≤ ‖v - 1‖).trans h) hε
  simpa using abs_norm_sub_norm_le v 1

/-- **Normalized univalent maps near the origin**, with one radius `δ` for all of them. -/
theorem near_origin {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ δ < 1 ∧ ∀ (F : ℂ → ℂ) (c : ℝ), 0 < c →
    DifferentiableOn ℂ F (ball 0 1) → InjOn F (ball 0 1) → F 0 = 0 → deriv F 0 = (c : ℂ) →
    (∀ x, ‖x‖ < δ → |Real.log ‖deriv F x‖ - Real.log c| ≤ ε) ∧
    (∀ x y, ‖x‖ < δ → ‖y‖ < δ → x ≠ y → |Real.log ‖F x - F y‖ - Real.log ‖x - y‖ - Real.log c| ≤ ε) ∧
    (∀ x, ‖x‖ < δ → ‖F x - c * x‖ ≤ ε * (c * ‖x‖)) ∧
    ∀ x ∈ ball (0 : ℂ) 1, ‖F x‖ < koebeCovConst * δ * c → ‖x‖ < δ := by
  set M : ℝ := 16 * koebeDistExp * koebeGrowthConst with hM
  have hM0 : 0 ≤ M := mul_nonneg (mul_nonneg (by norm_num) QuantumZipper.CA.Koebe.koebeDistExp_pos.le)
    QuantumZipper.CA.Koebe.koebeGrowthConst_pos.le
  set η : ℝ := min (ε / 2) (1 / 2)
  have hη : 0 < η := lt_min (by linarith) (by norm_num)
  have hη1 : 2 * η ≤ ε := by have := min_le_left (ε / 2) (1 / 2 : ℝ); simp only [η]; linarith
  have hη2 : η ≤ 1 / 2 := min_le_right _ _
  set δ : ℝ := min (min ε (1 / 4)) (η / (M + 1))
  have hδ : 0 < δ := lt_min (lt_min hε (by norm_num)) (by positivity)
  have hδ4 : δ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hδM : M * δ ≤ η := by
    have h1 : δ * (M + 1) ≤ η := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith
  refine ⟨δ, hδ, (min_le_left _ _).trans (min_le_left _ _), by linarith, fun F c hc hd hi h0 h1 => ?_⟩
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  let f : ℂ → ℂ := fun z => (c : ℂ)⁻¹ * F z
  have hfd : DifferentiableOn ℂ f (ball 0 1) := hd.const_mul _
  have hfi : InjOn f (ball 0 1) := fun x hx y hy h => hi hx hy (mul_left_cancel₀ (inv_ne_zero hc') h)
  have hball : ball (0 : ℂ) δ ⊆ ball 0 1 := ball_subset_ball (by linarith)
  have hder : ∀ x ∈ ball (0 : ℂ) 1, deriv f x = (c : ℂ)⁻¹ * deriv F x := fun x hx =>
    deriv_const_mul _ (hd.differentiableAt (isOpen_ball.mem_nhds hx))
  have hf1 : deriv f 0 = 1 := by rw [hder 0 (mem_ball_self one_pos), h1, inv_mul_cancel₀ hc']
  have hb : ∀ x, ‖x‖ < δ → ‖deriv f x - 1‖ ≤ η := fun x hx => by
    have h2 : ‖deriv f x - 1‖ ≤ M * ‖x‖ / 1 :=
      SupercriticalConformalCovariance.Univalent.normalized_deriv_bound one_pos hfd hfi hf1 (by linarith)
    rw [div_one] at h2
    exact h2.trans ((mul_le_mul_of_nonneg_left hx.le hM0).trans hδM)
  have hnc : ‖(c : ℂ)⁻¹‖ = c⁻¹ := by rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hc.le]
  have hmv : ∀ x y, ‖x‖ < δ → ‖y‖ < δ → ‖f x - f y - (x - y)‖ ≤ η * ‖x - y‖ := fun x y hx hy => by
    have hda : ∀ z ∈ ball (0 : ℂ) δ, DifferentiableAt ℂ f z := fun z hz => hfd.differentiableAt (isOpen_ball.mem_nhds (hball hz))
    have h2 := (convex_ball (0 : ℂ) δ).norm_image_sub_le_of_norm_deriv_le (f := fun z => f z - z) (C := η)
      (fun z hz => (hda z hz).sub differentiableAt_id)
      (fun z hz => by
        rw [show deriv (fun z => f z - z) z = deriv f z - 1 from
          ((hda z hz).hasDerivAt.sub (hasDerivAt_id z)).deriv]
        exact hb z (by simpa using hz)) (by simpa using hy : y ∈ ball (0 : ℂ) δ) (by simpa using hx : x ∈ ball (0 : ℂ) δ)
    rwa [show f x - x - (f y - y) = f x - f y - (x - y) by ring] at h2
  refine ⟨fun x hx => ?_, fun x y hx hy hxy => ?_, fun x hx => ?_, fun x hx h => ?_⟩
  · have hxb : x ∈ ball (0 : ℂ) 1 := hball (by simpa using hx)
    have h2 := abs_log_norm_le (hb x hx) hη2
    have h3 : ‖deriv F x‖ ≠ 0 := norm_ne_zero_iff.2 (QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hd hi hxb)
    rw [hder x hxb, norm_mul, hnc, Real.log_mul (inv_ne_zero hc.ne') h3, Real.log_inv] at h2
    rw [show Real.log ‖deriv F x‖ - Real.log c = -Real.log c + Real.log ‖deriv F x‖ by ring]
    exact h2.trans hη1
  · have hxb : x ∈ ball (0 : ℂ) δ := by simpa using hx
    have hyb : y ∈ ball (0 : ℂ) δ := by simpa using hy
    have hsub : x - y ≠ 0 := sub_ne_zero.2 hxy
    have hFs : F x - F y ≠ 0 := sub_ne_zero.2 fun h => hxy (hi (hball hxb) (hball hyb) h)
    have h3 : ‖(f x - f y) / (x - y) - 1‖ ≤ η := by
      rw [div_sub_one hsub, norm_div, div_le_iff₀ (norm_pos_iff.2 hsub)]
      exact hmv x y hx hy
    have h4 := abs_log_norm_le h3 hη2
    rw [show (f x - f y) / (x - y) = (c : ℂ)⁻¹ * (F x - F y) / (x - y) by simp only [f]; ring, norm_div, norm_mul, hnc,
      Real.log_div (mul_ne_zero (inv_ne_zero hc.ne') (norm_ne_zero_iff.2 hFs)) (norm_ne_zero_iff.2 hsub),
      Real.log_mul (inv_ne_zero hc.ne') (norm_ne_zero_iff.2 hFs), Real.log_inv] at h4
    rw [show Real.log ‖F x - F y‖ - Real.log ‖x - y‖ - Real.log c = -Real.log c + Real.log ‖F x - F y‖ - Real.log ‖x - y‖ by ring]
    exact h4.trans hη1
  · have h2 := hmv x 0 hx (by rw [norm_zero]; exact hδ)
    have h3 : F x - c * x = c * (f x - f 0 - (x - 0)) := by simp only [f, h0]; field_simp; ring
    rw [h3, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
    rw [sub_zero x] at h2 ⊢
    have h4 : η * ‖x‖ ≤ ε * ‖x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    calc c * ‖f x - f 0 - x‖ ≤ c * (ε * ‖x‖) := mul_le_mul_of_nonneg_left (h2.trans h4) hc.le
      _ = _ := by ring
  · have h2 := QuantumZipper.CA.Koebe.ball_subset_image_koebe (hd.mono hball) (hi.mono hball)
    rw [h0, h1, Complex.norm_real, Real.norm_of_nonneg hc.le] at h2
    obtain ⟨y, hy, hyx⟩ := h2 (by simpa using h : F x ∈ ball (0 : ℂ) (koebeCovConst * δ * c))
    rw [← hi (hball hy) hx hyx]
    simpa using hy

/-! ## The charts of a generated ray -/

section Ray

variable {a : PlaneRay} (ha : a.generated)
include ha

theorem chart_diff (t : ℝ) : DifferentiableOn ℂ (Anc7.rayChart a t) (ball 0 1) :=
  N24_5Ray.differentiableOn_recip (N24_5Ray.atTip_of_generated ha (-t)).1 (N24_5Ray.zero_mem_trace a _)

theorem chart_inj (t : ℝ) : InjOn (Anc7.rayChart a t) (ball 0 1) :=
  N24_5Ray.injOn_recip (N24_5Ray.atTip_of_generated ha (-t)).1 (N24_5Ray.zero_mem_trace a _)

theorem chart_zero (t : ℝ) : Anc7.rayChart a t 0 = 0 :=
  N24_5Ray.recip_zero (N24_5Ray.atTip_of_generated ha (-t)).1

theorem chart_deriv (t : ℝ) : deriv (Anc7.rayChart a t) 0 = (Real.exp t : ℂ) := by
  have h := (N24_5Ray.atTip_of_generated ha (-t)).1.2.2
  rwa [neg_neg] at h

theorem conf_chart (t : ℝ) : Conf (Anc7.rayChart a t) dWin ⊤ := by
  refine ⟨?_, ?_, mapsTo_univ _ _⟩ <;> rw [pts]
  exacts [chart_diff ha t, chart_inj ha t]

theorem step_at {t T : ℝ} (h : t ≤ T) : a.step (-T) (T - t).toNNReal := by
  have e : ((T - t).toNNReal : ℝ) = T - t := Real.coe_toNNReal _ (by linarith)
  exact ((ha (-t)).2.2.2 (-T) (by linarith)).2.2.2 _ (by rw [e]; linarith)

theorem conf_flow {t T : ℝ} (h : t ≤ T) : Conf (S07H.revFlow a t T) dWin dWin := by
  obtain ⟨⟨-, h1, h2, -, -, h3⟩, -⟩ := step_at ha h
  refine ⟨?_, ?_, ?_⟩ <;> rw [pts]
  · exact h1
  · exact h2.injOn
  · intro z hz
    have h4 := h2.mapsTo hz
    rw [h3] at h4
    exact (connectedComponentIn_subset _ _ h4).1

/-- `Φ_t = Φ_T ∘ g_{t,T}`. -/
theorem chart_flow {t T : ℝ} (h : t ≤ T) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Anc7.rayChart a T (S07H.revFlow a t T z) = Anc7.rayChart a t z := by
  have h1 := (step_at ha h).2.2 z (subset_closure hz)
  have e : -T + ((T - t).toNNReal : ℝ) = -t := by rw [Real.coe_toNNReal _ (by linarith)]; ring
  rw [e] at h1
  show value (invert (a.inv (-T) (pt _))) = value (invert (a.inv (-t) (pt z)))
  rw [h1]; rfl

theorem flow_zero {t T : ℝ} (h : t ≤ T) : S07H.revFlow a t T 0 = 0 := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hm := (conf_flow ha h).maps
  rw [pts] at hm
  refine chart_inj ha T (hm h0) h0 ?_
  rw [chart_flow ha h h0, chart_zero ha, chart_zero ha]

/-- **The logarithms of the flow for large times**, uniformly on a compact subset of the disk. -/
theorem flow_logs (t : ℝ) {K : Set ℂ} (hK : IsCompact K) (hKD : K ⊆ ball 0 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, t ≤ T ∧ (∀ z ∈ K, ‖S07H.revFlow a t T z‖ ≤ ε ∧
      |Real.log ‖deriv (S07H.revFlow a t T) z‖ - Real.log ‖deriv (Anc7.rayChart a t) z‖ + T| ≤ ε ∧
      (z ≠ 0 → |Real.log ‖S07H.revFlow a t T z‖ - Real.log ‖Anc7.rayChart a t z‖ + T| ≤ ε)) ∧
      ∀ z ∈ K, ∀ z' ∈ K, z ≠ z' → |Real.log ‖S07H.revFlow a t T z - S07H.revFlow a t T z'‖ -
        Real.log ‖Anc7.rayChart a t z - Anc7.rayChart a t z'‖ + T| ≤ ε := by
  obtain ⟨δ, hδ, hδε, hδ1, hF⟩ := near_origin hε
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn ((chart_diff ha t).continuousOn.mono hKD)
  have hlim : Tendsto (fun T => koebeCovConst * δ * Real.exp T) atTop atTop :=
    Real.tendsto_exp_atTop.const_mul_atTop (mul_pos koebeCovConst_pos hδ)
  filter_upwards [eventually_ge_atTop t, hlim.eventually_gt_atTop R] with T hT hRT
  obtain ⟨h1, h2, -, h3⟩ := hF _ _ (Real.exp_pos T) (chart_diff ha T) (chart_inj ha T) (chart_zero ha T) (chart_deriv ha T)
  have hG := conf_flow ha hT
  have hm := hG.maps
  have hGd := hG.diff
  have hGi := hG.inj
  rw [pts] at hm hGd hGi
  have hs : ∀ z ∈ K, ‖S07H.revFlow a t T z‖ < δ := fun z hz =>
    h3 _ (hm (hKD hz)) (by rw [chart_flow ha hT (hKD hz)]; exact (hR z hz).trans_lt hRT)
  have hz0 : ‖S07H.revFlow a t T 0‖ < δ := by rw [flow_zero ha hT, norm_zero]; exact hδ
  have hpair : ∀ z z', z ∈ ball (0 : ℂ) 1 → z' ∈ ball (0 : ℂ) 1 → ‖S07H.revFlow a t T z‖ < δ → ‖S07H.revFlow a t T z'‖ < δ → z ≠ z' →
      |Real.log ‖S07H.revFlow a t T z - S07H.revFlow a t T z'‖ -
        Real.log ‖Anc7.rayChart a t z - Anc7.rayChart a t z'‖ + T| ≤ ε := fun z z' hz hz' hd hd' hne => by
    have h4 := h2 _ _ hd hd' fun h => hne (hGi hz hz' h)
    rw [chart_flow ha hT hz, chart_flow ha hT hz', Real.log_exp, ← abs_neg] at h4
    convert h4 using 2; ring
  refine ⟨hT, fun z hz => ⟨(hs z hz).le.trans hδε, ?_, fun hne => ?_⟩, fun z hz z' hz' hne =>
    hpair z z' (hKD hz) (hKD hz') (hs z hz) (hs z' hz') hne⟩
  · have hzD := hKD hz
    have h4 := h1 _ (hs z hz)
    have hd1 : DifferentiableAt ℂ (Anc7.rayChart a T) (S07H.revFlow a t T z) :=
      (chart_diff ha T).differentiableAt (isOpen_ball.mem_nhds (hm hzD))
    have hd2 : DifferentiableAt ℂ (S07H.revFlow a t T) z := hGd.differentiableAt (isOpen_ball.mem_nhds hzD)
    have h5 : deriv (Anc7.rayChart a t) z = deriv (Anc7.rayChart a T) (S07H.revFlow a t T z) * deriv (S07H.revFlow a t T) z := by
      rw [← (hd1.hasDerivAt.comp z hd2.hasDerivAt).deriv]
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [isOpen_ball.mem_nhds hzD] with y hy using (chart_flow ha hT hy).symm
    have n1 : ‖deriv (Anc7.rayChart a T) (S07H.revFlow a t T z)‖ ≠ 0 :=
      norm_ne_zero_iff.2 (QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball (chart_diff ha T) (chart_inj ha T) (hm hzD))
    have n2 : ‖deriv (S07H.revFlow a t T) z‖ ≠ 0 :=
      norm_ne_zero_iff.2 (QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hGd hGi hzD)
    rw [Real.log_exp, ← abs_neg] at h4
    rw [h5, norm_mul, Real.log_mul n1 n2]
    convert h4 using 2; ring
  · have h4 := hpair z 0 (hKD hz) (mem_ball_self one_pos) (hs z hz) hz0 hne
    rwa [flow_zero ha hT, chart_zero ha, sub_zero, sub_zero] at h4

/-- `e^T g_{t,T}(z) → Φ_t(z)`. -/
theorem flow_tendsto (t : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Tendsto (fun T : ℝ => (Real.exp T : ℂ) * S07H.revFlow a t T z) atTop (𝓝 (Anc7.rayChart a t z)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set p := ‖Anc7.rayChart a t z‖
  have hp : 0 ≤ p := norm_nonneg _
  set e : ℝ := min (1 / 2) (ε / (2 * p + 1) / 2)
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have he1 : e ≤ 1 / 2 := min_le_left _ _
  have he2 : 2 * p * e < ε := by
    have h1 : e * 2 * (2 * p + 1) ≤ ε := by
      have : e ≤ ε / (2 * p + 1) / 2 := min_le_right _ _
      rwa [le_div_iff₀ two_pos, le_div_iff₀ (by positivity)] at this
    nlinarith
  obtain ⟨δ, hδ, -, -, hF⟩ := near_origin he
  have hlim : Tendsto (fun T => koebeCovConst * δ * Real.exp T) atTop atTop :=
    Real.tendsto_exp_atTop.const_mul_atTop (mul_pos koebeCovConst_pos hδ)
  filter_upwards [eventually_ge_atTop t, hlim.eventually_gt_atTop p] with T hT hpT
  obtain ⟨-, -, h2, h3⟩ := hF _ _ (Real.exp_pos T) (chart_diff ha T) (chart_inj ha T) (chart_zero ha T) (chart_deriv ha T)
  have hm := (conf_flow ha hT).maps
  rw [pts] at hm
  have h4 := h2 _ (h3 _ (hm hz) (by rw [chart_flow ha hT hz]; exact hpT))
  rw [chart_flow ha hT hz] at h4
  set y := Real.exp T * ‖S07H.revFlow a t T z‖
  have h5 : y ≤ p + e * y := by
    have h6 := norm_sub_norm_le ((Real.exp T : ℂ) * S07H.revFlow a t T z) (Anc7.rayChart a t z)
    rw [norm_sub_rev, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos T).le] at h6
    linarith
  have hy : 0 ≤ y := by positivity
  rw [dist_eq_norm, norm_sub_rev]
  nlinarith

end Ray

end MoT.S07I
