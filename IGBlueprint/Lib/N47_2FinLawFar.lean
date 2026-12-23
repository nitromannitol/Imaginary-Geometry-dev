import IGBlueprint.Lib.N47_2FinLawSec
import Mathlib.Analysis.Complex.Schwarz

/-!
# Node 47.2, step `LawStep`: the secants of the map of a hull, and of a map which is one after a change near a point

`far_turn`: for a conformal map near the identity at infinity (`Far`) which tends at a real point to `W t` and has no value on the path before.
`match_turn`: for a conformal map which is such a map after a change of the variable near the point, with matching lifts.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N47_2FinLaw

open IGBlueprint

/-- A conformal map of the half-plane near the identity at infinity, with a lift of its derivative which vanishes there. -/
structure Far (G : ℂ → ℂ) (l : ℂ → ℝ) : Prop where
  hol : DifferentiableOn ℂ G H
  inj : InjOn G H
  up : MapsTo G H H
  lift : Lift H G l
  near : ∃ C : ℝ, ∀ z ∈ H, ‖G z - z‖ ≤ C
  top : Tendsto (fun R : ℝ => l (R * Complex.I)) atTop (𝓝 0)

variable {G : ℂ → ℂ} {l : ℂ → ℝ} {S : ℂ × ℂ → ℝ} {W : ℝ → ℂ} {t : ℝ}

theorem im_mulI (R : ℝ) : ((R : ℂ) * Complex.I).im = R := by simp

theorem mem_mulI {R : ℝ} (hR : 0 < R) : (R : ℂ) * Complex.I ∈ H := by
  show 0 < ((R : ℂ) * Complex.I).im
  rw [im_mulI]; exact hR

/-- The secants to a high point are near one. -/
theorem Far.secant (h : Far G l) : ∀ᶠ R : ℝ in atTop, ∀ z ∈ H, 0 < (dslope G z (R * Complex.I)).re := by
  obtain ⟨C, hC⟩ := h.near
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC _ (mem_mulI one_pos))
  filter_upwards [eventually_gt_atTop (2 * C + 1)] with R hR z hz
  have hR0 : 0 < R := by linarith
  set w : ℂ := R * Complex.I with hw
  have hwH : w ∈ H := mem_mulI hR0
  let e : ℂ → ℂ := fun z => G z - z
  have hball : ball w R ⊆ H := fun v hv => by
    have h1 : |(v - w).im| < R := (Complex.abs_im_le_norm _).trans_lt (by simpa [dist_eq_norm] using hv)
    rw [Complex.sub_im, hw, im_mulI, abs_lt] at h1
    show 0 < v.im
    linarith [h1.1]
  have he : DifferentiableOn ℂ e (ball w R) := (h.hol.mono hball).sub differentiableOn_id
  have hb : ‖dslope e w z‖ < 1 := by
    by_cases hzb : z ∈ ball w R
    · have h1 := Complex.norm_dslope_le_div_of_mapsTo_ball (R₂ := 2 * C + 1) he (fun v hv => by
        rw [mem_closedBall, dist_eq_norm]
        calc ‖e v - e w‖ ≤ ‖e v‖ + ‖e w‖ := norm_sub_le _ _
          _ ≤ C + C := add_le_add (hC v (hball hv)) (hC w hwH)
          _ ≤ 2 * C + 1 := by linarith) hzb
      exact h1.trans_lt ((div_lt_one hR0).2 hR)
    · have h1 : R ≤ ‖z - w‖ := by simpa [dist_eq_norm] using hzb
      have h2 : z ≠ w := fun h => by rw [h, sub_self, norm_zero] at h1; linarith
      rw [dslope_of_ne _ h2, slope_def_field, norm_div]
      refine (div_lt_one (hR0.trans_le h1)).2 (lt_of_lt_of_le ?_ h1)
      calc ‖e z - e w‖ ≤ ‖e z‖ + ‖e w‖ := norm_sub_le _ _
        _ ≤ C + C := add_le_add (hC z hz) (hC w hwH)
        _ < R := by linarith
  have h3 : dslope G z w = 1 + dslope e w z := by
    rw [N29_5Fin.dslope_symm G z w]
    by_cases h2 : z = w
    · rw [h2, dslope_same, dslope_same]
      have h4 := (h.hol.differentiableAt (isOpen_H.mem_nhds hwH)).hasDerivAt
      have h5 : HasDerivAt e (deriv G w - 1) w := h4.sub (hasDerivAt_id w)
      rw [h5.deriv]; ring
    · rw [dslope_of_ne _ h2, dslope_of_ne _ h2, slope_def_field, slope_def_field]
      have : z - w ≠ 0 := sub_ne_zero.2 h2
      show _ = 1 + (G z - z - (G w - w)) / (z - w)
      field_simp; ring
  rw [h3, Complex.add_re, Complex.one_re]
  have := (abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt hb)).1
  linarith

theorem pr_left {w : ℂ} : ContinuousOn (fun z : ℂ => (z, w)) H := (continuous_id.prodMk continuous_const).continuousOn

theorem pr_maps {w : ℂ} (hw : w ∈ H) : MapsTo (fun z : ℂ => (z, w)) H (H ×ˢ H) := fun _ hv => Set.mk_mem_prod hv hw

theorem sec_left {w : ℂ} (hw : w ∈ H) (hS : Sec G l S) : ContinuousOn (fun z => S (z, w)) H :=
  ContinuousOn.comp (g := S) (f := fun z : ℂ => (z, w)) hS.cont pr_left (pr_maps hw)

theorem dslope_left {w : ℂ} (hw : w ∈ H) (hG : DifferentiableOn ℂ G H) : ContinuousOn (fun z => dslope G z w) H :=
  ContinuousOn.comp (g := fun p : ℂ × ℂ => dslope G p.1 p.2) (f := fun z : ℂ => (z, w)) (N29_5Fin.continuousOn_dslope isOpen_H hG)
    pr_left (pr_maps hw)

theorem small_of {w : ℂ} (hw : w ∈ H) (hG : DifferentiableOn ℂ G H) (hS : Sec G l S) (h1 : ∀ z ∈ H, 0 < (dslope G z w).re)
    (h3 : |l w| < 3 * π / 2) {z : ℂ} (hz : z ∈ H) : |S (z, w)| < π / 2 := by
  have h2 : |S (w, w)| < 3 * π / 2 := by rw [hS.diag w hw]; exact h3
  have h4 := near (S := H) (D := fun z => S (z, w)) (q := fun z => dslope G z w) (x₀ := w) convex_H.isPreconnected (sec_left hw hS)
    (dslope_left hw hG) (fun v hv => hS.arg v hv _ hw) h1 hw h2 z hz
  have h5 : S (z, w) = (dslope G z w).arg := h4
  rw [h5]
  exact Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (h1 z hz))

theorem Far.small (h : Far G l) (hS : Sec G l S) : ∀ᶠ R : ℝ in atTop, ∀ z ∈ H, |S (z, R * Complex.I)| < π / 2 := by
  filter_upwards [h.secant, h.top.eventually (Metric.ball_mem_nhds 0 one_pos), eventually_gt_atTop 0] with R h1 h2 hR z hz
  refine small_of (mem_mulI hR) h.hol hS h1 ?_ hz
  have : |l (R * Complex.I)| < 1 := by simpa [Real.dist_eq] using h2
  linarith [Real.pi_gt_three]

theorem ar0_top (x : ℝ) : Tendsto (fun R : ℝ => ar0 (R * Complex.I - x)) atTop (𝓝 (π / 2)) := by
  have h1 : Tendsto (fun R : ℝ => (1 : ℂ) + (x * Complex.I) * ((R⁻¹ : ℝ) : ℂ)) atTop (𝓝 (1 + (x * Complex.I) * ((0 : ℝ) : ℂ))) :=
    tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto _ |>.comp tendsto_inv_atTop_zero).const_mul _)
  rw [Complex.ofReal_zero, mul_zero, add_zero] at h1
  have h2 := ((Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp h1).add_const (π / 2)
  rw [Complex.arg_one, zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  unfold ar0
  rw [Complex.log_im]
  congr 1
  have e : -Complex.I * (R * Complex.I - x) = (R : ℂ) * (1 + (x * Complex.I) * ((R⁻¹ : ℝ) : ℂ)) := by
    have : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    push_cast; field_simp; ring_nf; rw [Complex.I_sq]; ring
  rw [e, Complex.arg_real_mul _ hR]; rfl

/-- **The secants of the map of a hull at a point of the path.** -/
theorem far_turn (h : Far G l) (hS : Sec G l S) (h0 : 0 ≤ t) (hW : ContinuousOn W (Icc 0 t)) (hW0 : (W 0).im = 0)
    (hoff : ∀ z ∈ H, ∀ s ∈ Icc 0 t, W s ≠ G z) {y : ℝ} (hy : Tendsto G (𝓝[H] (y : ℂ)) (𝓝 (W t))) {w : ℂ} (hw : w ∈ H) :
    Tendsto (fun z => S (z, w) + ar0 (w - y) - br W t (G w)) (𝓝[H] (y : ℂ)) (𝓝 0) := by
  have hbig : Tendsto (fun R : ℝ => G (R * Complex.I)) atTop (cobounded ℂ) := by
    obtain ⟨C, hC⟩ := h.near
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right atTop (-C) tendsto_id)
    filter_upwards [eventually_gt_atTop 0] with R hR
    have h1 := hC _ (mem_mulI hR)
    have h2 : ‖(R : ℂ) * Complex.I‖ = R := by simp [abs_of_pos hR]
    have h3 := norm_sub_norm_le ((R : ℂ) * Complex.I) (G (R * Complex.I))
    rw [norm_sub_rev] at h1
    show R + -C ≤ _
    linarith
  obtain ⟨R, h1, h2, h3, hR⟩ := ((h.small hS).and ((hbig.eventually (br_far h0 hW (show (0 : ℝ) < 1 / 2 by norm_num))).and
    (((ar0_top y).eventually (Metric.ball_mem_nhds _ (show (0 : ℝ) < 1 / 2 by norm_num))).and (eventually_gt_atTop 0)))).exists
  have hRH := mem_mulI hR
  refine core h0 hW hW0 hS h.hol.continuousOn (fun z hz => (show 0 < (G z).im from h.up hz).le) hoff hy hRH ?_ hw
  filter_upwards [self_mem_nhdsWithin] with z hz
  have h4 := h1 z hz
  have h5 : |ar0 (R * Complex.I - y) - π / 2| < 1 / 2 := by simpa [Real.dist_eq] using h3
  have h6 := ar0_mem (w := G (R * Complex.I) - W 0) (by
    rw [Complex.sub_im, hW0, sub_zero]; exact (show 0 < (G (R * Complex.I)).im from h.up hRH).le)
  rw [abs_lt] at h4 h2 h5 ⊢
  have := Real.pi_gt_three
  constructor <;> linarith [h6.1, h6.2, h4.1, h4.2, h5.1, h5.2, h2.1, h2.2]

/-- A convex set on which the derivative has positive real part: so do the secants. -/
theorem slope_re {m : ℂ → ℂ} {U : Set ℂ} (hU : Convex ℝ U) (hm : ∀ z ∈ U, DifferentiableAt ℂ m z) (hr : ∀ z ∈ U, 0 < (deriv m z).re)
    {z w : ℂ} (hz : z ∈ U) (hw : w ∈ U) : 0 < (dslope m z w).re := by
  by_cases h : w = z
  · rw [h, dslope_same]; exact hr z hz
  have hne : w - z ≠ 0 := sub_ne_zero.2 h
  let φ : ℝ → ℝ := fun s => (m (z + s * (w - z)) / (w - z)).re
  have hin : ∀ s ∈ Icc (0 : ℝ) 1, z + s * (w - z) ∈ U := fun s hs => by
    have := hU.add_smul_sub_mem hz hw hs
    simpa using this
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt φ (deriv m (z + s * (w - z))).re s := fun s hs => by
    have h1 : HasDerivAt (fun s : ℂ => z + s * (w - z)) (w - z) (s : ℂ) := by
      simpa using ((hasDerivAt_id (s : ℂ)).mul_const (w - z)).const_add z
    have h2 := (((hm _ (hin s hs)).hasDerivAt.comp (s : ℂ) h1).div_const (w - z)).real_of_complex
    rw [mul_div_assoc, div_self hne, mul_one] at h2
    exact h2
  obtain ⟨c, hc, h1⟩ := exists_hasDerivAt_eq_slope φ (fun s => (deriv m (z + s * (w - z))).re) one_pos
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt) fun s hs => hd s (Ioo_subset_Icc_self hs)
  have h2 := hr _ (hin c (Ioo_subset_Icc_self hc))
  rw [h1] at h2
  rw [dslope_of_ne _ h, slope_def_field, sub_div, Complex.sub_re]
  simpa [φ] using h2

theorem re_pos_of_arg {x : ℝ} {z : ℂ} (h : ArgOf x z) (hx : |x| < π / 2) : 0 < z.re := by
  have h1 : z.re = ‖z‖ * Real.cos x := by
    conv_lhs => rw [h.2]
    rw [Complex.re_ofReal_mul]
    unfold cis
    rw [Complex.exp_ofReal_mul_I_re]
  rw [h1]
  exact mul_pos (norm_pos_iff.2 h.1) (Real.cos_pos_of_mem_Ioo (abs_lt.1 hx |>.imp (fun h => h) fun h => h))

/-- **The secants of a map which is that of a hull after a change of the variable.** -/
theorem match_turn (h : Far G l) (h0 : 0 ≤ t) (hW : ContinuousOn W (Icc 0 t)) (hW0 : (W 0).im = 0)
    (hoff : ∀ z ∈ H, ∀ s ∈ Icc 0 t, W s ≠ G z) {y : ℝ} (hy : Tendsto G (𝓝[H] (y : ℂ)) (𝓝 (W t)))
    {f m : ℂ → ℂ} {a : ℂ → ℝ} {T : ℂ × ℂ → ℝ} (hf : DifferentiableOn ℂ f H) (hT : Sec f a T) (hup : ∀ z ∈ H, 0 ≤ (f z).im)
    (hfo : ∀ z ∈ H, ∀ s ∈ Icc 0 t, W s ≠ f z) {x δ : ℝ} (hδ : 0 < δ) (hmd : DifferentiableOn ℂ m (H ∩ ball (x : ℂ) δ))
    (hm : ∀ z ∈ H ∩ ball (x : ℂ) δ, m z ∈ H ∧ G (m z) = f z) (hmx : Tendsto m (𝓝[H] (x : ℂ)) (𝓝 (y : ℂ)))
    (hal : Tendsto (fun z => a z - l (m z)) (𝓝[H] (x : ℂ)) (𝓝 0)) {w : ℂ} (hw : w ∈ H) :
    Tendsto (fun z => T (z, w) + ar0 (w - x) - br W t (f w)) (𝓝[H] (x : ℂ)) (𝓝 0) := by
  obtain ⟨S, hS⟩ := exists_sec h.hol h.inj h.lift
  have hpi := Real.pi_gt_three
  obtain ⟨δ₁, hδ₁, hd⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 (hal.eventually (Metric.ball_mem_nhds 0 one_pos)))
  set r := min δ δ₁ with hr
  have hr0 : 0 < r := lt_min hδ hδ₁
  set U := H ∩ ball (x : ℂ) r with hU
  have hUo : IsOpen U := isOpen_H.inter isOpen_ball
  have hUδ : U ⊆ H ∩ ball (x : ℂ) δ := inter_subset_inter_right _ (ball_subset_ball (min_le_left _ _))
  have hUc : Convex ℝ U := convex_H.inter (convex_ball _ _)
  have hmdU : ∀ z ∈ U, DifferentiableAt ℂ m z := fun z hz => (hmd.mono hUδ).differentiableAt (hUo.mem_nhds hz)
  have hmc : ContinuousOn m U := fun z hz => (hmdU z hz).continuousAt.continuousWithinAt
  have hmU : MapsTo m U H := fun z hz => (hm z (hUδ hz)).1
  -- the derivative of the change of the variable
  have hchain : ∀ z ∈ U, deriv f z = deriv G (m z) * deriv m z := fun z hz => by
    have h1 := ((h.hol.differentiableAt (isOpen_H.mem_nhds (hmU hz))).hasDerivAt.comp z (hmdU z hz).hasDerivAt)
    have h2 : f =ᶠ[𝓝 z] G ∘ m := by
      filter_upwards [hUo.mem_nhds hz] with v hv using (hm v (hUδ hv)).2.symm
    exact (h1.congr_of_eventuallyEq h2).deriv
  have hma : ∀ z ∈ U, ArgOf (a z - l (m z)) (deriv m z) := fun z hz => by
    have h1 := hT.arg z hz.1 z hz.1
    rw [dslope_same, hT.diag z hz.1, hchain z hz] at h1
    have h2 := h.lift.2 _ (hmU hz)
    have h3 := argDiv h1 h2
    rwa [mul_div_cancel_left₀ _ h2.1] at h3
  have hmr : ∀ z ∈ U, 0 < (deriv m z).re := fun z hz => by
    refine re_pos_of_arg (hma z hz) ?_
    have h1 := hd z (ball_subset_ball (min_le_right _ _) hz.2) hz.1
    have h2 : |a z - l (m z)| < 1 := by simpa [Real.dist_eq] using h1
    linarith
  have hsl : ∀ z ∈ U, ∀ v ∈ U, dslope f z v = dslope G (m z) (m v) * dslope m z v := fun z hz v hv => by
    by_cases h1 : v = z
    · rw [h1, dslope_same, dslope_same, dslope_same, hchain z hz]
    · have h2 : m v ≠ m z := fun h2 => by
        have h3 := slope_re hUc hmdU hmr hz hv
        rw [dslope_of_ne _ h1, slope_def_field, h2, sub_self, zero_div, Complex.zero_re] at h3
        exact lt_irrefl _ h3
      rw [dslope_of_ne _ h1, dslope_of_ne _ h2, dslope_of_ne _ h1, slope_def_field, slope_def_field, slope_def_field,
        (hm z (hUδ hz)).2, (hm v (hUδ hv)).2, div_mul_div_cancel₀ (sub_ne_zero.2 h2)]
  -- the lift of the secants of the change of the variable
  have hD : ∀ z ∈ U, ∀ v ∈ U, |T (z, v) - S (m z, m v)| < π / 2 := fun z hz v hv => by
    have hc : ContinuousOn (fun v => T (z, v) - S (m z, m v)) U := by
      refine ContinuousOn.sub ?_ ?_
      · exact ContinuousOn.comp (g := T) (f := fun v : ℂ => (z, v)) hT.cont (continuous_const.prodMk continuous_id).continuousOn
          fun _ hv => Set.mk_mem_prod hz.1 hv.1
      · exact ContinuousOn.comp (g := S) (f := fun v : ℂ => (m z, m v)) hS.cont (continuousOn_const.prodMk hmc)
          fun _ hv => Set.mk_mem_prod (hmU hz) (hmU hv)
    have hsm : ContinuousOn (fun v => dslope m z v) U := by
      have := N29_5Fin.continuousOn_dslope hUo (hmd.mono hUδ)
      exact ContinuousOn.comp (g := fun p : ℂ × ℂ => dslope m p.1 p.2) (f := fun v : ℂ => (z, v)) this
        (continuous_const.prodMk continuous_id).continuousOn fun _ hv => Set.mk_mem_prod hz hv
    have hr' : ∀ v ∈ U, 0 < (dslope m z v).re := fun v hv => slope_re hUc hmdU hmr hz hv
    have hargs : ∀ v ∈ U, ArgOf (T (z, v) - S (m z, m v)) (dslope m z v) := fun v hv => by
      have h1 := hT.arg z hz.1 v hv.1
      rw [hsl z hz v hv] at h1
      have h2 := hS.arg _ (hmU hz) _ (hmU hv)
      have h3 := argDiv h1 h2
      rwa [mul_div_cancel_left₀ _ h2.1] at h3
    have h1 : |T (z, z) - S (m z, m z)| < 3 * π / 2 := by
      rw [hT.diag z hz.1, hS.diag _ (hmU hz)]
      have h1 := hd z (ball_subset_ball (min_le_right _ _) hz.2) hz.1
      have h2 : |a z - l (m z)| < 1 := by simpa [Real.dist_eq] using h1
      linarith
    have h2 := near (S := U) (D := fun v => T (z, v) - S (m z, m v)) (q := fun v => dslope m z v) (x₀ := z) hUc.isPreconnected hc hsm
      hargs hr' hz h1 v hv
    have h3 : T (z, v) - S (m z, m v) = (dslope m z v).arg := h2
    rw [h3]
    exact Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hr' v hv))
  -- one point above `x`
  set w₁ : ℂ := x + ((r / 2 : ℝ) : ℂ) * Complex.I with hw₁
  have hw₁i : w₁.im = r / 2 := by rw [hw₁]; simp
  have hw₁U : w₁ ∈ U := by
    refine ⟨show 0 < w₁.im by rw [hw₁i]; linarith, ?_⟩
    rw [mem_ball, dist_eq_norm, hw₁, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    linarith
  have ha1 : ar0 (w₁ - x) = π / 2 := by
    unfold ar0
    have e : -Complex.I * (w₁ - x) = ((r / 2 : ℝ) : ℂ) := by rw [hw₁, add_sub_cancel_left]; linear_combination (-((r / 2 : ℝ) : ℂ)) * Complex.I_mul_I
    rw [e, Complex.log_im, Complex.arg_ofReal_of_nonneg (by linarith), zero_add]
  have hfx : Tendsto f (𝓝[H] (x : ℂ)) (𝓝 (W t)) := by
    have h1 : Tendsto m (𝓝[H] (x : ℂ)) (𝓝[H] (y : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hmx, ?_⟩
      filter_upwards [inter_mem_nhdsWithin H (ball_mem_nhds (x : ℂ) hδ)] with z hz using (hm z hz).1
    refine (hy.comp h1).congr' ?_
    filter_upwards [inter_mem_nhdsWithin H (ball_mem_nhds (x : ℂ) hδ)] with z hz using (hm z hz).2
  have hG1 := far_turn h hS h0 hW hW0 hoff hy (hmU hw₁U)
  have hm' : Tendsto m (𝓝[H] (x : ℂ)) (𝓝[H] (y : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hmx, ?_⟩
    filter_upwards [inter_mem_nhdsWithin H (ball_mem_nhds (x : ℂ) hδ)] with z hz using (hm z hz).1
  refine core h0 hW hW0 hT hf.continuousOn hup hfo hfx hw₁U.1 ?_ hw
  filter_upwards [(hG1.comp hm').eventually (Metric.ball_mem_nhds 0 (show (0 : ℝ) < 1 / 2 by norm_num)),
    inter_mem_nhdsWithin H (ball_mem_nhds (x : ℂ) hr0)] with z h1 hz
  have h2 : |S (m z, m w₁) + ar0 (m w₁ - y) - br W t (G (m w₁))| < 1 / 2 := by simpa [Real.dist_eq] using h1
  have h3 := hD z hz w₁ hw₁U
  have h4 := ar0_mem (w := m w₁ - y) (by
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact (show 0 < (m w₁).im from hmU hw₁U).le)
  rw [(hm w₁ (hUδ hw₁U)).2] at h2
  rw [ha1]
  rw [abs_lt] at h2 h3 ⊢
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

end IGBlueprint.Lib.N47_2FinLaw
