import IGBlueprint.Lib.N80_3FinEdgUni
import IGBlueprint.Lib.N79_2EdgeArg
import IGBlueprint.Lib.N21_2FinKoebe

/-!
# Node 80.3, the field in the collar: the logarithm of the derivative

`F` as in the edge lemma. `exists_turn`: one holomorphic logarithm of `F'` has a real limit at every point of the left edge.
`turn_bound`, `map_bound`: this logarithm, and the distance of `F` from its boundary value, are bounded by constants of the strip.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace IGBlueprint.Lib.N80_3Fin.Cfd

open N77_4Cht (openStrip Equiv')
open Edg

variable {m : ℝ} {F : ℂ → ℂ}

theorem self_edge {ζ : ℂ} : ‖ζ - (ζ.im : ℂ) * I‖ = |ζ.re| := by
  have : ζ - (ζ.im : ℂ) * I = (ζ.re : ℂ) := Complex.ext (by simp) (by simp)
  rw [this, norm_real, Real.norm_eq_abs]

theorem second (h : Uni m F) (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) {ζ : ℂ} (h0 : 0 < ζ.re) (h1 : ζ.re ≤ m - δ) :
    ‖deriv (deriv F) ζ‖ ≤ 4 / δ * ‖deriv F ζ‖ := by
  rcases le_or_gt (1 / 2) ζ.re with hr | hr
  · have hs : ball ζ δ ⊆ openStrip m := fun z hz => by
      have h2 := abs_lt.1 ((abs_re_le_norm (z - ζ)).trans_lt (mem_ball_iff_norm.1 hz))
      rw [sub_re] at h2
      exact mem_strip.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩
    exact N21_2Fin.second_bound hδ (h.dif.mono hs) (h.inj.mono hs)
  · obtain ⟨G, g⟩ := h.pre.refl hm ζ.im
    have hs : ball ζ (1 / 2) ⊆ ball ((ζ.im : ℂ) * I) 1 := ball_subset_ball' (by
      rw [dist_eq_norm, self_edge, abs_of_pos h0]; linarith)
    have hz := hs (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))
    have e : G =ᶠ[𝓝 ζ] F := by
      filter_upwards [isOpen_ball.mem_nhds hz, (isOpen_lt continuous_const continuous_re).mem_nhds h0] with z h2 h3 using g.eq z h2 h3
    have h2 := N21_2Fin.second_bound (by norm_num : (0 : ℝ) < 1 / 2) (g.dif.mono hs) (g.inj.mono hs)
    rw [e.deriv.deriv_eq, e.deriv_eq] at h2
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact div_le_div_of_nonneg_left (by norm_num) hδ hδ2

/-- Near a point of the edge the main logarithm of `F'` is good, and its limit is real. -/
theorem main_log (h : Uni m F) (hm : 1 ≤ m) (y : ℝ) : ∃ δ > 0, (∀ w ∈ openStrip m ∩ ball ((y : ℂ) * I) δ, deriv F w ∈ slitPlane) ∧
    Tendsto (fun w => log (deriv F w)) (𝓝[openStrip m] ((y : ℂ) * I)) (𝓝 (Real.log (deriv (bdry m F) y) : ℂ)) := by
  obtain ⟨G, g⟩ := h.pre.refl hm y
  have h0 : |y - y| < 1 := by simp
  obtain ⟨h1, h2⟩ := g.hasDerivAt hm h0
  have h3 := g.deriv_pos h.pre hm h0
  have hb := (mem_edge_ball (r := 1)).2 h0
  have h4 : deriv G (y * I) = ((deriv (bdry m F) y : ℝ) : ℂ) := by
    rw [h1.deriv]; exact Complex.ext (by simp) (by simpa using h2)
  have hc : ContinuousAt (deriv G) ((y : ℂ) * I) :=
    (g.dif.deriv isOpen_ball).continuousOn.continuousAt (isOpen_ball.mem_nhds hb)
  have hs : deriv G (y * I) ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl h3)
  have e : ∀ w ∈ openStrip m ∩ ball ((y : ℂ) * I) 1, deriv G w = deriv F w := fun w hw => by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [isOpen_ball.mem_nhds hw.2, (isOpen_strip m).mem_nhds hw.1] with z h5 h6 using g.eq z h5 h6.1
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff_ball.1 (hc.eventually (isOpen_slitPlane.mem_nhds hs))
  refine ⟨min δ 1, lt_min hδ one_pos, fun w hw => ?_, ?_⟩
  · rw [← e w ⟨hw.1, ball_subset_ball (min_le_right _ _) hw.2⟩]
    exact hd w (ball_subset_ball (min_le_left _ _) hw.2)
  · have h5 : Tendsto (fun w => log (deriv G w)) (𝓝[openStrip m] ((y : ℂ) * I)) (𝓝 (log (deriv G (y * I)))) :=
      ((continuousAt_clog hs).comp hc).tendsto.mono_left nhdsWithin_le_nhds
    rw [h4, ← ofReal_log (by rw [h1.deriv]; exact h3.le)] at h5
    refine h5.congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hb)] with w h6 h7
    rw [e w ⟨h6, h7⟩]

theorem deriv_ne (h : Uni m F) {w : ℂ} (hw : w ∈ openStrip m) : deriv F w ≠ 0 :=
  QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn (isOpen_strip m) h.dif h.inj hw

theorem convex_open (m : ℝ) : Convex ℝ (openStrip m) := N79_2.convex_strip m

theorem exists_turn (h : Uni m F) (hm : 1 ≤ m) : ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (openStrip m) ∧
    (∀ w ∈ openStrip m, exp (L w) = deriv F w) ∧
    ∀ y : ℝ, Tendsto L (𝓝[openStrip m] ((y : ℂ) * I)) (𝓝 (Real.log (deriv (bdry m F) y) : ℂ)) := by
  have hm0 : 0 < m := by linarith
  obtain ⟨L, hL, hLe⟩ := N79_2.exists_strip_log hm0 (h.dif.deriv (isOpen_strip m)) fun w hw => deriv_ne h hw
  have hd : DifferentiableOn ℂ (deriv F) (openStrip m) := h.dif.deriv (isOpen_strip m)
  -- the difference from the main logarithm is constant near each point of the edge
  have key : ∀ y : ℝ, ∃ δ > 0, ∃ k : ℤ, ∀ w ∈ openStrip m ∩ ball ((y : ℂ) * I) δ, L w - log (deriv F w) = k * (2 * π * I) := by
    intro y
    obtain ⟨δ, hδ, h1, -⟩ := main_log h hm y
    have hcv : Convex ℝ (openStrip m ∩ ball ((y : ℂ) * I) δ) := (convex_open m).inter (convex_ball _ _)
    have hv : ∀ w ∈ openStrip m ∩ ball ((y : ℂ) * I) δ, ∃ k : ℤ, L w - log (deriv F w) = k * (2 * π * I) := fun w hw => by
      have h2 : exp (L w) = exp (log (deriv F w)) := by rw [hLe w hw.1, exp_log (deriv_ne h hw.1)]
      obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 h2
      exact ⟨k, by rw [hk]; ring⟩
    have hc : ContinuousOn (fun w => (L w - log (deriv F w)).im) (openStrip m ∩ ball ((y : ℂ) * I) δ) :=
      continuous_im.comp_continuousOn ((hL.continuousOn.mono inter_subset_left).sub
        ((hd.continuousOn.mono inter_subset_left).clog h1))
    have h3 := N79_2.const_of_two_pi hcv.isPreconnected hc fun w hw => by
      obtain ⟨k, hk⟩ := hv w hw
      exact ⟨k, by rw [hk]; simp⟩
    have := near_edge hm y
    obtain ⟨w₀, hw₀⟩ : (openStrip m ∩ ball ((y : ℂ) * I) δ).Nonempty :=
      this.nonempty_of_mem (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hδ)))
    obtain ⟨k, hk⟩ := hv w₀ hw₀
    refine ⟨δ, hδ, k, fun w hw => ?_⟩
    obtain ⟨k', hk'⟩ := hv w hw
    have h4 := h3 w hw w₀ hw₀
    rw [hk', hk] at h4
    simp at h4
    rw [hk', h4]
  choose δ hδ k hk using key
  have hloc : IsLocallyConstant k := (IsLocallyConstant.iff_eventually_eq _).2 fun y => by
    filter_upwards [Metric.ball_mem_nhds y (hδ y)] with y' hy'
    have := near_edge hm y'
    have hb : ((y' : ℂ) * I) ∈ ball ((y : ℂ) * I) (δ y) := mem_edge_ball.2 (by simpa [Real.dist_eq] using hy')
    obtain ⟨w, ⟨h1, h2⟩, h3⟩ := this.nonempty_of_mem (inter_mem (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (hδ y')))) (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hb)))
    have h4 := (hk y' w ⟨h1, h2⟩).symm.trans (hk y w ⟨h1, h3⟩)
    exact_mod_cast mul_right_cancel₀ two_pi_I_ne_zero h4
  refine ⟨fun w => L w - k 0 * (2 * π * I), hL.sub_const _, fun w hw => ?_, fun y => ?_⟩
  · rw [exp_sub, hLe w hw, exp_int_mul_two_pi_mul_I, div_one]
  · refine (main_log h hm y).choose_spec.2.2.congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (hδ y))] with w h1 h2
    rw [← hloc.apply_eq_of_preconnectedSpace y 0, ← hk y w ⟨h1, h2⟩]; ring

/-- A bound of the derivative up to the edge bounds the distance from the boundary value. -/
theorem edge_dist {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (openStrip m)) (hm : 1 ≤ m) {δ B : ℝ} (hδ : 0 < δ) {c : ℂ} {ζ : ℂ}
    (h0 : 0 < ζ.re) (h1 : ζ.re ≤ m - δ) (hB : ∀ w : ℂ, 0 < w.re → w.re ≤ m - δ → |w.im - ζ.im| ≤ 1 → ‖deriv G w‖ ≤ B)
    (hl : Tendsto G (𝓝[openStrip m] ((ζ.im : ℂ) * I)) (𝓝 c)) : ‖G ζ - c‖ ≤ B * ζ.re := by
  have := near_edge hm ζ.im
  set S : Set ℂ := {w | 0 < w.re ∧ w.re ≤ m - δ ∧ |w.im - ζ.im| ≤ 1} with hS
  have hcv : Convex ℝ S := by
    have e : S = re ⁻¹' Ioc 0 (m - δ) ∩ im ⁻¹' closedBall ζ.im 1 := by
      ext w; simp only [hS, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioc, Real.closedBall_eq_Icc, mem_Icc, abs_le]
      constructor
      · rintro ⟨a, b, c, d⟩; exact ⟨⟨a, b⟩, by linarith, by linarith⟩
      · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨a, b, by linarith, by linarith⟩
    rw [e]
    exact ((convex_Ioc _ _).linear_preimage reLm).inter ((convex_closedBall _ _).linear_preimage imLm)
  have hz : ζ ∈ S := ⟨h0, h1, by simp⟩
  have h2 : ∀ᶠ w in 𝓝[openStrip m] ((ζ.im : ℂ) * I), ‖G ζ - G w‖ ≤ B * ‖ζ - w‖ := by
    have hn : {w : ℂ | w.re < m - δ ∧ |w.im - ζ.im| < 1} ∈ 𝓝 ((ζ.im : ℂ) * I) :=
      ((isOpen_lt continuous_re continuous_const).inter
        (isOpen_lt (continuous_im.sub continuous_const).abs continuous_const)).mem_nhds
        ⟨by simp only [mem_ofPred_eq, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self]; linarith, by simp⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hn] with w h3 h4
    exact hcv.norm_image_sub_le_of_norm_deriv_le
      (fun z hz => hG.differentiableAt ((isOpen_strip m).mem_nhds ⟨hz.1, by linarith [hz.2.1]⟩))
      (fun z hz => hB z hz.1 hz.2.1 hz.2.2) ⟨h3.1, h4.1.le, h4.2.le⟩ hz
  have h3 : Tendsto (fun w => B * ‖ζ - w‖) (𝓝[openStrip m] ((ζ.im : ℂ) * I)) (𝓝 (B * ‖ζ - (ζ.im : ℂ) * I‖)) :=
    ((by fun_prop : Continuous fun w : ℂ => B * ‖ζ - w‖).tendsto _).mono_left nhdsWithin_le_nhds
  have h4 := le_of_tendsto_of_tendsto (hl.const_sub (G ζ)).norm h3 h2
  rwa [self_edge, abs_of_pos h0] at h4

/-- **The argument of the derivative is bounded.** -/
theorem turn_bound (h : Uni m F) (hm : 1 ≤ m) {L : ℂ → ℂ} (hL : DifferentiableOn ℂ L (openStrip m))
    (hLe : ∀ w ∈ openStrip m, exp (L w) = deriv F w)
    (hl : ∀ y : ℝ, Tendsto L (𝓝[openStrip m] ((y : ℂ) * I)) (𝓝 (Real.log (deriv (bdry m F) y) : ℂ)))
    {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) {ζ : ℂ} (h0 : 0 < ζ.re) (h1 : ζ.re ≤ m - δ) :
    ‖L ζ - (Real.log (deriv (bdry m F) ζ.im) : ℂ)‖ ≤ 4 / δ * m := by
  refine (edge_dist hL hm hδ h0 h1 (B := 4 / δ) (fun w h2 h3 _ => ?_) (hl _)).trans
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hw : w ∈ openStrip m := ⟨h2, by linarith⟩
  have h4 := N21_2Fin.log_deriv (hL.differentiableAt ((isOpen_strip m).mem_nhds hw))
    ((eventually_of_mem ((isOpen_strip m).mem_nhds hw)) hLe)
    ((h.dif.deriv (isOpen_strip m)).differentiableAt ((isOpen_strip m).mem_nhds hw)).hasDerivAt
  rw [h4.deriv, norm_div, div_le_iff₀ (norm_pos_iff.2 (deriv_ne h hw))]
  exact second h hm hδ hδ2 h2 h3

/-- The constant of `map_bound`. -/
def mapC (m δ : ℝ) : ℝ := ratio ^ 14 * Real.exp (4 / δ * m)

theorem mapC_pos (m δ : ℝ) : 0 < mapC m δ := mul_pos (pow_pos (one_pos.trans_le one_le_ratio) _) (Real.exp_pos _)

/-- **The map stays near its boundary value.** -/
theorem map_bound (h : Uni m F) (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) {ζ : ℂ} (h0 : 0 < ζ.re) (h1 : ζ.re ≤ m - δ) :
    ‖F ζ - bdry m F ζ.im * I‖ ≤ mapC m δ * m := by
  obtain ⟨L, hL, hLe, hl⟩ := exists_turn h hm
  refine (edge_dist h.dif hm hδ h0 h1 (B := mapC m δ) (fun w h2 h3 _ => ?_) (h.pre.tendsto hm _)).trans
    (mul_le_mul_of_nonneg_left (by linarith) (mapC_pos _ _).le)
  have hw : w ∈ openStrip m := ⟨h2, by linarith⟩
  have h4 := (abs_re_le_norm _).trans (turn_bound h hm hL hLe hl hδ hδ2 h2 h3)
  rw [sub_re, ofReal_re] at h4
  obtain ⟨h5, h6⟩ := h.deriv_bounds hm w.im
  have h7 : 0 < deriv (bdry m F) w.im := by
    by_contra hn
    have := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (zero_le_one.trans one_le_ratio) 14) (not_lt.1 hn)
    linarith
  rw [← hLe w hw, norm_exp]
  calc Real.exp (L w).re ≤ Real.exp (Real.log (deriv (bdry m F) w.im) + 4 / δ * m) :=
        Real.exp_le_exp.2 (by linarith [(abs_le.1 h4).2])
    _ = deriv (bdry m F) w.im * Real.exp (4 / δ * m) := by rw [Real.exp_add, Real.exp_log h7]
    _ ≤ _ := mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le

end IGBlueprint.Lib.N80_3Fin.Cfd
