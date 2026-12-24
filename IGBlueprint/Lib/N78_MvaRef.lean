import IGBlueprint.Lib.N78_MvaDef
import IGBlueprint.Lib.N30_4FinBanBk
import IGBlueprint.Lib.N43_5FinOdd
import IGBlueprint.Lib.N78_MsgPnt
import InteractingSLE.Spec.Sec5.Aux61CptMirror
import InteractingSLE.Spec.Sec5.Aux61CptSeed

/-!
# Node 78.1: two charts at the same bank

`ref_map`: `φ` maps the half plane into `D`, and leaves `D` along an interval of the real line. Then `D` has a map `M` to the half plane for which
`M ∘ φ` has imaginary part zero along a given smaller interval (one point to the left of it goes to the pole).
`real_map`: such a map extends to the interval as a strictly increasing map.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped Real
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N78_Mva

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N30_2Fin
open InteractingSLE.Sec5.Aux61TwoS (IsPosReflect exists_isPosReflect)

theorem bot_real' (x : ℝ) : NeBot (𝓝[H] (x : ℂ)) :=
  mem_closure_iff_nhdsWithin_neBot.1 (by show (x : ℂ) ∈ closure {z : ℂ | 0 < z.im}; rw [Complex.closure_setOfPred_lt_im]; simp)

theorem cayInv_im_eq (z : ℂ) : (cayInv z).im = (1 - Complex.normSq z) / Complex.normSq (1 + z) := by
  unfold cayInv
  rw [Complex.div_im]
  simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re,
    Complex.one_im, Complex.normSq_apply]
  ring

theorem conf_cayInv : IsConformalBijection cayInv (ball 0 1) H := by
  have hm : MapsTo cayInv (ball 0 1) H := fun z hz => cayInv_im (mem_ball_zero_iff.1 hz)
  have hne : ∀ z ∈ ball (0 : ℂ) 1, 1 + z ≠ 0 := fun z hz h => by
    have : z = -1 := by linear_combination h
    rw [this] at hz; simp at hz
  refine ⟨fun z hz => ?_, hm, fun z hz z' hz' h => ?_, fun w hw => ⟨cay w, mem_ball_zero_iff.2 (norm_cay_lt hw), cayInv_cay (le_of_lt hw)⟩⟩
  · unfold cayInv
    exact (((differentiableAt_const _).mul ((differentiableAt_const _).sub differentiableAt_id)).div
      ((differentiableAt_const _).add differentiableAt_id) (hne z hz)).differentiableWithinAt
  · have h1 := hne z hz
    have h2 := hne z' hz'
    unfold cayInv at h
    rw [div_eq_div_iff h1 h2] at h
    have h3 : Complex.I * (2 * (z' - z)) = 0 := by linear_combination h
    have h4 := (mul_eq_zero.1 h3).resolve_left Complex.I_ne_zero
    exact (sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left two_ne_zero)).symm

/-- Along the boundary of `D` the disk map tends to the circle. -/
theorem lim_circle {D : Set ℂ} {F φ : ℂ → ℂ} (hF : IsConformalBijection F D (ball 0 1)) (hD : IsOpen D) (hφ : MapsTo φ H D) {x : ℝ} {p : ℂ} (hp : p ∉ D)
    (hx : Tendsto φ (𝓝[H] (x : ℂ)) (𝓝 p)) : Tendsto (fun u => ‖F (φ u)‖) (𝓝[H] (x : ℂ)) (𝓝 1) := by
  have hinv := InteractingSLE.isConformalBijection_invFunOn hD hF
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have hK : IsCompact (invFunOn F D '' closedBall 0 (max a 0)) := (isCompact_closedBall _ _).image_of_continuousOn
      (hinv.1.continuousOn.mono (closedBall_subset_ball (max_lt ha one_pos)))
    have hpK : p ∉ invFunOn F D '' closedBall 0 (max a 0) := by
      rintro ⟨w, hw, rfl⟩
      exact hp (hinv.2.mapsTo (closedBall_subset_ball (max_lt ha one_pos) hw))
    filter_upwards [hx.eventually (hK.isClosed.isOpen_compl.mem_nhds hpK), self_mem_nhdsWithin] with u hu huH
    by_contra hcon
    refine hu ⟨F (φ u), ?_, hF.2.injOn.leftInvOn_invFunOn (hφ huH)⟩
    rw [mem_closedBall_zero_iff]
    exact (not_lt.1 hcon).trans (le_max_left _ _)
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact (mem_ball_zero_iff.1 (hF.2.mapsTo (hφ hu))).trans ha

variable {s t : ℝ}

/-- The boundary value at a point of the interval, and the covering of the disk near it. -/
theorem omega {Θ : ℂ → ℂ} (hd : DifferentiableOn ℂ Θ H) (hm : MapsTo Θ H (ball 0 1))
    (h1 : ∀ x ∈ Ioo s t, Tendsto (fun u => ‖Θ u‖) (𝓝[H] (x : ℂ)) (𝓝 1)) {x : ℝ} (hx : x ∈ Ioo s t) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ Tendsto Θ (𝓝[H] (x : ℂ)) (𝓝 ω) ∧ ∀ ρ > 0, ∃ δ > 0, ball ω δ ∩ ball 0 1 ⊆ Θ '' (H ∩ ball (x : ℂ) ρ) := by
  have hr : 0 < min (x - s) (t - x) := lt_min (sub_pos.2 hx.1) (sub_pos.2 hx.2)
  have hsh : ∀ w ∈ H, (x : ℂ) + w ∈ H := fun w hw => by
    show 0 < ((x : ℂ) + w).im
    rw [Complex.add_im, Complex.ofReal_im, zero_add]; exact hw
  obtain ⟨ω, w1, w2, w3⟩ := boundary_value (Θ := fun w => Θ (x + w)) hr
    (hd.comp ((differentiable_const _).add differentiable_id).differentiableOn fun w hw => hsh w hw.1) (fun w hw => hm (hsh w hw.1)) fun y hy => by
      have hy1 := (lt_min_iff.1 hy.2).1
      have hy2 := (lt_min_iff.1 hy.2).2
      have hy3 := (lt_min_iff.1 (neg_lt.1 hy.1)).1
      exact (h1 (x + y) ⟨by linarith, by linarith⟩).comp (N30_4Fin.tendsto_add_real y x)
  refine ⟨ω, w1, ?_, fun ρ hρ => ?_⟩
  · have hback := N30_4Fin.tendsto_add_real x (-x)
    rw [neg_add_cancel, Complex.ofReal_zero] at hback
    refine (w2.comp hback).congr fun w => ?_
    show Θ (x + (((-x : ℝ) : ℂ) + w)) = Θ w
    congr 1; push_cast; ring
  · obtain ⟨δ, hδ, h⟩ := w3 ρ hρ
    refine ⟨δ, hδ, fun z hz => ?_⟩
    obtain ⟨w, hw, rfl⟩ := h hz
    refine ⟨x + w, ⟨hsh w hw.1.1, ?_⟩, rfl⟩
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact mem_ball_zero_iff.1 hw.1.2

/-- Different points of the interval have different boundary values. -/
theorem omega_ne {Θ : ℂ → ℂ} (hi : InjOn Θ H) {x x' : ℝ} (hne : x ≠ x') {ω : ℂ} (hω : ‖ω‖ = 1)
    (h : ∀ ρ > 0, ∃ δ > 0, ball ω δ ∩ ball 0 1 ⊆ Θ '' (H ∩ ball (x : ℂ) ρ)) (h' : ∀ ρ > 0, ∃ δ > 0, ball ω δ ∩ ball 0 1 ⊆ Θ '' (H ∩ ball (x' : ℂ) ρ)) :
    False := by
  have hρ : 0 < |x - x'| / 2 := by have := abs_pos.2 (sub_ne_zero.2 hne); linarith
  obtain ⟨δ, hδ, h1⟩ := h _ hρ
  obtain ⟨δ', hδ', h2⟩ := h' _ hρ
  have hη : 0 < min (min δ δ' / 2) (1 / 2) := by positivity
  set η := min (min δ δ' / 2) (1 / 2) with hηd
  have hη1 : η ≤ 1 / 2 := min_le_right _ _
  have hη2 : η ≤ min δ δ' / 2 := min_le_left _ _
  have hz : ‖((1 - η : ℝ) : ℂ) * ω‖ = 1 - η := by
    rw [norm_mul, hω, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hd : dist (((1 - η : ℝ) : ℂ) * ω) ω = η := by
    rw [dist_eq_norm, show ((1 - η : ℝ) : ℂ) * ω - ω = ((-η : ℝ) : ℂ) * ω by push_cast; ring, norm_mul, hω, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_neg, abs_of_pos hη]
  have hb : ((1 - η : ℝ) : ℂ) * ω ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hz]; linarith
  have hmin : 0 < min δ δ' := lt_min hδ hδ'
  obtain ⟨u, hu, hue⟩ := h1 ⟨by rw [mem_ball, hd]; linarith [min_le_left δ δ'], hb⟩
  obtain ⟨u', hu', hue'⟩ := h2 ⟨by rw [mem_ball, hd]; linarith [min_le_right δ δ'], hb⟩
  have e := hi hu.1 hu'.1 (hue.trans hue'.symm)
  have h3 := dist_triangle_left (x : ℂ) (x' : ℂ) u
  have h4 : dist (x : ℂ) (x' : ℂ) = |x - x'| := by rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have h5 : dist u (x : ℂ) < |x - x'| / 2 := hu.2
  have h6 : dist u (x' : ℂ) < |x - x'| / 2 := by rw [e]; exact hu'.2
  rw [h4] at h3
  linarith

/-- **The map of the larger domain**, chosen for a given interval. -/
theorem ref_map {D : Set ℂ} {F φ : ℂ → ℂ} (hF : IsConformalBijection F D (ball 0 1)) (hD : IsOpen D) (hd : DifferentiableOn ℂ φ H) (hi : InjOn φ H)
    (hφ : MapsTo φ H D) (hx : ∀ x ∈ Ioo s t, ∃ p ∉ D, Tendsto φ (𝓝[H] (x : ℂ)) (𝓝 p)) {s₀ : ℝ} (h0 : s < s₀) (h1 : s₀ < t) :
    ∃ M : ℂ → ℂ, IsConformalBijection M D H ∧ ∀ x ∈ Ioo s₀ t, Tendsto (fun u => (M (φ u)).im) (𝓝[H] (x : ℂ)) (𝓝 0) := by
  set Θ : ℂ → ℂ := fun u => F (φ u) with hΘ
  have hΘd : DifferentiableOn ℂ Θ H := hF.1.comp hd hφ
  have hΘm : MapsTo Θ H (ball 0 1) := fun u hu => hF.2.mapsTo (hφ hu)
  have hΘi : InjOn Θ H := hF.2.injOn.comp hi hφ
  have hΘ1 : ∀ x ∈ Ioo s t, Tendsto (fun u => ‖Θ u‖) (𝓝[H] (x : ℂ)) (𝓝 1) := fun x hxx => by
    obtain ⟨p, hp, hxp⟩ := hx x hxx
    exact lim_circle hF hD hφ hp hxp
  obtain ⟨y, hy1, hy2⟩ := exists_between h0
  obtain ⟨p, p1, p2, p3⟩ := omega hΘd hΘm hΘ1 ⟨hy1, hy2.trans h1⟩
  set c : ℂ := -(starRingEnd ℂ p) with hc
  have hcp : c * p = -1 := by
    rw [hc, neg_mul, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, p1]; simp
  have hcn : ‖c‖ = 1 := by rw [hc, norm_neg, RCLike.norm_conj, p1]
  have hc0 : c ≠ 0 := fun h => by rw [h, norm_zero] at hcn; exact zero_ne_one hcn
  have hrot : IsConformalBijection (fun z => c * z) (ball 0 1) (ball 0 1) := by
    refine ⟨((differentiable_const _).mul differentiable_id).differentiableOn, fun z hz => ?_, fun z _ z' _ h => mul_left_cancel₀ hc0 h, fun z hz => ?_⟩
    · rw [mem_ball_zero_iff, norm_mul, hcn, one_mul]; exact mem_ball_zero_iff.1 hz
    · refine ⟨c⁻¹ * z, ?_, mul_inv_cancel_left₀ hc0 z⟩
      rw [mem_ball_zero_iff, norm_mul, norm_inv, hcn, inv_one, one_mul]; exact mem_ball_zero_iff.1 hz
  refine ⟨fun z => cayInv (c * F z), InteractingSLE.isConformalBijection_comp conf_cayInv (InteractingSLE.isConformalBijection_comp hrot hF),
    fun x hxx => ?_⟩
  obtain ⟨ω, w1, w2, w3⟩ := omega hΘd hΘm hΘ1 ⟨h0.trans hxx.1, hxx.2⟩
  have hne : ω ≠ p := fun e => omega_ne hΘi (hy2.trans hxx.1).ne' w1 w3 (e ▸ p3)
  have h2 : 1 + c * ω ≠ 0 := fun h => hne (mul_left_cancel₀ hc0 (by rw [hcp]; linear_combination h))
  have hcont : ContinuousAt (fun z => (cayInv (c * z)).im) ω := by
    have h3 : ContinuousAt (fun z => cayInv (c * z)) ω := by
      unfold cayInv
      exact (continuousAt_const.mul (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))).div
        (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) h2
    exact Complex.continuous_im.continuousAt.comp h3
  have h4 : (cayInv (c * ω)).im = 0 := by
    rw [cayInv_im_eq, Complex.normSq_eq_norm_sq, norm_mul, hcn, w1]; simp
  have h5 := hcont.tendsto.comp w2
  rw [h4] at h5
  exact h5

/-- **The real map.** -/
theorem real_map {μ : ℂ → ℂ} (hd : DifferentiableOn ℂ μ H) (hm : MapsTo μ H H) (hi : InjOn μ H)
    (him : ∀ x ∈ Ioo s t, Tendsto (fun u => (μ u).im) (𝓝[H] (x : ℂ)) (𝓝 0)) :
    ∃ m : ℝ → ℝ, StrictMonoOn m (Ioo s t) ∧ ContinuousOn m (Ioo s t) ∧ ∀ x ∈ Ioo s t, Tendsto μ (𝓝[H] (x : ℂ)) (𝓝[H] ((m x : ℝ) : ℂ)) ∧
      ∃ G r, IsPosReflect μ G x r ∧ G x = ((m x : ℝ) : ℂ) := by
  have key : ∀ x : ℝ, ∃ (G : ℂ → ℂ) (r : ℝ), x ∈ Ioo s t → IsPosReflect μ G x r ∧ ∀ y ∈ Ioo (x - r) (x + r), y ∈ Ioo s t := fun x => by
    by_cases hx : x ∈ Ioo s t
    · have hr : 0 < min (x - s) (t - x) := lt_min (sub_pos.2 hx.1) (sub_pos.2 hx.2)
      have hsub : ∀ y : ℝ, |y - x| < min (x - s) (t - x) → y ∈ Ioo s t := fun y hy => by
        have h1 := (lt_min_iff.1 hy).1
        have h2 := (lt_min_iff.1 hy).2
        exact ⟨by linarith [neg_abs_le (y - x)], by linarith [le_abs_self (y - x)]⟩
      obtain ⟨G, hG⟩ := exists_isPosReflect hr (hd.mono inter_subset_left) (fun u hu => hm hu.1) (hi.mono inter_subset_left) fun y hy =>
        him y (hsub y (by rwa [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hy))
      exact ⟨G, _, fun _ => ⟨hG, fun y hy => hsub y (abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)⟩⟩
    · exact ⟨id, 0, fun h => absurd h hx⟩
  choose G r hG using key
  have hmem : ∀ x ∈ Ioo s t, ∀ y ∈ Ioo (x - r x) (x + r x), (y : ℂ) ∈ ball (x : ℂ) (r x) := fun x hx y hy => by
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [hy.1, hy.2]
  have hself : ∀ x ∈ Ioo s t, x ∈ Ioo (x - r x) (x + r x) := fun x hx => ⟨by linarith [(hG x hx).1.pos], by linarith [(hG x hx).1.pos]⟩
  have hreal : ∀ x ∈ Ioo s t, ∀ y ∈ Ioo (x - r x) (x + r x), G x y = (((G x y).re : ℝ) : ℂ) := fun x hx y hy =>
    Complex.ext (by simp) (by rw [Complex.ofReal_im]; exact (hG x hx).1.im_eq_zero (hmem x hx y hy))
  have hagree : ∀ x ∈ Ioo s t, ∀ y ∈ Ioo (x - r x) (x + r x), G y y = G x y := fun x hx y hy => by
    have hy' := (hG x hx).2 y hy
    have := bot_real' y
    exact tendsto_nhds_unique ((hG y hy').1.tendsto (hmem y hy' y (hself y hy'))) ((hG x hx).1.tendsto (hmem x hx y hy))
  have hder : ∀ x ∈ Ioo s t, HasDerivAt (fun y : ℝ => (G y y).re) (deriv (G x) x).re x := fun x hx => by
    have h1 := (((hG x hx).1.diff.differentiableAt (isOpen_ball.mem_nhds (hmem x hx x (hself x hx)))).hasDerivAt).real_of_complex
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (hself x hx).1 (hself x hx).2] with y hy
    rw [hagree x hx y hy]
  refine ⟨fun x => (G x x).re, ?_, fun x hx => (hder x hx).continuousAt.continuousWithinAt, fun x hx => ⟨?_, G x, r x, (hG x hx).1, hreal x hx x (hself x hx)⟩⟩
  · refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun x hx => (hder x hx).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Ioo] at hx
    rw [(hder x hx).deriv]
    exact ((hG x hx).1.deriv_pos (hmem x hx x (hself x hx))).2
  · have h1 := (hG x hx).1.tendsto_nhdsWithin (hmem x hx x (hself x hx))
    rwa [hreal x hx x (hself x hx)] at h1

end IGBlueprint.Lib.N78_Mva
