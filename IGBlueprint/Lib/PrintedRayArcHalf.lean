import IGBlueprint.Lib.PrintedP5S6aSides
import IGBlueprint.Lib.PrintedP1Persist

/-!
# From the arc to the half disk, and from one time to a later one

`tendsto_half` turns a limit taken in the plane beside an arc into a limit on the real segment of a half
disk. `mean_persist_half` says that the mean does not change on an old arc, on a half disk of any radius.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.PrintedP5
open IGBlueprint IGBlueprint.Lib

/-- A limit at a point of an arc, with its two singular terms, read on the real segment of a half disk
whose closure is carried there. -/
theorem tendsto_half {F θ : ℂ → ℝ} {α β L δ : ℝ} {A : Set ℂ} {x0 : ℂ} (hδ : 0 < δ)
    (hl : Tendsto (fun z => F z - α * θ z - β * Real.log ‖z‖) (𝓝[ball x0 δ \ A] x0) (𝓝 L))
    (hθ : ContinuousOn θ (ball x0 δ)) (hθa : ∀ z ∈ ball x0 δ, ArgOf (θ z) z)
    {g G : ℂ → ℂ} {R x : ℝ} (hx : x ∈ Ioo (-R) R) (hg : ContinuousOn g (closure (halfDisk R)))
    (hG : ContinuousOn G (closure (halfDisk R)))
    (hexp : ∀ w ∈ closure (halfDisk R), Complex.exp (G w) = g w) (hgx : g x = x0)
    (hGx : (G x).im = θ x0) (hA : ∀ w ∈ halfDisk R, g w ∉ A) :
    Tendsto (fun w => F (g w) - α * (G w).im - β * (G w).re - L) (𝓝[IGBlueprint.H] (x : ℂ)) (𝓝 0) := by
  rw [← nhdsWithin_halfDisk' hx]
  have hmem : (x : ℂ) ∈ closure (halfDisk R) :=
    mem_closure_iff_nhdsWithin_neBot.2 (neBot_halfDisk' hx)
  have hgl : Tendsto g (𝓝[halfDisk R] (x : ℂ)) (𝓝 x0) := by
    rw [← hgx]
    exact (hg _ hmem).mono subset_closure
  have hGl : Tendsto G (𝓝[halfDisk R] (x : ℂ)) (𝓝 (G x)) := (hG _ hmem).mono subset_closure
  have hball : ∀ᶠ w in 𝓝[halfDisk R] (x : ℂ), g w ∈ ball x0 δ :=
    hgl.eventually (ball_mem_nhds _ hδ)
  have hgl' : Tendsto g (𝓝[halfDisk R] (x : ℂ)) (𝓝[ball x0 δ \ A] x0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hgl, ?_⟩
    filter_upwards [hball, self_mem_nhdsWithin] with w h1 h2
    exact ⟨h1, hA w h2⟩
  have h2 := (hl.comp hgl').sub_const L
  rw [sub_self] at h2
  have hθl : Tendsto (fun w => θ (g w)) (𝓝[halfDisk R] (x : ℂ)) (𝓝 (θ x0)) :=
    (hθ.continuousAt (ball_mem_nhds x0 hδ)).tendsto.comp hgl
  have hd : Tendsto (fun w => (G w).im - θ (g w)) (𝓝[halfDisk R] (x : ℂ)) (𝓝 0) := by
    have h3 := ((Complex.continuous_im.tendsto _).comp hGl).sub hθl
    rw [hGx, sub_self] at h3
    exact h3
  have hsmall : ∀ᶠ w in 𝓝[halfDisk R] (x : ℂ), dist ((G w).im - θ (g w)) 0 < 1 :=
    Metric.tendsto_nhds.1 hd 1 one_pos
  refine h2.congr' ?_
  filter_upwards [hball, hsmall, self_mem_nhdsWithin] with w h1 h3 h4
  have he : Complex.exp (G w) = g w := hexp w (subset_closure h4)
  have hn : ‖g w‖ = Real.exp (G w).re := by rw [← he, Complex.norm_exp]
  have hre : Real.log ‖g w‖ = (G w).re := by rw [hn, Real.log_exp]
  have hargw := (hθa _ h1).2
  have h5 : Complex.exp (((G w).im : ℂ) * Complex.I) = Complex.exp ((θ (g w) : ℂ) * Complex.I) := by
    have h6 : Complex.exp (G w) =
        (Real.exp (G w).re : ℂ) * Complex.exp (((G w).im : ℂ) * Complex.I) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
    have h7 : (Real.exp (G w).re : ℂ) * Complex.exp (((G w).im : ℂ) * Complex.I)
        = (Real.exp (G w).re : ℂ) * Complex.exp ((θ (g w) : ℂ) * Complex.I) := by
      rw [← h6, he, ← hn]
      exact hargw
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') h7
  obtain ⟨n, hn'⟩ := Complex.exp_eq_exp_iff_exists_int.1 h5
  have h8 : (G w).im - θ (g w) = n * (2 * π) := by
    have h9 := congrArg Complex.im hn'
    simp at h9
    linarith
  have h10 : n = 0 := by
    rw [Real.dist_eq, sub_zero, h8, abs_mul, abs_of_pos Real.two_pi_pos] at h3
    have h11 : |(n : ℝ)| < 1 := by
      by_contra h12
      have h13 : 1 * 1 ≤ |(n : ℝ)| * (2 * π) :=
        mul_le_mul (not_lt.1 h12) (by linarith [Real.pi_gt_three]) zero_le_one (abs_nonneg _)
      linarith
    have h14 : |n| < 1 := by exact_mod_cast h11
    exact Int.abs_lt_one_iff.1 h14
  have h15 : (G w).im = θ (g w) := by
    rw [h10, Int.cast_zero, zero_mul] at h8
    linarith
  simp only [Function.comp_apply]
  rw [hre, h15]

/-- The argument on a disk about a point which is not zero, with a given value at the centre. -/
theorem exists_argOf_ball {x0 : ℂ} (hx0 : x0 ≠ 0) {c : ℝ} (hc : ArgOf c x0) :
    ∃ θ : ℂ → ℝ, ContinuousOn θ (ball x0 ‖x0‖) ∧ (∀ z ∈ ball x0 ‖x0‖, ArgOf (θ z) z) ∧ θ x0 = c := by
  have hslit : ∀ z ∈ ball x0 ‖x0‖, z / x0 ∈ Complex.slitPlane := by
    intro z hz
    have h1 : ‖z / x0 - 1‖ < 1 := by
      rw [div_sub_one hx0, norm_div, div_lt_one (norm_pos_iff.2 hx0), ← dist_eq_norm]
      exact mem_ball.1 hz
    have h2 := Complex.mem_slitPlane_of_norm_lt_one h1
    rwa [add_sub_cancel] at h2
  refine ⟨fun z => c + (Complex.log (z / x0)).im, ?_, fun z hz => ?_, ?_⟩
  · refine continuousOn_const.add (Complex.continuous_im.comp_continuousOn ?_)
    exact (continuousOn_id.div_const x0).clog hslit
  · have hq : z / x0 ≠ 0 := Complex.slitPlane_ne_zero (hslit z hz)
    have hz0 : z ≠ 0 := fun h => hq (by rw [h, zero_div])
    refine ⟨hz0, ?_⟩
    have h1 : z = x0 * (z / x0) := by field_simp
    have h2 := Complex.norm_mul_exp_arg_mul_I (z / x0)
    have h3 := hc.2
    have h4 : ‖z‖ = ‖x0‖ * ‖z / x0‖ := by
      conv_lhs => rw [h1]
      rw [norm_mul]
    rw [h4]
    simp only [Complex.log_im]
    unfold cis at h3 ⊢
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul]
    conv_lhs => rw [h1, ← h2]
    conv_lhs => arg 1; rw [h3]
    ring
  · simp [div_self hx0]

/-- The mean does not change on an old arc: `mean_persist_to` on a half disk of radius `R`. -/
theorem mean_persist_half {p : Seed} (hp : p.good) {e : PlaneRay} {B : ℝ} (he : e.geometricTo B)
    {s t : ℝ} (hst : s < t) (htB : t ≤ B) (hco : e.coherentTo t) {f : ℂ → ℂ} {z0 : ℂ} {R : ℝ}
    (hR : 0 < R) (hfd : DifferentiableOn ℂ f (halfDisk R))
    (hfm : ∀ w ∈ halfDisk R, f w - z0 ∈ e.exterior t)
    {x0 δ : ℝ} (hδ : 0 < δ) (hsub : ball (x0 : ℂ) δ ∩ IGBlueprint.H ⊆ halfDisk R)
    (hI : Ioo (x0 - δ) (x0 + δ) ⊆ Ioo (-R) R) {τ : ℝ → ℝ} (hτ : ∀ x ∈ Ioo (x0 - δ) (x0 + δ), τ x ≤ s)
    (hlim : ∀ x ∈ Ioo (x0 - δ) (x0 + δ),
      Tendsto (fun w => f w - z0) (𝓝[halfDisk R] (x : ℂ)) (𝓝 (e.η (τ x))))
    (hne : ∀ u ∈ Icc s t, e.η (τ x0) ≠ e.η u)
    (hforce_s : e.inv s (cpt (-(e.V s))) ≠ pt (e.η (τ x0)))
    (hforce_t : e.inv t (cpt (-(e.V t))) ≠ pt (e.η (τ x0))) :
    Tendsto (fun w => e.mean p t (f w - z0) - e.mean p s (f w - z0))
      (𝓝[halfDisk R] (x0 : ℂ)) (𝓝 0) := by
  have hmul : ∀ w ∈ halfDisk 1, (R : ℂ) * w ∈ halfDisk R := by
    intro w hw
    refine ⟨?_, ?_⟩
    · show 0 < ((R : ℂ) * w).im
      rw [Complex.im_ofReal_mul]
      exact mul_pos hR (show 0 < w.im from hw.1)
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
      have := mem_ball_zero_iff.1 hw.2
      calc R * ‖w‖ < R * 1 := mul_lt_mul_of_pos_left this hR
        _ = R := mul_one R
  have hdiv : ∀ w ∈ halfDisk R, w / (R : ℂ) ∈ halfDisk 1 := by
    intro w hw
    refine ⟨?_, ?_⟩
    · show 0 < (w / (R : ℂ)).im
      rw [Complex.div_ofReal_im]
      exact div_pos (show 0 < w.im from hw.1) hR
    · rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_lt_one hR]
      exact mem_ball_zero_iff.1 hw.2
  have hRR : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  have hm : ∀ x : ℝ, Tendsto (fun w : ℂ => (R : ℂ) * w) (𝓝[halfDisk 1] (x : ℂ))
      (𝓝[halfDisk R] ((R * x : ℝ) : ℂ)) := by
    intro x
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · rw [Complex.ofReal_mul]
      exact ((continuous_const.mul continuous_id).tendsto _).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact hmul w hw
  have hIoo : ∀ x ∈ Ioo (x0 / R - δ / R) (x0 / R + δ / R), R * x ∈ Ioo (x0 - δ) (x0 + δ) := by
    intro x hx
    have h1 := mul_lt_mul_of_pos_left hx.1 hR
    have h2 := mul_lt_mul_of_pos_left hx.2 hR
    rw [mul_sub, mul_div_cancel₀ _ hR.ne', mul_div_cancel₀ _ hR.ne'] at h1
    rw [mul_add, mul_div_cancel₀ _ hR.ne', mul_div_cancel₀ _ hR.ne'] at h2
    exact ⟨h1, h2⟩
  have h0 : R * (x0 / R) = x0 := mul_div_cancel₀ _ hR.ne'
  have key := IGBlueprint.Lib.N27_5.mean_persist_to (p := p) hp he hst htB hco
    (f := fun w => f ((R : ℂ) * w)) (z0 := z0)
    (hfd.comp (differentiable_id.const_mul (R : ℂ)).differentiableOn hmul)
    (fun w hw => hfm _ (hmul w hw)) (x0 := x0 / R) (δ := δ / R) (div_pos hδ hR)
    (by
      rintro w ⟨hw, hwH⟩
      refine ⟨hwH, ?_⟩
      have h1 : (R : ℂ) * w ∈ ball (x0 : ℂ) δ ∩ IGBlueprint.H := by
        refine ⟨?_, ?_⟩
        · rw [mem_ball, dist_eq_norm] at hw ⊢
          have h2 : (R : ℂ) * w - (x0 : ℂ) = (R : ℂ) * (w - ((x0 / R : ℝ) : ℂ)) := by
            push_cast
            field_simp
          rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
          have := mul_lt_mul_of_pos_left hw hR
          rwa [mul_div_cancel₀ _ hR.ne'] at this
        · show 0 < ((R : ℂ) * w).im
          rw [Complex.im_ofReal_mul]
          exact mul_pos hR (show 0 < w.im from hwH)
      have h3 := hdiv _ (hsub h1)
      rw [mul_div_cancel_left₀ _ hRR] at h3
      exact h3.2)
    (by
      intro x hx
      have h1 := hI (hIoo x hx)
      refine ⟨?_, ?_⟩
      · by_contra h2
        have := mul_le_mul_of_nonneg_left (not_lt.1 h2) hR.le
        rw [mul_neg, mul_one] at this
        exact absurd h1.1 (not_lt.2 this)
      · by_contra h2
        have := mul_le_mul_of_nonneg_left (not_lt.1 h2) hR.le
        rw [mul_one] at this
        exact absurd h1.2 (not_lt.2 this))
    (τ := fun x => τ (R * x)) (fun x hx => hτ _ (hIoo x hx))
    (fun x hx => (hlim _ (hIoo x hx)).comp (hm x))
    (by simpa only [h0] using hne) (by simpa only [h0] using hforce_s)
    (by simpa only [h0] using hforce_t)
  have hd : Tendsto (fun w : ℂ => w / (R : ℂ)) (𝓝[halfDisk R] (x0 : ℂ))
      (𝓝[halfDisk 1] ((x0 / R : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · rw [Complex.ofReal_div]
      exact ((continuous_id.div_const (R : ℂ)).tendsto _).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact hdiv w hw
  refine (key.comp hd).congr fun w => ?_
  have h1 : (R : ℂ) * (w / (R : ℂ)) = w := mul_div_cancel₀ _ hRR
  simp only [Function.comp_apply, h1]

end IGBlueprint.PrintedP5
