import IGBlueprint.Lib.N27_5BankCross
import IGBlueprint.Lib.N27_4_FlatReflect
import IGBlueprint.Lib.N79_1RingUnique
import IGBlueprint.Lib.N29_5FinLog

/-!
The mean of one ray at one time, read in a one-sided chart of its trace. The disk coordinate is
`exp (i P)` with `P` univalent and with positive derivative on the boundary interval, so the mean,
less the terms which come from the chart alone, tends at every boundary point to a constant plus
jumps at the preimages of the tip and of the force point only.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real Classical

namespace IGBlueprint.PrintedIV.P8d
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N27_5

theorem convex_halfDisk_one : Convex ℝ (halfDisk 1) :=
  (convex_halfSpace_im_gt 0).inter (convex_ball _ _)

theorem isOpen_halfDisk_one : IsOpen (halfDisk 1) := isOpen_halfDisk_face 1

theorem nonempty_halfDisk_one : (halfDisk 1).Nonempty := by
  refine ⟨(1/2 : ℝ) * I, ?_, ?_⟩
  · show 0 < ((1/2 : ℝ) * I : ℂ).im
    simp
  · rw [mem_ball_zero_iff, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs,
      abs_of_pos] <;> norm_num

/-- A nonvanishing holomorphic function on the half disk has a holomorphic logarithm. -/
theorem exists_holo_log {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q (halfDisk 1))
    (hq0 : ∀ w ∈ halfDisk 1, q w ≠ 0) :
    ∃ l : ℂ → ℂ, DifferentiableOn ℂ l (halfDisk 1) ∧ ∀ w ∈ halfDisk 1, exp (l w) = q w := by
  obtain ⟨l, hlc, hle⟩ := N29_5Fin.exists_log_convex convex_halfDisk_one isOpen_halfDisk_one
    nonempty_halfDisk_one hq.continuousOn hq0
  refine ⟨l, fun w hw => ?_, hle⟩
  have hN := isOpen_halfDisk_one.mem_nhds hw
  have hcont : ContinuousAt l w := hlc.continuousAt hN
  have hqat : DifferentiableAt ℂ q w := hq.differentiableAt hN
  set k : ℂ → ℂ := fun v => l w + log (q v / q w) with hk
  have hkd : DifferentiableAt ℂ k w := by
    refine ((hqat.div_const _).clog ?_).const_add _
    rw [div_self (hq0 w hw)]; exact one_mem_slitPlane
  have heq : l =ᶠ[𝓝 w] k := by
    have him : ∀ᶠ v in 𝓝 w, (l v - l w).im ∈ Ioo (-π) π := by
      have h1 : Tendsto (fun v => (l v - l w).im) (𝓝 w) (𝓝 0) := by
        have h2 := continuous_im.continuousAt.tendsto.comp
          (hcont.tendsto.sub (tendsto_const_nhds (x := l w)))
        rw [sub_self, zero_im] at h2
        exact h2
      exact h1.eventually (Ioo_mem_nhds (by linarith [Real.pi_pos]) Real.pi_pos)
    filter_upwards [hN, him] with v hv hvi
    have h3 : q v / q w = exp (l v - l w) := by rw [exp_sub, hle v hv, hle w hw]
    rw [hk]; dsimp only
    rw [h3, log_exp hvi.1 hvi.2.le, add_sub_cancel]
  exact (hkd.congr_of_eventuallyEq heq).differentiableWithinAt

/-- A continuous function on the half disk whose exponential is constant is a constant. -/
theorem eq_const_of_exp {d : ℂ → ℂ} (hd : ContinuousOn d (halfDisk 1)) {c : ℂ}
    (hc : ∀ w ∈ halfDisk 1, exp (d w) = exp c) :
    ∃ k : ℤ, ∀ w ∈ halfDisk 1, d w = c + k * (2 * π * I) := by
  obtain ⟨w0, hw0⟩ := nonempty_halfDisk_one
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 (hc w0 hw0)
  refine ⟨k, fun w hw => ?_⟩
  set n : ℂ → ℝ := fun v => (d v - c).im / (2 * π) with hn
  have hint : ∀ v ∈ halfDisk 1, ∃ m : ℤ, d v = c + m * (2 * π * I) :=
    fun v hv => exp_eq_exp_iff_exists_int.1 (hc v hv)
  have hnm : ∀ (v : ℂ) (m : ℤ), d v = c + m * (2 * π * I) → n v = m := by
    intro v m hm
    have h2 : (2:ℝ) * π ≠ 0 := Real.two_pi_pos.ne'
    have h3 : (d v - c).im = m * (2 * π) := by
      rw [hm, add_sub_cancel_left]; simp
    rw [hn]; dsimp only; rw [h3, mul_div_cancel_right₀ _ h2]
  have hnc : ContinuousOn n (halfDisk 1) :=
    (continuous_im.comp_continuousOn (hd.sub continuousOn_const)).div_const _
  have hconst : n w = n w0 := by
    by_contra hne
    obtain ⟨m, hm⟩ := hint w hw
    have h1 := hnm w m hm
    have h0 := hnm w0 k hk
    have hmk : m ≠ k := fun h => hne (by rw [h1, h0, h])
    have himg := convex_halfDisk_one.isPreconnected.image n hnc
    have hord := himg.ordConnected
    have hmid : ∃ y ∈ halfDisk 1, n y = (k:ℝ) + 1/2 ∨ n y = (k:ℝ) - 1/2 := by
      rcases lt_or_gt_of_ne hmk with hlt | hgt
      · have h4 : (m:ℝ) ≤ (k:ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        have h5 : (k:ℝ) - 1/2 ∈ n '' halfDisk 1 :=
          hord.out (mem_image_of_mem n hw) (mem_image_of_mem n hw0)
            ⟨by rw [h1]; linarith, by rw [h0]; linarith⟩
        obtain ⟨y, hy, hy'⟩ := h5
        exact ⟨y, hy, Or.inr hy'⟩
      · have h4 : (k:ℝ) + 1 ≤ (m:ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
        have h5 : (k:ℝ) + 1/2 ∈ n '' halfDisk 1 :=
          hord.out (mem_image_of_mem n hw0) (mem_image_of_mem n hw)
            ⟨by rw [h0]; linarith, by rw [h1]; linarith⟩
        obtain ⟨y, hy, hy'⟩ := h5
        exact ⟨y, hy, Or.inl hy'⟩
    obtain ⟨y, hy, hy'⟩ := hmid
    obtain ⟨j, hj⟩ := hint y hy
    have h6 := hnm y j hj
    rw [h6] at hy'
    rcases hy' with h7 | h7
    · have h8 : ((2 * j : ℤ) : ℝ) = ((2 * k + 1 : ℤ) : ℝ) := by push_cast; linarith
      have h9 : 2 * j = 2 * k + 1 := by exact_mod_cast h8
      omega
    · have h8 : ((2 * j : ℤ) : ℝ) = ((2 * k - 1 : ℤ) : ℝ) := by push_cast; linarith
      have h9 : 2 * j = 2 * k - 1 := by exact_mod_cast h8
      omega
  obtain ⟨m, hm⟩ := hint w hw
  have h1 := hnm w m hm
  have h0 := hnm w0 k hk
  have : (m:ℝ) = (k:ℝ) := by rw [← h1, ← h0, hconst]
  rw [hm, show m = k by exact_mod_cast this]

/-- The disk coordinate of a chart at one time. -/
structure ChartCoord (e : PlaneRay) (u : ℝ) (f : ℂ → ℂ) (z0 : ℂ) (P : ℂ → ℂ) (θ : ℝ → ℝ) :
    Prop where
  diff : DifferentiableOn ℂ P (halfDisk 1)
  coord : ∀ w ∈ halfDisk 1, e.jCoord u (f w - z0) = exp (I * P w)
  der : ∀ w ∈ halfDisk 1, deriv P w ≠ 0
  cont : ContinuousOn θ (Ioo (-1) 1)
  mono : StrictMonoOn θ (Ioo (-1) 1)
  lim : ∀ x ∈ Ioo (-1 : ℝ) 1, Tendsto P (𝓝[halfDisk 1] (x : ℂ)) (𝓝 (θ x))
  arg : ∀ x ∈ Ioo (-1 : ℝ) 1,
    ∃ d : ℝ, 0 < d ∧ Tendsto (deriv P) (𝓝[halfDisk 1] (x : ℂ)) (𝓝 d)
  point : ∀ x ∈ Ioo (-1 : ℝ) 1, ∀ y : ℂ,
    Tendsto (fun w => f w - z0) (𝓝[halfDisk 1] (x : ℂ)) (𝓝 y) → e.inv u (pt (cis (θ x))) = pt y

theorem chart_coord {e : PlaneRay} {u : ℝ} (hu : reciprocalDisk (e.trace u) u (e.inv u))
    {f : ℂ → ℂ} {z0 : ℂ} (hfd : DifferentiableOn ℂ f (halfDisk 1)) (hfi : InjOn f (halfDisk 1))
    (hfm : ∀ w ∈ halfDisk 1, f w - z0 ∈ e.exterior u)
    (hnear : ∀ x ∈ Ioo (-1 : ℝ) 1, ∃ y, y ∉ e.exterior u ∧
      Tendsto (fun w => f w - z0) (𝓝[halfDisk 1] (x : ℂ)) (𝓝 y)) :
    ∃ (P : ℂ → ℂ) (θ : ℝ → ℝ), ChartCoord e u f z0 P θ := by
  set F : ℂ → ℂ := fun w => e.jCoord u (f w - z0) with hF
  have hFd : DifferentiableOn ℂ F (halfDisk 1) := by
    intro w hw
    have h1 : DifferentiableAt ℂ (fun w => f w - z0) w :=
      (hfd.differentiableAt (isOpen_halfDisk_one.mem_nhds hw)).sub_const _
    exact ((hasDerivAt_jCoord hu (hfm w hw)).differentiableAt.comp w h1).differentiableWithinAt
  have hF0 : ∀ w ∈ halfDisk 1, F w ≠ 0 := fun w hw => (jCoord_mem hu (hfm w hw)).2
  obtain ⟨l, hld, hle⟩ := exists_holo_log hFd hF0
  set P : ℂ → ℂ := fun w => -I * l w with hP
  have hPd : DifferentiableOn ℂ P (halfDisk 1) := hld.const_mul _
  have hIP : ∀ w, I * P w = l w := fun w => by
    rw [hP]; dsimp only; rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
  have hco : ∀ w ∈ halfDisk 1, F w = exp (I * P w) := fun w hw => by rw [hIP, hle w hw]
  have hPi : InjOn P (halfDisk 1) := by
    intro a ha b hb hab
    have h1 : F a = F b := by rw [hco a ha, hco b hb, hab]
    have h2 := congrArg (chart (e.inv u)) h1
    rw [show F a = e.jCoord u (f a - z0) from rfl, show F b = e.jCoord u (f b - z0) from rfl,
      chart_jCoord hu (hfm a ha), chart_jCoord hu (hfm b hb)] at h2
    exact hfi ha hb (sub_left_injective h2)
  have hPH : ∀ w ∈ halfDisk 1, 0 < (P w).im := by
    intro w hw
    have h1 : ‖F w‖ < 1 := by
      have := (jCoord_mem hu (hfm w hw)).1
      simpa using this
    have h2 : ‖F w‖ = Real.exp (-(P w).im) := by
      rw [hco w hw, norm_exp]; congr 1; simp
    rw [h2, Real.exp_lt_one_iff] at h1
    linarith
  -- the limit of the imaginary part
  have hcl : ∀ x ∈ Ioo (-1 : ℝ) 1, ∀ y : ℂ,
      Tendsto (fun w => f w - z0) (𝓝[halfDisk 1] (x : ℂ)) (𝓝 y) →
      ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ e.inv u (pt ζ) = pt y ∧ Tendsto F (𝓝[halfDisk 1] (x : ℂ)) (𝓝 ζ) := by
    intro x hx y hy
    set δ : ℝ := (1 - |x|) / 2 with hδ
    have hx1 : |x| < 1 := abs_lt.2 hx
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    have hsub : ball (x : ℂ) δ ∩ IGBlueprint.H ⊆ halfDisk 1 := by
      rintro w ⟨hw, hwH⟩
      refine ⟨hwH, ball_subset_ball' ?_ hw⟩
      rw [dist_zero_right, norm_real, Real.norm_eq_abs, hδ]
      linarith
    have hI : Ioo (x - δ) (x + δ) ⊆ Ioo (-1 : ℝ) 1 := by
      intro a ha
      have h1 := neg_abs_le x
      have h2 := le_abs_self x
      exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
    obtain ⟨ζ, h1, h2, h3⟩ := coord_limit hu hfd hfm hδ0 hsub hI (fun a ha => hnear a (hI ha)) hy
    exact ⟨ζ, h1, h2, h3.mono_right nhdsWithin_le_nhds⟩
  have him : ∀ x ∈ Ioo (-1 : ℝ) 1,
      Tendsto (fun w => (P w).im) (𝓝[halfDisk 1] (x : ℂ)) (𝓝 0) := by
    intro x hx
    obtain ⟨y, -, hy⟩ := hnear x hx
    obtain ⟨ζ, hζ, -, hlim⟩ := hcl x hx y hy
    have h1 : Tendsto (fun w => -Real.log ‖F w‖) (𝓝[halfDisk 1] (x : ℂ)) (𝓝 0) := by
      have h2 := (continuous_norm.tendsto ζ).comp hlim
      rw [hζ] at h2
      have := ((Real.continuousAt_log one_ne_zero).tendsto.comp h2).neg
      simpa [Function.comp_def] using this
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have h2 : ‖F w‖ = Real.exp (-(P w).im) := by
      rw [hco w hw, norm_exp]; congr 1; simp
    rw [h2, Real.log_exp, neg_neg]
  -- reflection at each boundary point
  have hloc : ∀ x0 ∈ Ioo (-1 : ℝ) 1, ∃ (c : ℝ) (G : ℂ → ℂ), 0 < c ∧
      DifferentiableOn ℂ G (ball 0 4) ∧
      (∀ w : ℂ, w ∈ halfDisk 4 → (x0:ℂ) + c * w ∈ halfDisk 1 ∧ G w = P ((x0:ℂ) + c * w)) ∧
      (∀ a ∈ Ioo (-4 : ℝ) 4, (G a).im = 0 ∧ ∃ d : ℝ, 0 < d ∧ deriv G (a : ℂ) = (d : ℂ)) := by
    intro x0 hx0
    have hx1 : |x0| < 1 := abs_lt.2 hx0
    set c : ℝ := (1 - |x0|) / 8 with hc
    have hc0 : 0 < c := by rw [hc]; linarith
    have hin : ∀ w : ℂ, ‖w‖ < 4 → 0 < w.im → (x0:ℂ) + c * w ∈ halfDisk 1 := by
      intro w hw hwi
      refine ⟨?_, ?_⟩
      · show 0 < ((x0:ℂ) + c * w).im
        simpa using mul_pos hc0 hwi
      · rw [mem_ball_zero_iff]
        have h1 : ‖(c:ℂ) * w‖ ≤ c * 4 := by
          rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hc0]
          exact mul_le_mul_of_nonneg_left hw.le hc0.le
        have h2 := norm_add_le (x0:ℂ) (c * w)
        rw [norm_real, Real.norm_eq_abs] at h2
        rw [hc] at h1 h2 ⊢
        linarith
    have hmaps : ∀ w ∈ halfDisk 4, (x0:ℂ) + c * w ∈ halfDisk 1 := fun w hw =>
      hin w (mem_ball_zero_iff.1 hw.2) hw.1
    set g : ℂ → ℂ := fun w => P ((x0:ℂ) + c * w) with hg
    have hgd : DifferentiableOn ℂ g (halfDisk 4) :=
      hPd.comp (by fun_prop : Differentiable ℂ fun w : ℂ => (x0:ℂ) + c * w).differentiableOn
        hmaps
    have hgi : InjOn g (halfDisk 4) := by
      intro a ha b hb hab
      have h1 := hPi (hmaps a ha) (hmaps b hb) hab
      exact mul_left_cancel₀ (ofReal_ne_zero.2 hc0.ne') (add_left_cancel h1)
    have hgH : MapsTo g (halfDisk 4) H := fun w hw => hPH _ (hmaps w hw)
    have hgl : ∀ a : ℝ, (a : ℂ) ∈ ball (0 : ℂ) 4 →
        Tendsto (fun z => (g z).im) (𝓝[H] (a : ℂ)) (𝓝 0) := by
      intro a ha
      have ha4 : |a| < 4 := by simpa using ha
      have haI : x0 + c * a ∈ Ioo (-1 : ℝ) 1 := by
        have h1 := neg_abs_le x0
        have h2 := le_abs_self x0
        have h3 := neg_abs_le a
        have h4 := le_abs_self a
        have h5 : c * a < 4 * c := by nlinarith
        have h6 : -(4 * c) < c * a := by nlinarith
        rw [hc] at h5 h6 ⊢
        exact ⟨by linarith, by linarith⟩
      have h1 : Tendsto (fun z : ℂ => (x0:ℂ) + c * z) (𝓝[H] (a : ℂ))
          (𝓝[halfDisk 1] ((x0 + c * a : ℝ) : ℂ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h2 : Continuous fun z : ℂ => (x0:ℂ) + c * z := by fun_prop
          have h3 := h2.tendsto (a:ℂ)
          rw [show (x0:ℂ) + c * (a:ℂ) = ((x0 + c * a : ℝ) : ℂ) by push_cast; ring] at h3
          exact h3.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin,
            mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds ha)] with z hz hz4
          exact hin z (mem_ball_zero_iff.1 hz4) hz
      exact (him _ haI).comp h1
    obtain ⟨G, hGd, hGg, hGr, hGder, -, -⟩ := N27_4.flat_reflect hgd hgi hgH hgl
    exact ⟨c, G, hc0, hGd, fun w hw => ⟨hmaps w hw, hGg hw⟩, fun a ha => ⟨hGr a ha, hGder a ha⟩⟩
  -- the boundary function
  set θ : ℝ → ℝ := fun x => (limUnder (𝓝[halfDisk 1] (x : ℂ)) P).re with hθ
  have hθloc : ∀ x0 ∈ Ioo (-1 : ℝ) 1, ∃ (c : ℝ) (G : ℂ → ℂ), 0 < c ∧
      ∀ x : ℝ, |x - x0| < c → x ∈ Ioo (-1 : ℝ) 1 →
        Tendsto P (𝓝[halfDisk 1] (x : ℂ)) (𝓝 (θ x)) ∧ θ x = (G (((x - x0) / c : ℝ) : ℂ)).re ∧
        (∃ d : ℝ, 0 < d ∧ deriv G (((x - x0) / c : ℝ) : ℂ) = (d : ℂ) ∧
          Tendsto (deriv P) (𝓝[halfDisk 1] (x : ℂ)) (𝓝 ((d / c : ℝ) : ℂ))) ∧
        DifferentiableAt ℂ G (((x - x0) / c : ℝ) : ℂ) := by
    intro x0 hx0
    obtain ⟨c, G, hc0, hGd, hGg, hGr⟩ := hloc x0 hx0
    refine ⟨c, G, hc0, fun x hx hxI => ?_⟩
    set a : ℝ := (x - x0) / c with ha
    have hcc : (c:ℂ) ≠ 0 := ofReal_ne_zero.2 hc0.ne'
    have ha1 : |a| < 1 := by
      rw [ha, abs_div, abs_of_pos hc0, div_lt_one hc0]; exact hx
    have ha4 : a ∈ Ioo (-4 : ℝ) 4 :=
      ⟨by linarith [neg_abs_le a], by linarith [le_abs_self a]⟩
    have haball : (a:ℂ) ∈ ball (0:ℂ) 4 := by
      rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs]; linarith
    set k : ℂ → ℂ := fun w => (w - x0) / c with hk
    have hkx : k x = (a:ℂ) := by rw [hk, ha]; push_cast; ring
    have hkc : Continuous k := by rw [hk]; fun_prop
    have hkt : Tendsto k (𝓝 (x:ℂ)) (𝓝 (a:ℂ)) := hkx ▸ hkc.tendsto (x:ℂ)
    have hev : ∀ᶠ w in 𝓝 (x:ℂ), 0 < w.im → k w ∈ halfDisk 4 := by
      filter_upwards [hkt (isOpen_ball.mem_nhds haball)] with w hw hwi
      refine ⟨?_, hw⟩
      show 0 < ((w - x0) / (c:ℂ)).im
      rw [div_ofReal_im, sub_im, ofReal_im, sub_zero]
      exact div_pos hwi hc0
    have hback : ∀ w : ℂ, (x0:ℂ) + c * k w = w := fun w => by
      rw [hk]; dsimp only; rw [mul_div_cancel₀ _ hcc, add_sub_cancel]
    have hPG : ∀ᶠ w in 𝓝[halfDisk 1] (x : ℂ), P w = G (k w) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds hev, self_mem_nhdsWithin] with w h1 h2
      rw [(hGg _ (h1 h2.1)).2, hback]
    have hGat : DifferentiableAt ℂ G (a:ℂ) := hGd.differentiableAt (isOpen_ball.mem_nhds haball)
    have hlimG : Tendsto P (𝓝[halfDisk 1] (x : ℂ)) (𝓝 (G a)) := by
      refine Tendsto.congr' (hPG.mono fun _ h => h.symm) ?_
      exact (hGat.continuousAt.tendsto.comp hkt).mono_left nhdsWithin_le_nhds
    have := neBot_halfDisk_one hxI
    have hθx : θ x = (G a).re := by
      rw [hθ]; dsimp only; rw [hlimG.limUnder_eq]
    have hreal : G a = ((θ x : ℝ) : ℂ) := by
      apply Complex.ext
      · rw [hθx, ofReal_re]
      · rw [ofReal_im, (hGr a ha4).1]
    obtain ⟨d, hd0, hd⟩ := (hGr a ha4).2
    refine ⟨hreal ▸ hlimG, hθx, ⟨d, hd0, hd, ?_⟩, hGat⟩
    have hderG : ContinuousAt (deriv G) (a:ℂ) :=
      ((hGd.deriv isOpen_ball).continuousOn).continuousAt (isOpen_ball.mem_nhds haball)
    have h1 : Tendsto (fun w => deriv G (k w) / c) (𝓝[halfDisk 1] (x : ℂ))
        (𝓝 ((d / c : ℝ) : ℂ)) := by
      have h2 := ((hderG.tendsto.comp hkt).div_const (c:ℂ))
      rw [hd] at h2
      rw [ofReal_div]
      exact h2.mono_left nhdsWithin_le_nhds
    refine h1.congr' ?_
    have hev' : ∀ᶠ w in 𝓝[halfDisk 1] (x : ℂ), ∀ᶠ v in 𝓝 w, P v = G (k v) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_eventually_nhds.2 hev),
        self_mem_nhdsWithin] with w h1 h2
      filter_upwards [h1, isOpen_halfDisk_one.mem_nhds h2] with v h3 h4
      rw [(hGg _ (h3 h4.1)).2, hback]
    filter_upwards [hev', mem_nhdsWithin_of_mem_nhds (hkt (isOpen_ball.mem_nhds haball))]
      with w h2 h3
    have h4 : HasDerivAt k (c:ℂ)⁻¹ w := by
      have := ((hasDerivAt_id w).sub_const (x0:ℂ)).div_const (c:ℂ)
      simpa [hk, one_div] using this
    have h5 : HasDerivAt (fun v => G (k v)) (deriv G (k w) * (c:ℂ)⁻¹) w :=
      (hGd.differentiableAt (isOpen_ball.mem_nhds h3)).hasDerivAt.comp w h4
    rw [(EventuallyEq.deriv_eq h2), h5.deriv, div_eq_mul_inv]
  have hθd : ∀ x0 ∈ Ioo (-1 : ℝ) 1, ∃ d : ℝ, 0 < d ∧ HasDerivAt θ d x0 := by
    intro x0 hx0
    obtain ⟨c, G, hc0, hG⟩ := hθloc x0 hx0
    obtain ⟨-, -, ⟨d, hd0, hd, -⟩, hGat⟩ := hG x0 (by simpa using hc0) hx0
    rw [sub_self, zero_div] at hd hGat
    have h1 : HasDerivAt (fun x : ℝ => G (((x - x0) / c : ℝ) : ℂ)) ((d:ℂ) * (c:ℂ)⁻¹) x0 := by
      have h2 : HasDerivAt (fun z : ℂ => G ((z - x0) / c)) ((d:ℂ) * (c:ℂ)⁻¹) (x0:ℂ) := by
        have h3 : HasDerivAt (fun z : ℂ => (z - x0) / c) (c:ℂ)⁻¹ (x0:ℂ) := by
          have := ((hasDerivAt_id (x0:ℂ)).sub_const (x0:ℂ)).div_const (c:ℂ)
          simpa [one_div] using this
        have h4 : HasDerivAt G (d:ℂ) (((x0:ℂ) - x0) / c) := by
          rw [sub_self, zero_div, ← hd, ← ofReal_zero]; exact hGat.hasDerivAt
        exact h4.comp (x0:ℂ) h3
      have := h2.comp_ofReal
      simpa only [ofReal_div, ofReal_sub] using this
    have h5 := reCLM.hasFDerivAt.comp_hasDerivAt x0 h1
    refine ⟨d / c, div_pos hd0 hc0, ?_⟩
    have h6 : reCLM ((d:ℂ) * (c:ℂ)⁻¹) = d / c := by
      rw [reCLM_apply, ← ofReal_inv, ← ofReal_mul, ofReal_re, div_eq_mul_inv]
    rw [h6] at h5
    refine h5.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (by linarith : x0 - c < x0) (by linarith : x0 < x0 + c),
      Ioo_mem_nhds hx0.1 hx0.2] with x h7 h8
    have := (hG x (abs_lt.2 ⟨by linarith [h7.1], by linarith [h7.2]⟩) h8).2.1
    simpa [Function.comp_def, reCLM_apply] using this
  have hθc : ContinuousOn θ (Ioo (-1) 1) := fun x hx => by
    obtain ⟨d, -, hd⟩ := hθd x hx
    exact hd.continuousAt.continuousWithinAt
  have hθm : StrictMonoOn θ (Ioo (-1) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) hθc fun x hx => ?_
    rw [interior_Ioo] at hx
    obtain ⟨d, hd0, hd⟩ := hθd x hx
    rw [hd.deriv]; exact hd0
  have hlimθ : ∀ x ∈ Ioo (-1 : ℝ) 1, Tendsto P (𝓝[halfDisk 1] (x : ℂ)) (𝓝 (θ x)) ∧
      ∃ d : ℝ, 0 < d ∧ Tendsto (deriv P) (𝓝[halfDisk 1] (x : ℂ)) (𝓝 d) := by
    intro x hx
    obtain ⟨c, G, hc0, hG⟩ := hθloc x hx
    obtain ⟨h1, -, ⟨d, hd0, -, h2⟩, -⟩ := hG x (by simpa using hc0) hx
    exact ⟨h1, d / c, div_pos hd0 hc0, h2⟩
  refine ⟨P, θ, hPd, hco, fun w hw => N79_1Ring.deriv_ne_zero_of_injOn isOpen_halfDisk_one
    hPd hPi hw, hθc, hθm, fun x hx => (hlimθ x hx).1, fun x hx => (hlimθ x hx).2,
    fun x hx y hy => ?_⟩
  obtain ⟨ζ, -, h1, h2⟩ := hcl x hx y hy
  have := neBot_halfDisk_one hx
  have h3 : Tendsto F (𝓝[halfDisk 1] (x : ℂ)) (𝓝 (cis (θ x))) := by
    have h4 := (continuous_exp.tendsto _).comp (((hlimθ x hx).1).const_mul I)
    rw [show exp (I * (θ x : ℂ)) = cis (θ x) by rw [cis, mul_comm]] at h4
    refine h4.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (hco w hw).symm
  rw [tendsto_nhds_unique h3 h2]
  exact h1

end IGBlueprint.PrintedIV.P8d
