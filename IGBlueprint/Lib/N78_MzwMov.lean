import IGBlueprint.Lib.N29_7FinArg
import IGBlueprint.Lib.N29_7FinOld
import IGBlueprint.Lib.N29_5FinLog

/-!
# Node 78.1, `PathFarStep`, 1: the argument seen from a point which comes from ∞

`c` is a path in the closed upper half plane on `[r₀, 1)` which tends to ∞. `exists_turn`: there is one continuous argument `Θ` of `c r₀ - z` for all `z` off the path, and at a
real point `p` it is the principal argument. Move the point `c r` along the path from ∞ to `c r₀`. Nothing about components is used.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N78_Mzw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin

/-- Two principal arguments in the closed upper half plane whose quotient is in the right half plane. -/
theorem arg_quot {z w : ℂ} (hz : 0 ≤ z.im) (hz0 : z ≠ 0) (hw : 0 ≤ w.im) (hw0 : w ≠ 0) (h : 0 < (z / w).re) : (z / w).arg = z.arg - w.arg := by
  obtain ⟨j, hj⟩ := N27_3Fin.argOf_diff (argOf_principal (div_ne_zero hz0 hw0)) (argOf_div (argOf_principal hz0) (argOf_principal hw0))
  have h1 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (.inl h))
  have h2 := Complex.arg_nonneg_iff.2 hz
  have h3 := Complex.arg_nonneg_iff.2 hw
  have h4 := Complex.arg_le_pi z
  have h5 := Complex.arg_le_pi w
  have hpi := Real.pi_pos
  unfold fullTurn at hj
  have h6 : (j : ℝ) < 1 := by nlinarith
  have h7 : (-1 : ℝ) < j := by nlinarith
  have h8 : j = 0 := by
    have a1 : j < 1 := by exact_mod_cast h6
    have a2 : -1 < j := by exact_mod_cast h7
    omega
  rw [h8] at hj
  push_cast at hj
  linarith

variable {c : ℝ → ℂ} {r₀ : ℝ}

/-- The argument of `c r - z` which is near the argument of `c r` when `r` is near `1`. -/
structure Tn (c : ℝ → ℂ) (r₀ : ℝ) (z : ℂ) (θ : ℝ → ℝ) : Prop where
  cont : ContinuousOn θ (Ico r₀ 1)
  arg : ∀ r ∈ Ico r₀ 1, ArgOf (θ r) (c r - z)
  far : Tendsto (fun r => θ r - (c r).arg) (𝓝[<] 1) (𝓝 0)

theorem quot_one (hinf : Tendsto (fun r => ‖c r‖) (𝓝[<] 1) atTop) (z v : ℂ) : Tendsto (fun r => (c r - z) / (c r - v)) (𝓝[<] 1) (𝓝 1) := by
  have h0 : Tendsto c (𝓝[<] 1) (Bornology.cobounded ℂ) := tendsto_norm_atTop_iff_cobounded.1 hinf
  have h1 : Tendsto (fun r => (c r - v)⁻¹) (𝓝[<] 1) (𝓝 0) := by
    refine Filter.tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.1 ?_)
    refine tendsto_atTop_mono (fun r => ?_) (tendsto_atTop_add_const_right _ (-‖v‖) hinf)
    have := norm_sub_norm_le (c r) v
    linarith
  have h2 : Tendsto (fun r => 1 + (v - z) * (c r - v)⁻¹) (𝓝[<] 1) (𝓝 1) := by simpa using (h1.const_mul (v - z)).const_add 1
  refine h2.congr' ?_
  filter_upwards [hinf.eventually (eventually_gt_atTop ‖v‖)] with r hr
  have h3 : c r - v ≠ 0 := fun h => by rw [sub_eq_zero.1 h] at hr; exact lt_irrefl _ hr
  field_simp; ring

theorem Tn.uniq (h : r₀ < 1) {z : ℂ} {θ θ' : ℝ → ℝ} (h1 : Tn c r₀ z θ) (h2 : Tn c r₀ z θ') : θ r₀ = θ' r₀ := by
  obtain ⟨j, hj⟩ := arg_const (S := Ico r₀ 1) isPreconnected_Ico h1.cont h2.cont h1.arg h2.arg
  have h3 : Tendsto (fun r => θ r - (c r).arg - (θ' r - (c r).arg)) (𝓝[<] 1) (𝓝 (0 - 0)) := h1.far.sub h2.far
  have h4 : (0 : ℝ) - 0 = j * (2 * π) := tendsto_nhds_unique h3 (tendsto_const_nhds.congr' (by
    filter_upwards [Ico_mem_nhdsLT h] with r hr
    rw [hj r hr]; ring))
  rw [hj r₀ ⟨le_rfl, h⟩, ← h4]; ring

theorem exists_tn (h : r₀ < 1) (hc : ContinuousOn c (Ico r₀ 1)) (him : ∀ r ∈ Ico r₀ 1, 0 ≤ (c r).im) (hinf : Tendsto (fun r => ‖c r‖) (𝓝[<] 1) atTop)
    {z : ℂ} (hz : ∀ r ∈ Ico r₀ 1, c r ≠ z) : ∃ θ, Tn c r₀ z θ := by
  have hm : MapsTo (fun r : ℝ => max r₀ r) (Iio 1) (Ico r₀ 1) := fun r hr => ⟨le_max_left _ _, max_lt h hr⟩
  obtain ⟨ℓ, hℓ, he⟩ := N29_5Fin.exists_log_convex (W := Iio (1 : ℝ)) (convex_Iio 1) isOpen_Iio ⟨0, mem_Iio.2 one_pos⟩ (q := fun r => c (max r₀ r) - z)
    ((hc.comp (by fun_prop) hm).sub continuousOn_const) fun r hr => sub_ne_zero.2 (hz _ (hm hr))
  have h1 : ∀ r ∈ Ico r₀ 1, ArgOf (ℓ r).im (c r - z) := fun r hr => by
    have h2 := he r hr.2
    simp only [max_eq_right hr.1] at h2
    rw [← h2]
    refine ⟨Complex.exp_ne_zero _, ?_⟩
    rw [cis, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  have hq := quot_one hinf z 0
  simp only [sub_zero] at hq
  have h3 : ∀ᶠ r in 𝓝[<] (1 : ℝ), 0 < ((c r - z) / c r).re ∧ c r ≠ 0 := by
    refine (((Complex.continuous_re.tendsto _).comp hq).eventually (lt_mem_nhds (by simp : (0 : ℝ) < (1 : ℂ).re))).and ?_
    filter_upwards [hinf.eventually (eventually_gt_atTop 0)] with r hr using norm_pos_iff.1 hr
  obtain ⟨r₁, h4, h5⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' h).1 h3
  have h4 : r₁ < 1 := h4
  have hs : Ioo (max r₀ r₁) 1 ⊆ Ico r₀ 1 := fun r hr => ⟨((le_max_left _ _).trans_lt hr.1).le, hr.2⟩
  have hs' : ∀ r ∈ Ioo (max r₀ r₁) 1, 0 < ((c r - z) / c r).re ∧ c r ≠ 0 := fun r hr => h5 ⟨(le_max_right _ _).trans_lt hr.1, hr.2⟩
  obtain ⟨j, hj⟩ := arg_const (S := Ioo (max r₀ r₁) 1) isPreconnected_Ioo (x := fun r => (ℓ r).im) (y := fun r => (c r).arg + ((c r - z) / c r).arg)
    (z := fun r => c r - z) (Complex.continuous_im.comp_continuousOn (hℓ.mono fun r hr => hr.2))
    ((contOn_arg.comp (hc.mono hs) fun r hr => ⟨him r (hs hr), (hs' r hr).2⟩).add fun r hr => ContinuousAt.comp_continuousWithinAt (g := Complex.arg)
      (Complex.continuousAt_arg (.inl (hs' r hr).1)) ((((hc.mono hs).sub continuousOn_const).div (hc.mono hs) fun r hr => (hs' r hr).2) r hr))
    (fun r hr => h1 r (hs hr)) fun r hr => by
      have h6 := N27_3Fin.argOf_mul (argOf_principal (hs' r hr).2) (argOf_principal (div_ne_zero (h1 r (hs hr)).1 (hs' r hr).2))
      rwa [mul_div_cancel₀ _ (hs' r hr).2] at h6
  refine ⟨fun r => (ℓ r).im - j * (2 * π), (Complex.continuous_im.comp_continuousOn (hℓ.mono fun r hr => hr.2)).sub continuousOn_const, fun r hr => ?_, ?_⟩
  · have := N27_3Fin.argOf_add_turn (h1 r hr) (-j)
    convert this using 1
    unfold fullTurn; push_cast; ring
  · have h7 := (Complex.continuousAt_arg (x := 1) (by simp)).tendsto.comp hq
    rw [Complex.arg_one] at h7
    refine h7.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (max_lt h h4)] with r hr
    show _ = (ℓ r).im - j * (2 * π) - (c r).arg
    rw [hj r hr]; simp only [Function.comp_apply]; ring

/-- The path stays away from a point off it. -/
theorem dist_pos' (h : r₀ < 1) (hc : ContinuousOn c (Ico r₀ 1)) (hinf : Tendsto (fun r => ‖c r‖) (𝓝[<] 1) atTop)
    {z : ℂ} (hz : ∀ r ∈ Ico r₀ 1, c r ≠ z) : ∃ d > 0, ∀ r ∈ Ico r₀ 1, d ≤ ‖c r - z‖ := by
  obtain ⟨r₁, h4, h5⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' h).1 (hinf.eventually (eventually_gt_atTop (‖z‖ + 1)))
  have h4 : r₁ < 1 := h4
  obtain ⟨r₂, h6, h7⟩ := exists_between (max_lt h h4)
  have hs : Icc r₀ r₂ ⊆ Ico r₀ 1 := fun r hr => ⟨hr.1, hr.2.trans_lt h7⟩
  obtain ⟨r, hr, hmin⟩ := isCompact_Icc.exists_isMinOn (s := Icc r₀ r₂) ⟨r₀, le_rfl, ((le_max_left _ _).trans_lt h6).le⟩ (((hc.mono hs).sub continuousOn_const).norm (f := fun r => c r - z))
  refine ⟨min 1 ‖c r - z‖, lt_min one_pos (norm_pos_iff.2 (sub_ne_zero.2 (hz r (hs hr)))), fun r' hr' => ?_⟩
  rcases le_or_gt r' r₂ with h8 | h8
  · exact (min_le_right _ _).trans (hmin (show r' ∈ Icc r₀ r₂ from ⟨hr'.1, h8⟩))
  · have h9 : ‖z‖ + 1 < ‖c r'‖ := h5 ⟨((le_max_right _ _).trans_lt h6).trans h8, hr'.2⟩
    have := norm_sub_norm_le (c r') z
    exact (min_le_left _ _).trans (by linarith)

/-- **The argument seen from a point which comes from ∞.** -/
theorem exists_turn (h : r₀ < 1) (hc : ContinuousOn c (Ico r₀ 1)) (him : ∀ r ∈ Ico r₀ 1, 0 ≤ (c r).im) (hinf : Tendsto (fun r => ‖c r‖) (𝓝[<] 1) atTop) :
    ∃ Θ : ℂ → ℝ, (∀ z, (∀ r ∈ Ico r₀ 1, c r ≠ z) → ContinuousAt Θ z ∧ ArgOf (Θ z) (c r₀ - z)) ∧
      ∀ p : ℝ, (∀ r ∈ Ico r₀ 1, c r ≠ p) → Θ p = (c r₀ - p).arg := by
  classical
  have ex : ∀ z, ∃ θ, (∀ r ∈ Ico r₀ 1, c r ≠ z) → Tn c r₀ z θ := fun z => by
    by_cases hz : ∀ r ∈ Ico r₀ 1, c r ≠ z
    · obtain ⟨θ, hθ⟩ := exists_tn h hc him hinf hz; exact ⟨θ, fun _ => hθ⟩
    · exact ⟨fun _ => 0, fun h => absurd h hz⟩
  choose θ hθ using ex
  have hr0 : r₀ ∈ Ico r₀ 1 := ⟨le_rfl, h⟩
  refine ⟨fun z => θ z r₀, fun z hz => ⟨?_, (hθ z hz).arg r₀ hr0⟩, fun p hp => ?_⟩
  · obtain ⟨d, hd, hdd⟩ := dist_pos' h hc hinf hz
    have hne : ∀ r ∈ Ico r₀ 1, c r - z ≠ 0 := fun r hr => sub_ne_zero.2 (hz r hr)
    have h1 : ∀ z' ∈ ball z d, ∀ r ∈ Ico r₀ 1, 0 < ((c r - z') / (c r - z)).re := fun z' hz' r hr => by
      have h2 : (c r - z') / (c r - z) = 1 - (z' - z) / (c r - z) := by have := hne r hr; field_simp; ring
      rw [mem_ball, dist_eq_norm] at hz'
      have h3 : ‖(z' - z) / (c r - z)‖ < 1 := by
        rw [norm_div, div_lt_one (hd.trans_le (hdd r hr))]; exact hz'.trans_le (hdd r hr)
      have h4 := (Complex.re_le_norm ((z' - z) / (c r - z))).trans_lt h3
      rw [h2, Complex.sub_re, Complex.one_re]; linarith
    have h5 : ∀ z' ∈ ball z d, θ z' r₀ = θ z r₀ + ((c r₀ - z') / (c r₀ - z)).arg := fun z' hz' => by
      have hn : ∀ r ∈ Ico r₀ 1, c r - z' ≠ 0 := fun r hr h0 => by
        have := h1 z' hz' r hr
        rw [h0, zero_div, Complex.zero_re] at this
        exact lt_irrefl _ this
      refine Tn.uniq h (hθ z' fun r hr => sub_ne_zero.1 (hn r hr)) (θ' := fun r => θ z r + ((c r - z') / (c r - z)).arg)
        ⟨(hθ z hz).cont.add fun r hr => ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (Complex.continuousAt_arg (.inl (h1 z' hz' r hr)))
          (((hc.sub continuousOn_const).div (hc.sub continuousOn_const) hne) r hr), fun r hr => ?_, ?_⟩
      · have h6 := N27_3Fin.argOf_mul ((hθ z hz).arg r hr) (argOf_principal (div_ne_zero (hn r hr) (hne r hr)))
        rwa [mul_div_cancel₀ _ (hne r hr)] at h6
      · have h7 := (hθ z hz).far.add ((Complex.continuousAt_arg (x := 1) (by simp)).tendsto.comp (quot_one hinf z' z))
        rw [Complex.arg_one, add_zero] at h7
        exact h7.congr fun r => by simp only [Function.comp_apply]; ring
    have h8 : ContinuousAt (fun z' => θ z r₀ + ((c r₀ - z') / (c r₀ - z)).arg) z :=
      continuousAt_const.add (ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg (.inl (h1 z (mem_ball_self hd) r₀ hr0)))
        ((continuousAt_const.sub continuousAt_id).div_const _))
    exact h8.congr (by filter_upwards [ball_mem_nhds z hd] with z' hz' using (h5 z' hz').symm)
  · have hn : ∀ r ∈ Ico r₀ 1, c r - p ≠ 0 := fun r hr => sub_ne_zero.2 (hp r hr)
    have hi : ∀ r ∈ Ico r₀ 1, 0 ≤ (c r - p).im := fun r hr => by simpa using him r hr
    refine Tn.uniq h (hθ p hp) (θ' := fun r => (c r - p).arg) ⟨contOn_arg.comp (hc.sub continuousOn_const) fun r hr => ⟨hi r hr, hn r hr⟩,
      fun r hr => argOf_principal (hn r hr), ?_⟩
    have hq := quot_one hinf p 0
    simp only [sub_zero] at hq
    have h7 := (Complex.continuousAt_arg (x := 1) (by simp)).tendsto.comp hq
    rw [Complex.arg_one] at h7
    refine h7.congr' ?_
    filter_upwards [Ico_mem_nhdsLT h, hinf.eventually (eventually_gt_atTop 0), ((Complex.continuous_re.tendsto _).comp hq).eventually (lt_mem_nhds (by simp : (0 : ℝ) < (1 : ℂ).re))]
      with r hr h8 h9
    exact arg_quot (hi r hr) (hn r hr) (him r hr) (norm_pos_iff.1 h8) h9

end IGBlueprint.Lib.N78_Mzw
