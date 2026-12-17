import IGBlueprint.Lib.N6_3Launch

/-!
# Node 6.3: the argument branch of the Loewner launch

`argL W T y = Im log f_T'(u) + 2 arg u - 2 arg f_T(u)` with `u = -y⁻¹` is a continuous branch of
`arg hc'` on the open half disk (`lift_argL`), it tends to `0` at every point of the real
diameter (`tendsto_argL_ne`, `tendsto_argL_zero`), and the launch `chartLaunch` is valid on the
half-disk nest (`chartLaunch_valid`) and keeps signs (`chartLaunch_sign`). So every clause of
`SemiLaunch` but the measurability and the stub clause holds (`semiLaunch_of_chart`).
-/

noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal Interval

namespace IGBlueprint.Lib.N6_3Arg

open IGBlueprint N6_3Launch
open QuantumZipper (fwdMap fwdHull IsForwardSol logDerivFwd)

variable {W : ℝ → ℝ} {T : ℝ}

/-- The argument branch of `hc W T`. -/
def argL (W : ℝ → ℝ) (T : ℝ) (y : ℂ) : ℝ :=
  (logDerivFwd W T (-y⁻¹)).im + 2 * (-y⁻¹).arg - 2 * (fwdMap W T (-y⁻¹)).arg

theorem argOf_mul {s : ℝ} (hs : 0 < s) (a : ℝ) : ArgOf a ((s : ℂ) * cis a) := by
  have hc : ‖cis a‖ = 1 := Complex.norm_exp_ofReal_mul_I a
  refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 hs.ne') (Complex.exp_ne_zero _), ?_⟩
  rw [norm_mul, hc, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]

theorem exp_mul_div (L u v : ℂ) (hu : u ≠ 0) (hv : v ≠ 0) :
    Complex.exp L * u ^ 2 / v ^ 2 =
      ((Real.exp L.re * ‖u‖ ^ 2 / ‖v‖ ^ 2 : ℝ) : ℂ) * cis (L.im + 2 * u.arg - 2 * v.arg) := by
  have h1 : cis (L.im + 2 * u.arg - 2 * v.arg) =
      Complex.exp (L.im * Complex.I) * Complex.exp (u.arg * Complex.I) ^ 2 /
        Complex.exp (v.arg * Complex.I) ^ 2 := by
    rw [cis, show ((L.im + 2 * u.arg - 2 * v.arg : ℝ) : ℂ) * Complex.I =
      L.im * Complex.I + (u.arg * Complex.I + u.arg * Complex.I) -
        (v.arg * Complex.I + v.arg * Complex.I) by push_cast; ring,
      Complex.exp_sub, Complex.exp_add, Complex.exp_add, Complex.exp_add]
    ring
  have h2 : Complex.exp L = (Real.exp L.re : ℂ) * Complex.exp (L.im * Complex.I) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    conv_lhs => rw [← Complex.re_add_im L]
  have hu' := Complex.norm_mul_exp_arg_mul_I u
  have hv' := Complex.norm_mul_exp_arg_mul_I v
  have hnu : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hu)
  have hnv : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hv)
  have hev : Complex.exp (v.arg * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  rw [h1, h2]
  conv_lhs => rw [← hu', ← hv']
  push_cast
  field_simp

theorem continuousAt_logDerivFwd (hW : Continuous W) (hT : 0 ≤ T) {z : ℂ}
    (hz : z ∈ QuantumZipper.H \ fwdHull W T) : ContinuousAt (logDerivFwd W T) z := by
  obtain ⟨ε, hε, K, hK⟩ := InteractingSLE.norm_logDerivFwd_sub_le hW hT hz
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hg : Tendsto (fun w => ‖w - z‖ * K) (𝓝 z) (𝓝 0) := by
    have : Tendsto (fun w : ℂ => ‖w - z‖ * K) (𝓝 z) (𝓝 (‖z - z‖ * K)) :=
      ((continuous_id.sub continuous_const).norm.mul continuous_const).tendsto z
    rwa [sub_self, norm_zero, zero_mul] at this
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hg
  filter_upwards [ball_mem_nhds z hε] with w hw
  exact hK w (by rwa [mem_ball, dist_eq_norm] at hw)

section Chart

variable (hW : Continuous W) (hW0 : W 0 = 0) (hT : 0 < T) {M r : ℝ} (hg : Good W T M r)

include hW hT hg in
theorem argOf_deriv {y : ℂ} (hy : y ∈ halfDisk r) :
    ArgOf (argL W T y) (deriv (hc W T) y) := by
  have hy0 := ne_zero_of_halfDisk hy
  have hu : -y⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hy0)
  have hf0 := fwdMap_ne hg hy0 (mem_K_of_halfDisk hy)
  rw [(hasDerivAt_hc hW hT hg hy).deriv, exp_mul_div _ _ _ hu hf0]
  exact argOf_mul (div_pos (mul_pos (Real.exp_pos _) (pow_pos (norm_pos_iff.2 hu) 2))
    (pow_pos (norm_pos_iff.2 hf0) 2)) _

include hW hW0 hT hg in
theorem continuousOn_argL : ContinuousOn (argL W T) (halfDisk r) := by
  intro y hy
  have hy0 := ne_zero_of_halfDisk hy
  have hmem := neg_inv_mem hW hT hg hy
  have hfar := (hg.2.2 y hy0 (mem_K_of_halfDisk hy).2).1
  have hi : ContinuousAt (fun z : ℂ => -z⁻¹) y := (continuousAt_inv₀ hy0).neg
  have h1 : ContinuousAt (fun z => (logDerivFwd W T (-z⁻¹)).im) y :=
    Complex.continuous_im.continuousAt.comp (ContinuousAt.comp (g := logDerivFwd W T)
      (f := fun z : ℂ => -z⁻¹) (x := y) (continuousAt_logDerivFwd hW hT.le hmem) hi)
  have h2 : ContinuousAt (fun z : ℂ => (-z⁻¹).arg) y :=
    ContinuousAt.comp (g := Complex.arg) (f := fun z : ℂ => -z⁻¹) (x := y)
      (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2
        (Or.inr (show 0 < (-y⁻¹).im from hmem.1).ne'))) hi
  have h3 : ContinuousAt (fun z => (fwdMap W T (-z⁻¹)).arg) y :=
    ContinuousAt.comp (g := Complex.arg) (f := fun z => fwdMap W T (-z⁻¹)) (x := y)
      (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2
        (Or.inr (fwdMap_mem_H hW hT hg hy).ne')))
      (ContinuousAt.comp (g := fwdMap W T) (f := fun z : ℂ => -z⁻¹) (x := y)
        (diffAt_far hW hW0 hT hg.2.1 hfar).continuousAt hi)
  exact ((h1.add (h2.const_mul 2)).sub (h3.const_mul 2)).continuousWithinAt

include hW hW0 hT hg in
/-- **`argL` is a branch of `arg hc'` on the open half disk.** -/
theorem lift_argL : Lift (halfDisk r) (hc W T) (argL W T) :=
  ⟨continuousOn_argL hW hW0 hT hg, fun _ hy => argOf_deriv hW hT hg hy⟩

/-! ### The limit at the real diameter -/

theorem tendsto_arg_real {c : ℝ} (hc : c ≠ 0) :
    Tendsto Complex.arg (𝓝[{z : ℂ | 0 ≤ z.im}] (c : ℂ)) (𝓝 (c : ℂ).arg) := by
  rcases hc.lt_or_gt with h | h
  · exact Complex.continuousWithinAt_arg_of_re_neg_of_im_zero (by simpa using h) (by simp)
  · exact (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl (by simpa using h)))).tendsto.mono_left
      nhdsWithin_le_nhds

theorem arg_real_eq {a b : ℝ} (h : a < 0 ↔ b < 0) (ha : a ≠ 0) :
    (a : ℂ).arg = (b : ℂ).arg := by
  rcases ha.lt_or_gt with h1 | h1
  · rw [Complex.arg_ofReal_of_neg h1, Complex.arg_ofReal_of_neg (h.1 h1)]
  · rw [Complex.arg_ofReal_of_nonneg h1.le,
      Complex.arg_ofReal_of_nonneg (not_lt.1 fun h2 => absurd (h.2 h2) (not_lt.2 h1.le))]

include hW hW0 hT hg in
/-- **At a nonzero point of the diameter `argL` tends to `0`.** -/
theorem tendsto_argL_ne {x : ℝ} (hx0 : x ≠ 0) (hx : |x| ≤ r) :
    Tendsto (argL W T) (𝓝[halfDisk r] (x : ℂ)) (𝓝 0) := by
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx0
  have hxK : (x : ℂ) ∈ K r := ⟨by simp, by rw [Complex.norm_real, Real.norm_eq_abs]; exact hx⟩
  set c : ℝ := -x⁻¹ with hcdef
  have hc0 : c ≠ 0 := neg_ne_zero.2 (inv_ne_zero hx0)
  have hcx : -(x : ℂ)⁻¹ = (c : ℂ) := by rw [hcdef]; push_cast; ring
  have hfar := (hg.2.2 x hxc hxK.2).1
  have hne := fwdMap_ne hg hxc hxK
  rw [hcx] at hfar hne
  have hmap : Tendsto (fun z : ℂ => -z⁻¹) (𝓝[halfDisk r] (x : ℂ)) (𝓝[QuantumZipper.H] (c : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · rw [← hcx]
      exact ((continuousAt_inv₀ hxc).neg).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz using (neg_inv_mem hW hT hg hz).1
  have t1 : Tendsto (fun z => (logDerivFwd W T (-z⁻¹)).im) (𝓝[halfDisk r] (x : ℂ)) (𝓝 0) :=
    (InteractingSLE.Supp8.BHMean.tendsto_im_logDerivFwd_of_notMem_closure hW hW0 hT.le
      (not_mem_closure_hull_far hW hT hg.2.1 hfar)).comp hmap
  have hHle : QuantumZipper.H ⊆ {z : ℂ | 0 ≤ z.im} := fun z hz => show 0 ≤ z.im from (show 0 < z.im from hz).le
  have t2 : Tendsto (fun z : ℂ => (-z⁻¹).arg) (𝓝[halfDisk r] (x : ℂ)) (𝓝 (c : ℂ).arg) :=
    (tendsto_arg_real hc0).comp (hmap.mono_right (nhdsWithin_mono _ hHle))
  obtain ⟨v, hv⟩ := alive_far hW hW0 hT hg.2.1 hfar
  obtain ⟨him, hsgn⟩ := InteractingSLE.Sec7.R5Lift.fwdMap_real_side hW hW0 hT.le hc0 hv
  set a := (fwdMap W T (c : ℂ)).re with ha
  have hfa : fwdMap W T (c : ℂ) = (a : ℂ) := Complex.ext rfl (him.trans (Complex.ofReal_im _).symm)
  have ha0 : a ≠ 0 := fun h => hne (by rw [hfa, h, Complex.ofReal_zero])
  have hfc : Tendsto (fun z => fwdMap W T (-z⁻¹)) (𝓝[halfDisk r] (x : ℂ))
      (𝓝[{z : ℂ | 0 ≤ z.im}] (a : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · rw [← hfa]
      exact ((diffAt_far hW hW0 hT hg.2.1 hfar).continuousAt.tendsto).comp
        (hmap.mono_right nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with z hz using (fwdMap_mem_H hW hT hg hz).le
  have t3 := (tendsto_arg_real ha0).comp hfc
  have := (t1.add (t2.const_mul 2)).sub (t3.const_mul 2)
  rw [arg_real_eq hsgn ha0, zero_add, sub_self] at this
  exact this

theorem arccos_unif {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ a ∈ Icc (-1 : ℝ) 1, ∀ b ∈ Icc (-1 : ℝ) 1,
    |a - b| < δ → |Real.arccos a - Real.arccos b| < ε := by
  have h := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous
    Real.continuous_arccos.continuousOn
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.1 h ε hε
  refine ⟨δ, hδ, fun a ha b hb hab => ?_⟩
  have := hd a ha b hb (by rwa [Real.dist_eq])
  rwa [Real.dist_eq] at this

theorem re_div_norm_mem {z : ℂ} (hz : z ≠ 0) : z.re / ‖z‖ ∈ Icc (-1 : ℝ) 1 :=
  abs_le.1 (by
    rw [abs_div, abs_norm]
    exact (div_le_one (norm_pos_iff.2 hz)).2 (Complex.abs_re_le_norm z))

theorem re_div_norm_sub_le {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    |a.re / ‖a‖ - b.re / ‖b‖| ≤ 2 * ‖a - b‖ / ‖b‖ := by
  have hna := norm_pos_iff.2 ha
  have hnb := norm_pos_iff.2 hb
  have e : a.re / ‖a‖ - b.re / ‖b‖ =
      (a.re - b.re) / ‖b‖ + (a.re / ‖a‖) * ((‖b‖ - ‖a‖) / ‖b‖) := by
    field_simp; ring
  have h1 : |a.re - b.re| ≤ ‖a - b‖ := by rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
  have h2 : |‖b‖ - ‖a‖| ≤ ‖a - b‖ := by rw [abs_sub_comm]; exact abs_norm_sub_norm_le a b
  have h3 : |a.re / ‖a‖| ≤ 1 := by
    rw [abs_div, abs_norm]; exact (div_le_one hna).2 (Complex.abs_re_le_norm a)
  rw [e]
  calc |(a.re - b.re) / ‖b‖ + a.re / ‖a‖ * ((‖b‖ - ‖a‖) / ‖b‖)|
      ≤ |(a.re - b.re) / ‖b‖| + |a.re / ‖a‖ * ((‖b‖ - ‖a‖) / ‖b‖)| := abs_add_le _ _
    _ = |a.re - b.re| / ‖b‖ + |a.re / ‖a‖| * (|‖b‖ - ‖a‖| / ‖b‖) := by
        simp only [abs_div, abs_mul, abs_norm]
    _ ≤ ‖a - b‖ / ‖b‖ + 1 * (‖a - b‖ / ‖b‖) := by gcongr
    _ = 2 * ‖a - b‖ / ‖b‖ := by ring

include hW hW0 hT in
theorem norm_logDerivFwd_le_far (hM : ∀ s ∈ Icc (0 : ℝ) T, |W s| ≤ M) {w : ℂ}
    (hw : w ∈ QuantumZipper.H \ fwdHull W T) (h2C : 2 * (24 * M + 8 * √T) ≤ ‖w‖) :
    ‖logDerivFwd W T w‖ ≤ 8 * T / ‖w‖ ^ 2 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, hT.le⟩)
  have hwpos : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) h2C
  have hs : ∀ s ∈ Ι (0 : ℝ) T, ‖2 / (fwdMap W s w) ^ 2‖ ≤ 8 / ‖w‖ ^ 2 := by
    intro s hs
    rw [Set.uIoc_of_le hT.le] at hs
    have hd := InteractingSLE.norm_fwdMap_sub_self_le hW hW0 hT.le hM hw ⟨hs.1.le, hs.2⟩
    have hlow : ‖w‖ / 2 ≤ ‖fwdMap W s w‖ := by
      have := norm_sub_norm_le w (fwdMap W s w)
      rw [norm_sub_rev] at this
      linarith
    rw [norm_div, norm_pow, show ‖(2 : ℂ)‖ = 2 by simp]
    calc 2 / ‖fwdMap W s w‖ ^ 2 ≤ 2 / (‖w‖ / 2) ^ 2 := by gcongr
      _ = 8 / ‖w‖ ^ 2 := by ring
  have := intervalIntegral.norm_integral_le_of_norm_le_const hs
  show ‖-∫ s in (0 : ℝ)..T, 2 / (fwdMap W s w) ^ 2‖ ≤ _
  rw [norm_neg]
  calc _ ≤ 8 / ‖w‖ ^ 2 * |T - 0| := this
    _ = 8 * T / ‖w‖ ^ 2 := by rw [sub_zero, abs_of_pos hT]; ring

include hW hW0 hT hg in
/-- **At `0` `argL` tends to `0`**: there `u = -y⁻¹` runs to `∞`, where `log f_T'` is small and
`f_T` moves points by a bounded amount. -/
theorem tendsto_argL_zero : Tendsto (argL W T) (𝓝[halfDisk r] (0 : ℂ)) (𝓝 0) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hg.2.1 0 ⟨le_rfl, hT.le⟩)
  set C := 24 * M + 8 * √T with hC
  have hC0 : 0 ≤ C := by positivity
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hun⟩ := arccos_unif (ε := ε / 4) (by positivity)
  refine ⟨min 1 (min (ε / (2 * (8 * T + 1))) (δ₁ / (2 * C + 1))), by positivity,
    fun z hz hzd => ?_⟩
  rw [dist_zero_right] at hzd
  rw [Real.dist_eq, sub_zero]
  have hz0 := ne_zero_of_halfDisk hz
  have hzK := mem_K_of_halfDisk hz
  have hw := neg_inv_mem hW hT hg hz
  have h2C := (hg.2.2 z hz0 hzK.2).2.2
  have hf := fwdMap_mem_H hW hT hg hz
  have hf0 := fwdMap_ne hg hz0 hzK
  have hnw : ‖-z⁻¹‖ = ‖z‖⁻¹ := norm_neg_inv z
  have hnz := norm_pos_iff.2 hz0
  have hw0 : -z⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hz0)
  have hd1 : ‖z‖ < 1 := lt_of_lt_of_le hzd (min_le_left _ _)
  have hd2 : ‖z‖ < ε / (2 * (8 * T + 1)) :=
    lt_of_lt_of_le hzd ((min_le_right _ _).trans (min_le_left _ _))
  have hd3 : ‖z‖ < δ₁ / (2 * C + 1) :=
    lt_of_lt_of_le hzd ((min_le_right _ _).trans (min_le_right _ _))
  have hL : |(logDerivFwd W T (-z⁻¹)).im| < ε / 2 := by
    have h1 : |(logDerivFwd W T (-z⁻¹)).im| ≤ 8 * T * ‖z‖ ^ 2 := by
      refine (Complex.abs_im_le_norm _).trans
        ((norm_logDerivFwd_le_far hW hW0 hT hg.2.1 hw h2C).trans (le_of_eq ?_))
      rw [hnw]; field_simp
    have h2 : 8 * T * ‖z‖ ^ 2 ≤ 8 * T * ‖z‖ :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have h3 := (lt_div_iff₀ (by positivity)).1 hd2
    nlinarith
  have hdisp : ‖fwdMap W T (-z⁻¹) - -z⁻¹‖ ≤ C :=
    InteractingSLE.norm_fwdMap_sub_self_le hW hW0 hT.le hg.2.1 hw ⟨hT.le, le_rfl⟩
  have hre : |(fwdMap W T (-z⁻¹)).re / ‖fwdMap W T (-z⁻¹)‖ - (-z⁻¹).re / ‖-z⁻¹‖| < δ₁ := by
    have h3 := (lt_div_iff₀ (by positivity)).1 hd3
    calc _ ≤ 2 * ‖fwdMap W T (-z⁻¹) - -z⁻¹‖ / ‖-z⁻¹‖ := re_div_norm_sub_le hf0 hw0
      _ ≤ 2 * C / ‖-z⁻¹‖ := by gcongr
      _ = 2 * C * ‖z‖ := by rw [hnw]; field_simp
      _ < δ₁ := by nlinarith
  have harg : |(-z⁻¹).arg - (fwdMap W T (-z⁻¹)).arg| < ε / 4 := by
    rw [Complex.arg_of_im_nonneg_of_ne_zero (show 0 < (-z⁻¹).im from hw.1).le hw0,
      Complex.arg_of_im_nonneg_of_ne_zero hf.le hf0, abs_sub_comm]
    exact hun _ (re_div_norm_mem hf0) _ (re_div_norm_mem hw0) hre
  have e : argL W T z = (logDerivFwd W T (-z⁻¹)).im +
      2 * ((-z⁻¹).arg - (fwdMap W T (-z⁻¹)).arg) := by
    unfold argL; ring
  rw [e]
  calc _ ≤ |(logDerivFwd W T (-z⁻¹)).im| + |2 * ((-z⁻¹).arg - (fwdMap W T (-z⁻¹)).arg)| :=
        abs_add_le _ _
    _ = |(logDerivFwd W T (-z⁻¹)).im| + 2 * |(-z⁻¹).arg - (fwdMap W T (-z⁻¹)).arg| := by
        rw [abs_mul, abs_two]
    _ < ε / 2 + 2 * (ε / 4) := by linarith
    _ = ε := by ring

include hW hW0 hT hg in
theorem tendsto_argL {x : ℝ} (hx : |x| ≤ r) :
    Tendsto (argL W T) (𝓝[halfDisk r] (x : ℂ)) (𝓝 0) := by
  by_cases hx0 : x = 0
  · subst hx0
    rw [Complex.ofReal_zero]
    exact tendsto_argL_zero hW hW0 hT hg
  · exact tendsto_argL_ne hW hW0 hT hg hx0 hx

end Chart

/-! ### The launch -/

/-- **The Loewner launch**: embedding `OnePoint.map (hc W T)`, argument branch `argL W T`. -/
def chartLaunch (W : ℝ → ℝ) (T u v : ℝ) : Launch :=
  ⟨Word.adjacent u v, OnePoint.map (hc W T), argL W T⟩

theorem localCoord_map (g : ℂ → ℂ) : localCoord (OnePoint.map g) = g := rfl

theorem points_hCap (ρ : ℝ) : points (hCap ρ) = halfDisk ρ :=
  (N26_2.isOpen_halfDisk ρ).interior_eq

section Valid

variable (hW : Continuous W) (hW0 : W 0 = 0) (hT : 0 < T) {M ρ : ℝ}
  (hg : Good W T M (3 * ρ))

include hW hW0 hT hg in
/-- **The Loewner launch is valid on the half-disk nest.** -/
theorem chartLaunch_valid {u v : ℝ} (hu : -2 < u) (hv : -2 < v) :
    (chartLaunch W T u v).valid (N6_3Nest.semiNest ρ) := by
  have h3 : (0 : ℝ) < 3 * ρ := hg.1
  have hU : onSphere (hCap (3 * ρ)) = pt '' halfDisk (3 * ρ) := N6_3Nest.onSphere_hCap _
  have hcl : closure (onSphere (hCap (3 * ρ))) = pt '' K (3 * ρ) := by
    rw [hU]; exact N6_3Nest.closure_semi h3
  refine ⟨N37_3.adjacent_ready hu hv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show pt (hc W T 0) = pt 0
    rw [hc_zero]
  · show ContinuousOn (OnePoint.map (hc W T)) (closure (onSphere (hCap (3 * ρ))))
    rw [hcl]
    exact (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_image_iff).2
      (OnePoint.continuous_coe.comp_continuousOn (continuousOn_hc hW hW0 hT hg))
  · show InjOn (OnePoint.map (hc W T)) (closure (onSphere (hCap (3 * ρ))))
    rw [hcl]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    have h' : hc W T a = hc W T b :=
      OnePoint.coe_injective (show ((hc W T a : ℂ) : OnePoint ℂ) = hc W T b from h)
    rw [injOn_hc hW hW0 hT hg ha hb h']
  · show MapsTo (OnePoint.map (hc W T)) (onSphere (hCap (3 * ρ))) half
    rw [hU]
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨hc W T a, mapsTo_hc hW hT hg ha, rfl⟩
  · show pole ∉ OnePoint.map (hc W T) '' closure (onSphere (hCap (3 * ρ)))
    rw [hcl]
    rintro ⟨_, ⟨a, -, rfl⟩, h⟩
    exact OnePoint.coe_ne_infty _ h
  · show DifferentiableOn ℂ (localCoord (OnePoint.map (hc W T))) (points (hCap (3 * ρ)))
    rw [localCoord_map, points_hCap]
    exact differentiableOn_hc hW hT hg
  · show Lift (points (hCap (3 * ρ))) (localCoord (OnePoint.map (hc W T))) (argL W T)
    rw [localCoord_map, points_hCap]
    exact lift_argL hW hW0 hT hg
  · exact strictMonoOn_hc hW hW0 hT hg
  · intro x hx
    show pt (hc W T x) = pt ((hc W T x).re)
    exact congrArg pt (hc_real hW hW0 hT hg (abs_le.2 hx)).1

include hW hW0 hT hg in
theorem chartLaunch_sign {u v : ℝ} : ∀ x ∈ Ioo (-(3 * ρ)) (3 * ρ),
    (x < 0 ↔ (chartLaunch W T u v).wall x < 0) ∧ (x = 0 ↔ (chartLaunch W T u v).wall x = 0) :=
  fun x hx => (hc_real hW hW0 hT hg (abs_le.2 ⟨hx.1.le, hx.2.le⟩)).2

include hW hW0 hT hg in
theorem chartLaunch_arg {u v : ℝ} : ∀ x ∈ Ioo (-(3 * ρ)) (3 * ρ),
    Tendsto (chartLaunch W T u v).arg (𝓝[points (hCap (3 * ρ))] (x : ℂ)) (𝓝 0) := by
  intro x hx
  rw [points_hCap]
  exact tendsto_argL hW hW0 hT hg (abs_le.2 ⟨hx.1.le, hx.2.le⟩)

end Valid

/-- **`SemiLaunch` from the Loewner launch**: every clause but the measurability of the segment
and local field and the stub clause holds for `chartLaunch` on every good radius. -/
theorem semiLaunch_of_chart {k u v : ℝ} {f : SphereMap} (hu : -2 < u) (hv : -2 < v)
    (hW : Continuous W) (hW0 : W 0 = 0) (hT : 0 < T)
    (hrest : ∀ M ρ : ℝ, Good W T M (3 * ρ) →
      AEMeasurable (fun x : Curve × HField =>
        ((chartLaunch W T u v).segment (N6_3Nest.semiNest ρ) x.1,
          (chartLaunch W T u v).localField (N6_3Nest.semiNest ρ) k x.2))
        (paired k (Word.adjacent u v)) ∧
      ∃ M₁ : ℕ, ∀ M ≥ M₁, ∀ c : Curve, c.start = pt 0 → c.trace ⊆ closure half →
        ((chartLaunch W T u v).segment (N6_3Nest.semiNest ρ) c).stub (N6_3.rad M) =
          (c.map (N6_3.conjX f)).stub (N6_3.rad M)) :
    N6_3Nest.SemiLaunch k u v f := by
  obtain ⟨M, r, hg⟩ := exists_good hW hW0 hT
  have hg' : Good W T M (3 * (r / 3)) := by rw [mul_div_cancel₀ r three_ne_zero]; exact hg
  have hρ : 0 < r / 3 := by have := hg.1; positivity
  obtain ⟨hmeas, hstub⟩ := hrest M (r / 3) hg'
  exact ⟨r / 3, hρ, chartLaunch W T u v, rfl, chartLaunch_valid hW hW0 hT hg' hu hv,
    chartLaunch_sign hW hW0 hT hg', chartLaunch_arg hW hW0 hT hg', hmeas, hstub⟩

/-- The two clauses of `SemiLaunch` that remain for the Loewner launch. -/
def ChartRest (k u v : ℝ) (W : ℝ → ℝ) (T : ℝ) (f : SphereMap) : Prop :=
  ∀ M ρ : ℝ, Good W T M (3 * ρ) →
    AEMeasurable (fun x : Curve × HField =>
      ((chartLaunch W T u v).segment (N6_3Nest.semiNest ρ) x.1,
        (chartLaunch W T u v).localField (N6_3Nest.semiNest ρ) k x.2))
      (paired k (Word.adjacent u v)) ∧
    ∃ M₁ : ℕ, ∀ M ≥ M₁, ∀ c : Curve, c.start = pt 0 → c.trace ⊆ closure half →
      ((chartLaunch W T u v).segment (N6_3Nest.semiNest ρ) c).stub (N6_3.rad M) =
        (c.map (N6_3.conjX f)).stub (N6_3.rad M)

/-- **`hsemi` from the two remaining clauses along runs.** -/
theorem hsemi_of_rest {k : ℝ} {w : Word} (hw : w.legal)
    (hrest : ∀ t : ℝ≥0, 0 < t → N6_3.RunAe k w fun a =>
      ChartRest k (w.total .right) (w.total .left) a.toDrive.realDriver t
        (N6_3Inv.uzChart a.toDrive.realDriver t)) :
    ∀ t : ℝ≥0, 0 < t → N6_3.RunAe k w fun a =>
      N6_3Nest.SemiLaunch k (w.total .right) (w.total .left)
        (N6_3Inv.uzChart a.toDrive.realDriver t) := by
  intro t ht e X hR hlaw
  have hr := hrest t ht e X hR hlaw
  obtain ⟨-, ⟨F, B, hEv⟩, hae⟩ := hR
  filter_upwards [hEv.2.2.2.2.2, hae, hr] with ω hp hfg hr
  have hcW : Continuous (X ω).toDrive.realDriver := hfg.1.1.comp continuous_real_toNNReal
  have hW0 : (X ω).toDrive.realDriver 0 = 0 := by
    show (X ω).W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero]
    exact hp.1
  exact semiLaunch_of_chart (N6_3.total_gt hw .right) (N6_3.total_gt hw .left) hcW hW0
    (NNReal.coe_pos.2 ht) hr

end IGBlueprint.Lib.N6_3Arg
