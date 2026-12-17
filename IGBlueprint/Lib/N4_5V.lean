import InteractingSLE.Impl.ForceBoundaryData

/-!
# Node 4.5, the frozen value: the elementary harmonic extensions under moving jumps

The bounded harmonic extension of the step `𝟙[b ≤ x]` is `jumpExt b z = 1 − arg (z − b)/π`
(`InteractingSLE.Impl.jumpExt`). The boundary data of the mean at time `t`, renormalized by the real
affine maps of the printed proof, are finite sums of such steps with moving jumps; in the limit some
jumps converge and the others escape to `±∞` (IG.tex 1785-1796). This file gives the limits:

Along any filter:

* `tendsto_jumpExt`: `jumpExt bₙ zₙ → jumpExt b z` when `bₙ → b` and `zₙ → z ∈ ℍ`;
* `tendsto_jumpExt_atBot`: `jumpExt bₙ zₙ → 1` when `bₙ → −∞` (the step is `1` on the whole line);
* `tendsto_jumpExt_atTop`: `jumpExt bₙ zₙ → 0` when `bₙ → +∞`;
* `jumpExt_affine`: `jumpExt (λ b + μ) (λ z + μ) = jumpExt b z` for `λ > 0`.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint.Lib.N4_5V

open InteractingSLE.Impl

variable {ι : Type*} {l : Filter ι}

theorem tendsto_arcsin_zero {f : ι → ℝ} (hf : Tendsto f l (𝓝 0)) :
    Tendsto (fun n => Real.arcsin (f n)) l (𝓝 0) := by
  have := (Real.continuous_arcsin.tendsto 0).comp hf
  rwa [Real.arcsin_zero] at this

theorem tendsto_ratio_zero {w : ι → ℂ} {g : ι → ℝ} (hg : Tendsto g l atTop)
    (hgw : ∀ᶠ n in l, g n ≤ ‖w n‖) {C : ℝ} (him : ∀ᶠ n in l, |(w n).im| ≤ C) :
    Tendsto (fun n => (w n).im / ‖w n‖) l (𝓝 0) := by
  have hC : Tendsto (fun n => C / g n) l (𝓝 0) := tendsto_const_nhds.div_atTop hg
  refine squeeze_zero_norm' ?_ hC
  filter_upwards [hgw, him, hg.eventually_gt_atTop 0] with n h1 h2 h3
  have hw : 0 < ‖w n‖ := h3.trans_le h1
  rw [Real.norm_eq_abs, abs_div, abs_norm, div_le_div_iff₀ hw h3]
  have hC0 : 0 ≤ C := (abs_nonneg _).trans h2
  nlinarith [abs_nonneg (w n).im]

/-- `arg w → 0` when `Re w → +∞` with `Im w` bounded. -/
theorem tendsto_arg_of_re_atTop {w : ι → ℂ} (hre : Tendsto (fun n => (w n).re) l atTop)
    {C : ℝ} (him : ∀ᶠ n in l, |(w n).im| ≤ C) :
    Tendsto (fun n => arg (w n)) l (𝓝 0) := by
  have h1 := tendsto_arcsin_zero (tendsto_ratio_zero hre
    (Eventually.of_forall fun n => Complex.re_le_norm (w n)) him)
  refine h1.congr' ?_
  filter_upwards [hre.eventually_ge_atTop 0] with n hn
  rw [arg_of_re_nonneg hn]

/-- `arg w → π` when `Re w → −∞` with `Im w ≥ 0` bounded. -/
theorem tendsto_arg_of_re_atBot {w : ι → ℂ} (hre : Tendsto (fun n => (w n).re) l atBot)
    {C : ℝ} (him : ∀ᶠ n in l, 0 ≤ (w n).im ∧ (w n).im ≤ C) :
    Tendsto (fun n => arg (w n)) l (𝓝 Real.pi) := by
  have hre' : Tendsto (fun n => (-w n).re) l atTop :=
    (tendsto_neg_atBot_atTop.comp hre).congr fun n => by simp
  have h1 := tendsto_arcsin_zero (tendsto_ratio_zero (w := fun n => -w n) hre'
    (Eventually.of_forall fun n => Complex.re_le_norm (-w n))
    (him.mono fun n h => by simp only [Complex.neg_im, abs_neg]; rw [abs_of_nonneg h.1]; exact h.2))
  have h2 := h1.add_const Real.pi
  rw [zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [hre.eventually_lt_atBot 0, him] with n hn hi
  rw [arg_of_re_neg_of_im_nonneg hn hi.1, norm_neg]

/-- Moving jumps that converge. -/
theorem tendsto_jumpExt {b : ι → ℝ} {b₀ : ℝ} (hb : Tendsto b l (𝓝 b₀)) {z : ι → ℂ} {z₀ : ℂ}
    (hz : Tendsto z l (𝓝 z₀)) (hz₀ : 0 < z₀.im) :
    Tendsto (fun n => jumpExt (b n) (z n)) l (𝓝 (jumpExt b₀ z₀)) := by
  simp only [jumpExt_eq]
  have hw : Tendsto (fun n => z n - (b n : ℂ)) l (𝓝 (z₀ - b₀)) :=
    hz.sub ((Complex.continuous_ofReal.tendsto _).comp hb)
  have hpos : 0 < (z₀ - (b₀ : ℂ)).im := by simpa using hz₀
  have harg := ((continuousAt_arg (Or.inr hpos.ne')).tendsto).comp hw
  exact tendsto_const_nhds.sub (harg.div_const _)

theorem im_bound {z : ι → ℂ} {z₀ : ℂ} (hz : Tendsto z l (𝓝 z₀)) (hz₀ : 0 < z₀.im) :
    ∀ᶠ n in l, 0 ≤ (z n).im ∧ (z n).im ≤ z₀.im + 1 := by
  have h := (Complex.continuous_im.tendsto _).comp hz
  filter_upwards [h.eventually (gt_mem_nhds (show z₀.im < z₀.im + 1 by linarith)),
    h.eventually (lt_mem_nhds (show (0 : ℝ) < z₀.im from hz₀))] with n h1 h2
  exact ⟨h2.le, h1.le⟩

/-- A jump escaping to `−∞`: the step is `1` everywhere in the limit. -/
theorem tendsto_jumpExt_atBot {b : ι → ℝ} (hb : Tendsto b l atBot) {z : ι → ℂ} {z₀ : ℂ}
    (hz : Tendsto z l (𝓝 z₀)) (hz₀ : 0 < z₀.im) :
    Tendsto (fun n => jumpExt (b n) (z n)) l (𝓝 1) := by
  simp only [jumpExt_eq]
  have hre : Tendsto (fun n => (z n - (b n : ℂ)).re) l atTop := by
    simp only [Complex.sub_re, Complex.ofReal_re]
    exact tendsto_atTop_add_left_of_le' _ (z₀.re - 1)
      (((Complex.continuous_re.tendsto _).comp hz).eventually
        (lt_mem_nhds (show z₀.re - 1 < z₀.re by linarith)) |>.mono fun n h => h.le)
      (tendsto_neg_atBot_atTop.comp hb) |>.congr fun n => by simp [sub_eq_add_neg]
  have harg := tendsto_arg_of_re_atTop hre (C := z₀.im + 1)
    ((im_bound hz hz₀).mono fun n h => by
      simp only [Complex.sub_im, Complex.ofReal_im, sub_zero]
      rw [abs_of_nonneg h.1]; exact h.2)
  have := tendsto_const_nhds (x := (1 : ℝ)).sub (harg.div_const Real.pi)
  simpa using this

/-- A jump escaping to `+∞`: the step is `0` everywhere in the limit. -/
theorem tendsto_jumpExt_atTop {b : ι → ℝ} (hb : Tendsto b l atTop) {z : ι → ℂ} {z₀ : ℂ}
    (hz : Tendsto z l (𝓝 z₀)) (hz₀ : 0 < z₀.im) :
    Tendsto (fun n => jumpExt (b n) (z n)) l (𝓝 0) := by
  simp only [jumpExt_eq]
  have hre : Tendsto (fun n => (z n - (b n : ℂ)).re) l atBot := by
    simp only [Complex.sub_re, Complex.ofReal_re]
    have h1 : ∀ᶠ n in l, (z n).re ≤ z₀.re + 1 :=
      ((Complex.continuous_re.tendsto _).comp hz).eventually
        (gt_mem_nhds (show z₀.re < z₀.re + 1 by linarith)) |>.mono fun n h => h.le
    refine tendsto_atBot_mono' l ?_ (tendsto_atBot_add_const_left l (z₀.re + 1)
      (tendsto_neg_atTop_atBot.comp hb))
    filter_upwards [h1] with n hn
    simp only [Function.comp_apply]
    linarith
  have harg := tendsto_arg_of_re_atBot hre (C := z₀.im + 1)
    ((im_bound hz hz₀).mono fun n h => by
      simp only [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact h)
  have := tendsto_const_nhds (x := (1 : ℝ)).sub (harg.div_const Real.pi)
  rw [div_self Real.pi_ne_zero, sub_self] at this
  exact this

/-- **Affine invariance.** -/
theorem jumpExt_affine (b : ℝ) (z : ℂ) {l : ℝ} (hl : 0 < l) (m : ℝ) :
    jumpExt (l * b + m) ((l : ℂ) * z + m) = jumpExt b z := by
  simp only [jumpExt_eq]
  have e : (l : ℂ) * z + m - ((l * b + m : ℝ) : ℂ) = (l : ℂ) * (z - b) := by
    push_cast; ring
  rw [e, arg_real_mul _ hl]

end IGBlueprint.Lib.N4_5V
