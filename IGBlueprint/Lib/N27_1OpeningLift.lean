import IGBlueprint.InteriorTests
import IGBlueprint.Lib.N29_1Secants
import IGBlueprint.Lib.N4_5X

/-! Node 27.1 (board draft, igc-c2): the opening's argument lifts on small nests.

A `DiskWindow.Opening` is the Möbius map `o.f w = P·(w − z)/(w − z̄)` with `P = cis a.w · z̄/z` and
`Im z > 8R`. On the closed ball of radius `3R`, `w/z` and `w/z̄` have modulus `< 3/8`, so
`o.f w / cis a.w = (1 − w/z)/(1 − w/z̄)` and `o.f′ w / o.f′ 0 = 1/(1 − w/z̄)²` have positive real
part. That gives explicit continuous lifts based at `0`, the `sameBranch` specifications that
`InteriorTests` reads (`sameBranch_f_spec`, `sameBranch_df_spec`) on every nest whose closed
outer cap lies in that ball. The cap-chain admissible family is restricted to such nests; the
restriction costs nothing, since steps are local at the tip.

`o.f` maps the open upper half-plane minus `z` into the punctured unit disc (`f_mem_puncDisc`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

theorem argOf_cis' (u : ℝ) : ArgOf u (cis u) := by
  refine ⟨Complex.exp_ne_zero _, ?_⟩
  have h : ‖cis u‖ = 1 := Complex.norm_exp_ofReal_mul_I u
  rw [h, Complex.ofReal_one, one_mul]

theorem argOf_arg' {z : ℂ} (hz : z ≠ 0) : ArgOf (Complex.arg z) z :=
  ⟨hz, by unfold cis; exact (Complex.norm_mul_exp_arg_mul_I z).symm⟩

/-- Two small perturbations of `1`: their ratio has positive real part. -/
theorem re_ratio_pos {a b : ℂ} (ha : ‖a‖ < 3 / 8) (hb : ‖b‖ < 3 / 8) :
    0 < ((1 - a) / (1 - b)).re := by
  have hb1 : 1 - b ≠ 0 := by
    intro h
    have hb' : b = 1 := by linear_combination -h
    rw [hb', norm_one] at hb; norm_num at hb
  have hn : 0 < Complex.normSq (1 - b) := Complex.normSq_pos.2 hb1
  have h1 := abs_lt.1 (lt_of_le_of_lt (Complex.abs_re_le_norm a) ha)
  have h2 := abs_lt.1 (lt_of_le_of_lt (Complex.abs_im_le_norm a) ha)
  have h3 := abs_lt.1 (lt_of_le_of_lt (Complex.abs_re_le_norm b) hb)
  have h4 := abs_lt.1 (lt_of_le_of_lt (Complex.abs_im_le_norm b) hb)
  rw [Complex.div_re, ← add_div]
  apply div_pos _ hn
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
  nlinarith [mul_pos (by linarith : (0:ℝ) < 3/8 - a.im) (by linarith : (0:ℝ) < 3/8 - b.im),
    mul_pos (by linarith : (0:ℝ) < 3/8 + a.im) (by linarith : (0:ℝ) < 3/8 + b.im),
    mul_pos (by linarith : (0:ℝ) < 1 - a.re - 5/8) (by linarith : (0:ℝ) < 1 - b.re - 5/8)]

/-- A small perturbation of `1`: the reciprocal of its square has positive real part. -/
theorem re_inv_sq_pos {b : ℂ} (hb : ‖b‖ < 3 / 8) : 0 < (1 / (1 - b) ^ 2).re := by
  have hb1 : 1 - b ≠ 0 := by
    intro h
    have hb' : b = 1 := by linear_combination -h
    rw [hb', norm_one] at hb; norm_num at hb
  have hn : 0 < Complex.normSq ((1 - b) ^ 2) := Complex.normSq_pos.2 (pow_ne_zero 2 hb1)
  have h3 := abs_lt.1 (lt_of_le_of_lt (Complex.abs_re_le_norm b) hb)
  have h4 := abs_lt.1 (lt_of_le_of_lt (Complex.abs_im_le_norm b) hb)
  rw [one_div, Complex.inv_re]
  apply div_pos _ hn
  simp only [pow_two, Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.sub_im,
    Complex.one_im]
  nlinarith [mul_pos (by linarith : (0:ℝ) < 3/8 - b.im) (by linarith : (0:ℝ) < 3/8 + b.im),
    mul_pos (by linarith : (0:ℝ) < 1 - b.re - 5/8) (by linarith : (0:ℝ) < 1 - b.re - 5/8)]

namespace OpeningLift

variable (o : Opening)

theorem z_ne_zero (hz : 0 < o.z.im) : o.z ≠ 0 := by
  intro h; rw [h, Complex.zero_im] at hz; exact lt_irrefl 0 hz

theorem star_z_ne_zero (hz : 0 < o.z.im) : star o.z ≠ 0 := by
  rw [Ne, star_eq_zero]; exact z_ne_zero o hz

theorem norm_div_lt (hR : 0 < o.R) (hz : 8 * o.R < o.z.im) {w : ℂ} (hw : ‖w‖ ≤ 3 * o.R) :
    ‖w / o.z‖ < 3 / 8 ∧ ‖w / star o.z‖ < 3 / 8 := by
  have hzn : 8 * o.R < ‖o.z‖ := lt_of_lt_of_le hz ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  have hpos : 0 < ‖o.z‖ := by linarith
  have key : ‖w‖ / ‖o.z‖ < 3 / 8 := by rw [div_lt_iff₀ hpos]; nlinarith
  exact ⟨by rw [norm_div]; exact key, by rw [norm_div, Complex.star_def, Complex.norm_conj]; exact key⟩

theorem ne_star_of_small {w : ℂ} (hz : 0 < o.z.im) (hb : ‖w / star o.z‖ < 3 / 8) :
    w ≠ star o.z := by
  intro h
  rw [h, div_self (star_z_ne_zero o hz), norm_one] at hb; norm_num at hb

/-- The opening as `cis a.w` times a ratio of perturbations of `1`. -/
theorem f_eq_ratio (hz : 0 < o.z.im) {w : ℂ} (hw : w ≠ star o.z) :
    o.f w = cis o.a.w * ((1 - w / o.z) / (1 - w / star o.z)) := by
  have h1 := z_ne_zero o hz
  have h2 := star_z_ne_zero o hz
  have h3 : w - star o.z ≠ 0 := sub_ne_zero.2 hw
  have h5 : star o.z - w ≠ 0 := sub_ne_zero.2 (Ne.symm hw)
  simp only [Opening.f, Opening.poleImage]
  field_simp
  try ring

theorem hasDerivAt_f {w : ℂ} (hw : w ≠ star o.z) :
    HasDerivAt o.f (o.poleImage * (o.z - star o.z) / (w - star o.z) ^ 2) w := by
  have h := (((hasDerivAt_id' w).sub_const o.z).const_mul o.poleImage).div
    ((hasDerivAt_id' w).sub_const (star o.z)) (sub_ne_zero.2 hw)
  have hval : (o.poleImage * 1 * (w - star o.z) - o.poleImage * (w - o.z) * 1) /
      (w - star o.z) ^ 2 = o.poleImage * (o.z - star o.z) / (w - star o.z) ^ 2 := by ring
  exact h.congr_deriv hval

theorem deriv_f_eq (hz : 0 < o.z.im) {w : ℂ} (hw : w ≠ star o.z) :
    deriv o.f w = deriv o.f 0 * (1 / (1 - w / star o.z) ^ 2) := by
  have h0 : (0 : ℂ) ≠ star o.z := Ne.symm (star_z_ne_zero o hz)
  have h2 := star_z_ne_zero o hz
  have h3 : w - star o.z ≠ 0 := sub_ne_zero.2 hw
  have h5 : star o.z - w ≠ 0 := sub_ne_zero.2 (Ne.symm hw)
  rw [(hasDerivAt_f o hw).deriv, (hasDerivAt_f o h0).deriv]
  field_simp
  try ring

/-- `o.f′(0)` has argument `a.w + π/2`. -/
theorem argOf_deriv_f_zero (hz : 0 < o.z.im) :
    ArgOf (o.a.w + π / 2) (deriv o.f 0) := by
  have h0 : (0 : ℂ) ≠ star o.z := Ne.symm (star_z_ne_zero o hz)
  have h1 := z_ne_zero o hz
  have h2 := star_z_ne_zero o hz
  have hns : 0 < Complex.normSq o.z := Complex.normSq_pos.2 h1
  have hc : 0 < 2 * o.z.im / Complex.normSq o.z := div_pos (by linarith) hns
  have hI : cis (π / 2) = Complex.I := by
    unfold cis; push_cast; exact Complex.exp_pi_div_two_mul_I
  have hval : deriv o.f 0 =
      cis o.a.w * (cis (π / 2) * ((2 * o.z.im / Complex.normSq o.z : ℝ) : ℂ)) := by
    rw [(hasDerivAt_f o h0).deriv, hI]
    simp only [Opening.poleImage]
    have hsub : o.z - star o.z = (2 * o.z.im : ℝ) * Complex.I := by
      apply Complex.ext <;> simp [Complex.star_def] <;> ring
    have hmul : o.z * star o.z = (Complex.normSq o.z : ℂ) := by
      rw [Complex.star_def]; exact Complex.mul_conj o.z
    rw [hsub]
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [← hmul]
    field_simp
    try ring
  rw [hval]
  have := N29_1.argOf_product (argOf_cis' o.a.w)
    (N29_1.argOf_product (argOf_cis' (π / 2)) (N4_5X.argOf_pos hc))
  rwa [add_zero] at this

/-- The explicit lift of `arg o.f`. -/
def liftF (w : ℂ) : ℝ := o.a.w + Complex.arg ((1 - w / o.z) / (1 - w / star o.z))

/-- The explicit lift of `arg o.f′`. -/
def liftDF (w : ℂ) : ℝ := o.a.w + π / 2 + Complex.arg (1 / (1 - w / star o.z) ^ 2)

/-- **The explicit lift of `arg o.f` on a small set.** -/
theorem exists_lift_f (hR : 0 < o.R) (hz : 8 * o.R < o.z.im) {K : Set ℂ}
    (hK : K ⊆ closedBall 0 (3 * o.R)) :
    ContinuousOn (liftF o) K ∧ liftF o 0 = o.a.w ∧ ∀ w ∈ K, ArgOf (liftF o w) (o.f w) := by
  have hz0 : 0 < o.z.im := by linarith
  have hsmall : ∀ w ∈ K, ‖w / o.z‖ < 3 / 8 ∧ ‖w / star o.z‖ < 3 / 8 := fun w hw =>
    norm_div_lt o hR hz (by simpa using hK hw)
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨ha, hb⟩ := hsmall w hw
    have hden : 1 - w / star o.z ≠ 0 := by
      intro h
      have : w / star o.z = 1 := by linear_combination -h
      rw [this, norm_one] at hb; norm_num at hb
    have hslit : (1 - w / o.z) / (1 - w / star o.z) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.2 (Or.inl (re_ratio_pos ha hb))
    have hc : ContinuousAt (fun w : ℂ => (1 - w / o.z) / (1 - w / star o.z)) w :=
      (continuousAt_const.sub (continuousAt_id.div_const _)).div
        (continuousAt_const.sub (continuousAt_id.div_const _)) hden
    exact (continuousAt_const.add
      ((Complex.continuousAt_arg hslit).comp_of_eq hc rfl)).continuousWithinAt
  · simp [liftF]
  · intro w hw
    obtain ⟨ha, hb⟩ := hsmall w hw
    have hne : (1 - w / o.z) / (1 - w / star o.z) ≠ 0 := by
      intro h; have := re_ratio_pos ha hb; rw [h, Complex.zero_re] at this
      exact lt_irrefl 0 this
    rw [f_eq_ratio o hz0 (ne_star_of_small o hz0 hb)]
    exact N29_1.argOf_product (argOf_cis' _) (argOf_arg' hne)

/-- **The lift of `arg o.f′` on a small set.** -/
theorem exists_lift_df (hR : 0 < o.R) (hz : 8 * o.R < o.z.im) {K : Set ℂ}
    (hK : K ⊆ closedBall 0 (3 * o.R)) :
    ContinuousOn (liftDF o) K ∧ liftDF o 0 = o.a.w + π / 2 ∧
      ∀ w ∈ K, ArgOf (liftDF o w) (deriv o.f w) := by
  have hz0 : 0 < o.z.im := by linarith
  have hsmall : ∀ w ∈ K, ‖w / o.z‖ < 3 / 8 ∧ ‖w / star o.z‖ < 3 / 8 := fun w hw =>
    norm_div_lt o hR hz (by simpa using hK hw)
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨-, hb⟩ := hsmall w hw
    have hden : (1 - w / star o.z) ^ 2 ≠ 0 := by
      refine pow_ne_zero 2 fun h => ?_
      have : w / star o.z = 1 := by linear_combination -h
      rw [this, norm_one] at hb; norm_num at hb
    have hslit : 1 / (1 - w / star o.z) ^ 2 ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.2 (Or.inl (re_inv_sq_pos hb))
    have hc : ContinuousAt (fun w : ℂ => 1 / (1 - w / star o.z) ^ 2) w :=
      continuousAt_const.div ((continuousAt_const.sub (continuousAt_id.div_const _)).pow 2) hden
    exact (continuousAt_const.add
      ((Complex.continuousAt_arg hslit).comp_of_eq hc rfl)).continuousWithinAt
  · simp [liftDF]
  · intro w hw
    obtain ⟨-, hb⟩ := hsmall w hw
    have hne : 1 / (1 - w / star o.z) ^ 2 ≠ 0 := by
      intro h; have := re_inv_sq_pos hb; rw [h, Complex.zero_re] at this
      exact lt_irrefl 0 this
    rw [deriv_f_eq o hz0 (ne_star_of_small o hz0 hb)]
    exact N29_1.argOf_product (argOf_deriv_f_zero o hz0) (argOf_arg' hne)

/-- **`sameBranch` of the opening is a continuous lift, on a small nest.** -/
theorem sameBranch_f_spec (N : Nest) (hR : 0 < o.R) (hz : 8 * o.R < o.z.im)
    (hK : closure (points N.outer.inside) ⊆ closedBall 0 (3 * o.R)) :
    ContinuousOn (Opening.sameBranch N o.f o.a.w) (closure (points N.outer.inside)) ∧
      Opening.sameBranch N o.f o.a.w 0 = o.a.w ∧
      ∀ w ∈ closure (points N.outer.inside), ArgOf (Opening.sameBranch N o.f o.a.w w) (o.f w) :=
  by
    have h := Classical.epsilon_spec (p := fun l : ℂ → ℝ =>
      ContinuousOn l (closure (points N.outer.inside)) ∧ l 0 = o.a.w ∧
        ∀ z ∈ closure (points N.outer.inside), ArgOf (l z) (o.f z))
      ⟨liftF o, exists_lift_f o hR hz hK⟩
    exact h

/-- **`sameBranch` of the opening's derivative is a continuous lift, on a small nest.** -/
theorem sameBranch_df_spec (N : Nest) (hR : 0 < o.R) (hz : 8 * o.R < o.z.im)
    (hK : closure (points N.outer.inside) ⊆ closedBall 0 (3 * o.R)) :
    ContinuousOn (Opening.sameBranch N (deriv o.f) (o.a.w + π / 2))
        (closure (points N.outer.inside)) ∧
      Opening.sameBranch N (deriv o.f) (o.a.w + π / 2) 0 = o.a.w + π / 2 ∧
      ∀ w ∈ closure (points N.outer.inside),
        ArgOf (Opening.sameBranch N (deriv o.f) (o.a.w + π / 2) w) (deriv o.f w) :=
  by
    have h := Classical.epsilon_spec (p := fun l : ℂ → ℝ =>
      ContinuousOn l (closure (points N.outer.inside)) ∧ l 0 = o.a.w + π / 2 ∧
        ∀ z ∈ closure (points N.outer.inside), ArgOf (l z) (deriv o.f z))
      ⟨liftDF o, exists_lift_df o hR hz hK⟩
    exact h

/-- **The opening maps the upper half-plane minus `z` into the punctured disc.** -/
theorem f_mem_puncDisc (hz : 0 < o.z.im) {w : ℂ} (hw : 0 < w.im) (hwz : w ≠ o.z) :
    o.f w ∈ ball (0 : ℂ) 1 \ {0} := by
  have h1 := z_ne_zero o hz
  have h2 := star_z_ne_zero o hz
  have hws : w ≠ star o.z := by
    intro h; have := congrArg Complex.im h
    rw [Complex.star_def, Complex.conj_im] at this; linarith
  have h3 : w - star o.z ≠ 0 := sub_ne_zero.2 hws
  have h4 : w - o.z ≠ 0 := sub_ne_zero.2 hwz
  have hP : ‖o.poleImage‖ = 1 := by
    simp only [Opening.poleImage, cis]
    rw [norm_div, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.star_def, Complex.norm_conj,
      one_mul, div_self (norm_ne_zero_iff.2 h1)]
  have hlt : ‖w - o.z‖ < ‖w - star o.z‖ := by
    have hsq : ‖w - o.z‖ ^ 2 < ‖w - star o.z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im]
      nlinarith [mul_pos hw hz]
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq
  refine ⟨?_, ?_⟩
  · rw [mem_ball_zero_iff]
    show ‖o.poleImage * (w - o.z) / (w - star o.z)‖ < 1
    rw [norm_div, norm_mul, hP, one_mul, div_lt_one (norm_pos_iff.2 h3)]
    exact hlt
  · show o.poleImage * (w - o.z) / (w - star o.z) ∉ ({0} : Set ℂ)
    rw [mem_singleton_iff]
    exact div_ne_zero (mul_ne_zero (fun h => by rw [h, norm_zero] at hP; norm_num at hP) h4) h3

/-- **The opening maps the closed upper half-plane into the closed disc.** -/
theorem norm_f_le_one (hz : 0 < o.z.im) {w : ℂ} (hw : 0 ≤ w.im) : ‖o.f w‖ ≤ 1 := by
  have h1 := z_ne_zero o hz
  have hws : w ≠ star o.z := by
    intro h; have := congrArg Complex.im h
    rw [Complex.star_def, Complex.conj_im] at this; linarith
  have h3 : w - star o.z ≠ 0 := sub_ne_zero.2 hws
  have hP : ‖o.poleImage‖ = 1 := by
    simp only [Opening.poleImage, cis]
    rw [norm_div, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.star_def, Complex.norm_conj,
      one_mul, div_self (norm_ne_zero_iff.2 h1)]
  have hle : ‖w - o.z‖ ≤ ‖w - star o.z‖ := by
    have hsq : ‖w - o.z‖ ^ 2 ≤ ‖w - star o.z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im]
      nlinarith [mul_nonneg hw hz.le]
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq
  show ‖o.poleImage * (w - o.z) / (w - star o.z)‖ ≤ 1
  rw [norm_div, norm_mul, hP, one_mul, div_le_one (norm_pos_iff.2 h3)]
  exact hle

/-- The opening map is continuous at every point of the closed upper half-plane. -/
theorem continuousAt_f (hz : 0 < o.z.im) {w : ℂ} (hw : 0 ≤ w.im) : ContinuousAt o.f w := by
  have hws : w - star o.z ≠ 0 := by
    refine sub_ne_zero.2 fun h => ?_
    have := congrArg Complex.im h
    rw [Complex.star_def, Complex.conj_im] at this; linarith
  show ContinuousAt (fun w : ℂ => o.poleImage * (w - o.z) / (w - star o.z)) w
  exact (continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).div
    (continuousAt_id.sub continuousAt_const) hws

/-- The pole image is nonzero. -/
theorem poleImage_ne_zero (hz : 0 < o.z.im) : o.poleImage ≠ 0 := by
  unfold Opening.poleImage
  exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (star_z_ne_zero o hz)) (z_ne_zero o hz)

/-- The opening inverse is continuous off the pole image. -/
theorem continuousAt_inv {v : ℂ} (hv : v ≠ o.poleImage) : ContinuousAt o.inv v := by
  show ContinuousAt (fun v => (v * star o.z - o.poleImage * o.z) / (v - o.poleImage)) v
  exact ((continuousAt_id.mul continuousAt_const).sub continuousAt_const).div
    (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 hv)

/-- **The opening map undoes its inverse** off the pole image (map-back of decoded segments). -/
theorem f_inv (hz : 0 < o.z.im) {v : ℂ} (hv : v ≠ o.poleImage) : o.f (o.inv v) = v := by
  have hP : o.poleImage ≠ 0 := poleImage_ne_zero o hz
  have hvP : v - o.poleImage ≠ 0 := sub_ne_zero.2 hv
  have hD : star o.z - o.z ≠ 0 := by
    intro h
    have h' := congrArg Complex.im h
    rw [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.zero_im] at h'
    linarith
  have h1 : o.inv v - o.z = v * (star o.z - o.z) / (v - o.poleImage) := by
    rw [eq_div_iff hvP]
    unfold Opening.inv
    rw [sub_mul, div_mul_cancel₀ _ hvP]
    ring
  have h2 : o.inv v - star o.z = o.poleImage * (star o.z - o.z) / (v - o.poleImage) := by
    rw [eq_div_iff hvP]
    unfold Opening.inv
    rw [sub_mul, div_mul_cancel₀ _ hvP]
    ring
  have hfe : o.f (o.inv v) = o.poleImage * (o.inv v - o.z) / (o.inv v - star o.z) := rfl
  rw [hfe, h1, h2]
  field_simp
  try ring

/-- The opening map sends the open lower half-plane (minus the conjugate pole) outside the closed
disc. -/
theorem one_lt_norm_f (hz : 0 < o.z.im) {w : ℂ} (hw : w.im < 0) (hws : w ≠ star o.z) :
    1 < ‖o.f w‖ := by
  have h1 := z_ne_zero o hz
  have h3 : w - star o.z ≠ 0 := sub_ne_zero.2 hws
  have hP : ‖o.poleImage‖ = 1 := by
    simp only [Opening.poleImage, cis]
    rw [norm_div, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.star_def, Complex.norm_conj,
      one_mul, div_self (norm_ne_zero_iff.2 h1)]
  have hlt : ‖w - star o.z‖ < ‖w - o.z‖ := by
    have hsq : ‖w - star o.z‖ ^ 2 < ‖w - o.z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im]
      nlinarith [mul_pos (neg_pos.2 hw) hz]
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq
  show 1 < ‖o.poleImage * (w - o.z) / (w - star o.z)‖
  rw [norm_div, norm_mul, hP, one_mul, one_lt_div (norm_pos_iff.2 h3)]
  exact hlt

/-- **The inverse opening map lands in the closed upper half-plane** on the closed disc minus the
pole image. -/
theorem im_inv_nonneg (hz : 0 < o.z.im) {v : ℂ} (hv1 : ‖v‖ ≤ 1) (hv : v ≠ o.poleImage) :
    0 ≤ (o.inv v).im := by
  have hP : o.poleImage ≠ 0 := poleImage_ne_zero o hz
  have hvP : v - o.poleImage ≠ 0 := sub_ne_zero.2 hv
  have hD : star o.z - o.z ≠ 0 := by
    intro h
    have h' := congrArg Complex.im h
    rw [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.zero_im] at h'
    linarith
  have h2 : o.inv v - star o.z = o.poleImage * (star o.z - o.z) / (v - o.poleImage) := by
    rw [eq_div_iff hvP]
    unfold Opening.inv
    rw [sub_mul, div_mul_cancel₀ _ hvP]
    ring
  have hws : o.inv v ≠ star o.z := by
    intro h
    have h0 : o.inv v - star o.z = 0 := sub_eq_zero.2 h
    rw [h2] at h0
    exact div_ne_zero (mul_ne_zero hP hD) hvP h0
  by_contra hneg
  have hlt : 1 < ‖o.f (o.inv v)‖ := one_lt_norm_f o hz (not_le.1 hneg) hws
  rw [f_inv o hz hv] at hlt
  linarith

end OpeningLift

end IGBlueprint.Lib.N27_1
