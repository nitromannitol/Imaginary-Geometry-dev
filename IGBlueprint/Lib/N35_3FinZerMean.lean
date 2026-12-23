import IGBlueprint.Lib.N35_3FinZerDefs
import IGBlueprint.Lib.N24_1FinCalB
import IGBlueprint.Lib.N27_3MeanReflect

/-!
# Node 35.3: the words of two openings of one circle

`Match o o' T` : the charts of `o`, `o'` differ by the map `T` of the disk. If the boundary data differ by `T` with a
lift `L` of `arg T'` and the strengths vanish, the means of the two chordal words differ by a constant on the whole
half-plane (`mean_sub_const`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set Topology Metric InteractingSLE
open scoped NNReal ENNReal ComplexConjugate Interval

namespace IGBlueprint.Lib.N35_3Zer

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW IGBlueprint.Lib.N24_1Fin

/-- A continuous function whose `cis` is constant on a connected set is constant. -/
theorem const_of_cis {S : Set ℂ} (hS : IsPreconnected S) {d : ℂ → ℝ} (hd : ContinuousOn d S) {b : ℂ}
    (h : ∀ w ∈ S, cis (d w) = b) {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) : d x = d y := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hT : IsDiscrete (range ((↑) : ℤ → ℝ)) :=
    ⟨(Int.isClosedEmbedding_coe_real.isEmbedding.toHomeomorph).symm.isEmbedding.discreteTopology⟩
  have h1 := hS.constant_of_mapsTo (T := range ((↑) : ℤ → ℝ)) hT (f := fun w => (d w - d x) / (2 * Real.pi))
    ((hd.sub continuousOn_const).div_const _) (fun w hw => by
      obtain ⟨n, hn⟩ := N27_3.cis_eq_cis.1 ((h w hw).trans (h x hx).symm)
      exact ⟨n, by
        show (n : ℝ) = (d w - d x) / (2 * Real.pi)
        rw [hn, add_sub_cancel_left, mul_div_cancel_right₀ _ hpi]⟩) hx hy
  have h2 : (d x - d x) / (2 * Real.pi) = (d y - d x) / (2 * Real.pi) := h1
  rw [sub_self, zero_div, eq_comm, div_eq_zero_iff] at h2
  rcases h2 with h2 | h2
  · linarith
  · exact absurd h2 hpi

variable {o o' : Opening}

/-- The constant of the mean of an opening. -/
def cst (o : Opening) (q C : ℝ) : ℝ :=
  C + (Real.pi + (∑ i, o.a.ρ i * o.a.offset i) / 2) / Real.sqrt q

/-- The disk mean in the chart, on the whole half-plane. -/
theorem harmonic_global (g : Geo o) (q C : ℝ) {w : ℂ} (hwi : 0 < w.im) :
    o.a.harmonic q C (o.f w) = o.word.mean q w -
      (2 + ∑ i, o.a.ρ i) / (2 * Real.sqrt q) * (th0 o + 2 * ang (th0 o) (o.f w)) + cst o q C := by
  have hz1 := g.z_pos
  have hm := g.marks
  have hord := g.ordered
  have hp := (pivot_spec o hz1).1
  have hd : th0 o - o.a.w = o.pivot := by rw [th0]; ring
  have hg : ∀ i, th0 o - (o.a.v i + o.a.offset i) = o.pivot - o.a.gap i := fun i => by
    rw [th0, CircleWord.gap]; ring
  have h1 := harmonic_chart (R := Rt o) (ρ := o.a.ρ) (v := o.a.v) (o := o.a.offset) q C
    (A := o.z.im) (C := o.z.re) (θ := th0 o) (w := o.a.w) hz1 (by rw [hd]; exact hp)
    (fun i y => ang_add_turn (o.a.v i) (o.a.turns i) y)
    (fun i hi => by
      rw [hg]
      have h2 : o.a.gap i < o.pivot := hi
      exact ⟨by linarith, by linarith [hp.2, (hord.2 i).1]⟩)
    (fun i hi => by
      rw [hg]
      have h2 : o.pivot < o.a.gap i := lt_of_le_of_ne (not_lt.1 hi) (gap_ne_pivot hz1 hm i).symm
      exact ⟨by linarith [hp.1, (hord.2 i).2], by linarith⟩)
    (y := o.f w) (mem_ball_zero_iff.1 (f_mem_D hz1 hwi))
  have h0 : o.z.im * Real.cot ((th0 o - o.a.w) / 2) + o.z.re = 0 := by
    rw [hd, re_eq o hz1]; ring
  have hinv : mob o.z.im o.z.re (cis (th0 o)) (o.f w) = w := by
    rw [(pivot_spec o hz1).2, ← inv_eq o (f_ne_pole hz1 hwi.le), inv_f hz1 hwi.le]
  rw [h0, hinv, Complex.ofReal_zero, sub_zero] at h1
  simp only [relpos_zero o hz1 _ hm] at h1
  rw [harmonic_eq, h1, word_mean_eq g q hwi, cst]

theorem sub_conj_ne' {z w : ℂ} (hz : 0 < z.im) (hw : 0 ≤ w.im) : w - conj z ≠ 0 := fun h => by
  have := congrArg Complex.im h
  rw [Complex.sub_im, Complex.conj_im, Complex.zero_im] at this
  linarith

/-- The distance factor of the pole. -/
theorem one_sub_pole (hz : 0 < o.z.im) {w : ℂ} (hw : 0 ≤ w.im) :
    1 - o.f w * cis (-(th0 o)) = (o.z - conj o.z) / (w - conj o.z) := by
  have hP := pole_ne_zero hz
  have h2 := sub_conj_ne' hz hw
  have hci : cis (-(th0 o)) = o.poleImage⁻¹ := by
    rw [← (pivot_spec o hz).2]
    unfold cis
    rw [← Complex.exp_neg]
    congr 1
    push_cast
    ring
  rw [hci]
  unfold Opening.f
  rw [Complex.star_def]
  field_simp
  ring

/-- The charts of two openings differ by a map of the disk. -/
structure Match (o o' : Opening) (T : ℂ → ℂ) : Prop where
  geo : Geo o
  geo' : Geo o'
  comp : ∀ w : ℂ, 0 ≤ w.im → T (o'.f w) = o.f w
  diff : ∀ d ∈ D, DifferentiableAt ℂ T d

namespace Match

variable {T : ℂ → ℂ} {L : ℂ → ℝ} (m : Match o o' T)
include m

/-- The derivative of the change of chart. -/
theorem deriv_eq {w : ℂ} (hw : 0 < w.im) : ∃ r : ℝ, 0 < r ∧ deriv T (o'.f w) =
    (r : ℂ) * cis (th0 o - th0 o' + 2 * ang (th0 o) (o.f w) - 2 * ang (th0 o') (o'.f w)) := by
  have hz := m.geo.z_pos
  have hz' := m.geo'.z_pos
  have hd' : deriv o'.f w ≠ 0 := by
    rw [deriv_f o' (sub_conj_ne' hz' hw.le), Complex.sub_conj]
    refine div_ne_zero (mul_ne_zero (pole_ne_zero hz') (mul_ne_zero ?_ Complex.I_ne_zero))
      (pow_ne_zero 2 (sub_conj_ne' hz' hw.le))
    exact Complex.ofReal_ne_zero.2 (by linarith)
  have hda' : DifferentiableAt ℂ o'.f w := by
    by_contra hc
    exact hd' (deriv_zero_of_not_differentiableAt hc)
  have hchain : deriv T (o'.f w) * deriv o'.f w = deriv o.f w := by
    have h1 := (m.diff _ (f_mem_D hz' hw)).hasDerivAt.comp w hda'.hasDerivAt
    have he : T ∘ o'.f =ᶠ[𝓝 w] o.f := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hw] with y hy
      exact m.comp y (le_of_lt hy)
    exact (h1.congr_of_eventuallyEq he.symm).deriv.symm
  set u := 1 - o.f w * cis (-(th0 o)) with hu
  set u' := 1 - o'.f w * cis (-(th0 o')) with hu'
  have hu0 : u ≠ 0 := one_sub_mul_ne (mem_ball_zero_iff.1 (f_mem_D hz hw))
  have hu0' : u' ≠ 0 := one_sub_mul_ne (mem_ball_zero_iff.1 (f_mem_D hz' hw))
  have key : ∀ {p : Opening}, 0 < p.z.im → deriv p.f w =
      p.poleImage * (1 - p.f w * cis (-(th0 p))) ^ 2 / ((2 * p.z.im : ℝ) * Complex.I) := fun {p} hp => by
    have h3 : p.z - conj p.z ≠ 0 := sub_conj_ne' hp hp.le
    have h2 := sub_conj_ne' hp hw.le
    rw [deriv_f p h2, one_sub_pole hp hw.le, ← Complex.sub_conj]
    field_simp
  rw [key hz, key hz'] at hchain
  have hzc : ((2 * o.z.im : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have hzc' : ((2 * o'.z.im : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have hpol : ∀ {x : ℂ}, x = (‖x‖ : ℂ) * cis x.arg := fun {x} => (Complex.norm_mul_exp_arg_mul_I x).symm
  refine ⟨o'.z.im / o.z.im * (‖u‖ ^ 2 / ‖u'‖ ^ 2), mul_pos (div_pos hz' hz)
    (div_pos (pow_pos (norm_pos_iff.2 hu0) 2) (pow_pos (norm_pos_iff.2 hu0') 2)), ?_⟩
  have e1 : cis (th0 o - th0 o' + 2 * ang (th0 o) (o.f w) - 2 * ang (th0 o') (o'.f w)) =
      o.poleImage * cis u.arg ^ 2 / (o'.poleImage * cis u'.arg ^ 2) := by
    rw [← (pivot_spec o hz).2, ← (pivot_spec o' hz').2]
    show cis (th0 o - th0 o' + 2 * u.arg - 2 * u'.arg) = _
    unfold cis
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_sub]
    congr 1
    push_cast
    ring
  have hc0 : ∀ x : ℝ, cis x ≠ 0 := fun x => Complex.exp_ne_zero _
  have hn : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hu0)
  have hn' : (‖u'‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hu0')
  have hP := pole_ne_zero hz
  have hP' := pole_ne_zero hz'
  have e2 : deriv T (o'.f w) = o.poleImage * u ^ 2 / ((2 * o.z.im : ℝ) * Complex.I) /
      (o'.poleImage * u' ^ 2 / ((2 * o'.z.im : ℝ) * Complex.I)) := by
    rw [eq_div_iff, hchain]
    exact div_ne_zero (mul_ne_zero hP' (pow_ne_zero 2 hu0')) (mul_ne_zero hzc' Complex.I_ne_zero)
  have e3 : u ^ 2 = (‖u‖ : ℂ) ^ 2 * cis u.arg ^ 2 := by rw [← mul_pow, ← hpol]
  have e4 : u' ^ 2 = (‖u'‖ : ℂ) ^ 2 * cis u'.arg ^ 2 := by rw [← mul_pow, ← hpol]
  rw [e1, e2, e3, e4]
  have hI := Complex.I_ne_zero
  have h5 := hc0 u.arg
  have h6 := hc0 u'.arg
  have h7 : (o.z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hz.ne'
  have h8 : (o'.z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hz'.ne'
  push_cast
  field_simp

theorem cont_ang : ContinuousOn (fun w => ang (th0 o) (o.f w)) {w : ℂ | 0 < w.im} := by
  have hz := m.geo.z_pos
  intro w hw
  have hf : ContinuousWithinAt o.f {w : ℂ | 0 < w.im} w :=
    ((continuousOn_f hz) w (show 0 ≤ w.im from le_of_lt hw)).mono fun x hx => show 0 ≤ x.im from le_of_lt hx
  refine (Complex.continuousAt_arg ?_).comp_continuousWithinAt (continuousWithinAt_const.sub (hf.mul_const _))
  have := abs_ang_lt (φ := th0 o) (mem_ball_zero_iff.1 (f_mem_D hz hw))
  rw [ang, Complex.abs_arg_lt_pi_div_two_iff] at this
  rcases this with h | h
  · exact Or.inl h
  · exact absurd h (one_sub_mul_ne (mem_ball_zero_iff.1 (f_mem_D hz hw)))

theorem symm_ang : ContinuousOn (fun w => ang (th0 o') (o'.f w)) {w : ℂ | 0 < w.im} :=
  cont_ang (o := o') (o' := o') (T := fun x => x)
    ⟨m.geo', m.geo', fun _ _ => rfl, fun _ _ => differentiableAt_fun_id⟩

/-- **The lift in the chart**, up to one constant. -/
theorem lift_const (hL : ContinuousOn L D) (hLT : ∀ d ∈ D, cis (L d) * (‖deriv T d‖ : ℂ) = deriv T d) :
    ∃ k : ℝ, ∀ w : ℂ, 0 < w.im →
      L (o'.f w) = 2 * ang (th0 o) (o.f w) - 2 * ang (th0 o') (o'.f w) + k := by
  have hz' := m.geo'.z_pos
  let d : ℂ → ℝ := fun w => L (o'.f w) - 2 * ang (th0 o) (o.f w) + 2 * ang (th0 o') (o'.f w)
  have hdc : ContinuousOn d {w : ℂ | 0 < w.im} := by
    have h1 : ContinuousOn (fun w => L (o'.f w)) {w : ℂ | 0 < w.im} :=
      hL.comp ((continuousOn_f hz').mono fun x (hx : 0 < x.im) => show 0 ≤ x.im from hx.le)
        fun x (hx : 0 < x.im) => f_mem_D hz' hx
    exact (h1.sub (m.cont_ang.const_mul 2)).add (m.symm_ang.const_mul 2)
  have hS : IsPreconnected {w : ℂ | 0 < w.im} := (convex_halfSpace_im_gt 0).isPreconnected
  have hI : Complex.I ∈ {w : ℂ | 0 < w.im} := by simp
  have hcis : ∀ w ∈ {w : ℂ | 0 < w.im}, cis (d w) = cis (th0 o - th0 o') := fun w hw => by
    obtain ⟨r, hr, he⟩ := m.deriv_eq hw
    have h1 := hLT _ (f_mem_D hz' hw)
    have hn : ‖deriv T (o'.f w)‖ = r := by
      rw [he, norm_mul, norm_cis, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    rw [hn, he, mul_comm] at h1
    have h2 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') h1
    have h3 : cis (d w) = cis (L (o'.f w)) *
        cis (-(2 * ang (th0 o) (o.f w)) + 2 * ang (th0 o') (o'.f w)) := by
      rw [← cis_add']; congr 1; simp only [d]; ring
    rw [h3, h2, ← cis_add']
    congr 1; ring
  refine ⟨d Complex.I, fun w hw => ?_⟩
  have := const_of_cis hS hdc hcis (show w ∈ {w : ℂ | 0 < w.im} from hw) hI
  rw [← this]
  simp only [d]; ring

/-- **The two chordal means differ by a constant.** -/
theorem mean_sub_const {K C C' : ℝ} (hs : o.a.strength K = 0) (hs' : o'.a.strength K = 0)
    (hh : ∀ d ∈ D, o'.a.harmonic K C' d = o.a.harmonic K C (T d) - chi K * L d) {k : ℝ}
    (hk : ∀ w : ℂ, 0 < w.im → L (o'.f w) = 2 * ang (th0 o) (o.f w) - 2 * ang (th0 o') (o'.f w) + k)
    {w : ℂ} (hw : 0 < w.im) :
    o'.word.mean K w = o.word.mean K w + (chi K * (th0 o - th0 o' - k) + cst o K C - cst o' K C') := by
  have h1 := harmonic_global m.geo K C hw
  have h2 := harmonic_global m.geo' K C' hw
  have h3 := hh _ (f_mem_D m.geo'.z_pos hw)
  rw [m.comp w hw.le, hk w hw, h1, h2] at h3
  have e : (2 + ∑ i, o.a.ρ i) / (2 * Real.sqrt K) = -chi K := by
    have : chi K + (2 + ∑ i, o.a.ρ i) / (2 * Real.sqrt K) = 0 := hs
    linarith
  have e' : (2 + ∑ i, o'.a.ρ i) / (2 * Real.sqrt K) = -chi K := by
    have : chi K + (2 + ∑ i, o'.a.ρ i) / (2 * Real.sqrt K) = 0 := hs'
    linarith
  rw [e, e'] at h3
  linear_combination h3

end Match

end IGBlueprint.Lib.N35_3Zer
