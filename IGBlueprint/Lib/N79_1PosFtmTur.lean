import IGBlueprint.Lib.N79_1PosFtmTrn

/-! # `TubeMeanStep`: the turn between a point of the left edge and a point of the right edge

`near_point`: `Theta` is a principal argument when one point is near a boundary point. `turn_eq`: the multiple of `2π` at the right edge is `0` on the
positive reals and `-1` on the negative reals. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Pos.Ftm

open IGBlueprint IGBlueprint.Lib.N4_5

variable {f : ℂ → ℂ} {A : ℂ → ℝ}

/-- The closed half-plane. -/
abbrev Hb : Set ℂ := {z | 0 ≤ z.im}

theorem H_sub : H ⊆ Hb := fun z h => le_of_lt (show 0 < z.im from h)

theorem argOf_arg {z : ℂ} (h : z ≠ 0) : ArgOf z.arg z := ⟨h, (Complex.norm_mul_exp_arg_mul_I z).symm⟩

theorem argOf_rot {x : ℝ} {z : ℂ} (h : ArgOf x z) (c : ℝ) : ArgOf (x + c) (cis c * z) := by
  obtain ⟨h1, h2⟩ := h
  have h3 : cis c ≠ 0 := Complex.exp_ne_zero _
  refine ⟨mul_ne_zero h3 h1, ?_⟩
  rw [norm_mul, N79_2.norm_cis', one_mul]
  have : cis (x + c) = cis c * cis x := by
    unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [this]; linear_combination (cis c) * h2

theorem half_neBot (x : ℝ) : (𝓝[H] (x : ℂ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot]
  show (x : ℂ) ∈ closure {z : ℂ | 0 < z.im}
  rw [Complex.closure_setOfPred_lt_im]; simp

/-- The properties of `Theta`. -/
structure Theta (f : ℂ → ℂ) (A : ℂ → ℝ) (T : ℂ → ℂ → ℝ) : Prop where
  cont : ContinuousOn (fun p : ℂ × ℂ => T p.1 p.2) (H ×ˢ H)
  arg : ∀ z ∈ H, ∀ w ∈ H, ArgOf (T z w) (quo f z w)
  diag : ∀ z ∈ H, T z z = A z
  symm : ∀ z ∈ H, ∀ w ∈ H, T z w = T w z

theorem Theta.exists (hd : DifferentiableOn ℂ f H) (hi : InjOn f H) (hA : Lift H f A) : ∃ T, Theta f A T := by
  obtain ⟨T, h1, h2, h3, h4⟩ := exists_theta hd hi hA
  exact ⟨T, h1, h2, h3, h4⟩

/-- The difference from the principal argument is constant on a connected set. -/
theorem Theta.const {T : ℂ → ℂ → ℝ} (hT : Theta f A T) (hd : DifferentiableOn ℂ f H) {S : Set (ℂ × ℂ)} (hS : IsPreconnected S) (hSH : S ⊆ H ×ˢ H)
    {a : ℝ} (hs : ∀ p ∈ S, cis (-a) * quo f p.1 p.2 ∈ Complex.slitPlane) {p q : ℂ × ℂ} (hp : p ∈ S) (hq : q ∈ S)
    (h : T p.1 p.2 = a + (cis (-a) * quo f p.1 p.2).arg) : T q.1 q.2 = a + (cis (-a) * quo f q.1 q.2).arg := by
  have hc : ContinuousOn (fun p : ℂ × ℂ => T p.1 p.2 - (a + (cis (-a) * quo f p.1 p.2).arg)) S := by
    refine (hT.cont.mono hSH).sub (continuousOn_const.add fun r hr => ?_)
    have h1 : ContinuousOn (fun p : ℂ × ℂ => cis (-a) * quo f p.1 p.2) S := continuousOn_const.mul ((quo_cont hd).mono hSH)
    exact ContinuousAt.comp_continuousWithinAt (f := fun p : ℂ × ℂ => cis (-a) * quo f p.1 p.2) (Complex.continuousAt_arg (hs r hr)) (h1 r hr)
  have := two_pi_const hS hc (fun r hr => by
    obtain ⟨k, hk⟩ := N79_2.argOf_sub (argOf_rot (hT.arg r.1 (hSH hr).1 r.2 (hSH hr).2) (-a)) (argOf_arg (Complex.slitPlane_ne_zero (hs r hr)))
    exact ⟨k, by linarith⟩) hp hq
  linarith

/-- **Near a boundary point** `x` with the direction `a`: if the points of a segment see `f x` off the negative axis, `Theta` is the principal argument. -/
theorem Theta.near_point {T : ℂ → ℂ → ℝ} (hT : Theta f A T) (hd : DifferentiableOn ℂ f H) (hA : Lift H f A) (hc : ContinuousOn f Hb) {x a : ℝ}
    (ha : Tendsto A (𝓝[H] x) (𝓝 a)) (hs : ∀ z ∈ H, cis (-a) * ((f z - f x) / (z - x)) ∈ Complex.slitPlane) {e : ℂ} (he : e ∈ Hb) (hex : e ≠ x)
    (hse : cis (-a) * ((f e - f x) / (e - x)) ∈ Complex.slitPlane) :
    ∃ z₀ ∈ H, ∀ᶠ w in 𝓝[H] (x : ℂ), ∀ z ∈ segment ℝ z₀ e, z ∈ H → T z w = a + (cis (-a) * quo f z w).arg := by
  have hev : ∀ᶠ z in 𝓝[H] (x : ℂ), |A z - a| < π / 2 := by
    have := ha (Metric.ball_mem_nhds a (half_pos Real.pi_pos))
    filter_upwards [this] with z hz
    simpa [Real.dist_eq] using hz
  obtain ⟨ε, hε, hN⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set N : Set ℂ := Metric.ball (x : ℂ) ε ∩ H with hNd
  have hNc : Convex ℝ N := (convex_ball _ _).inter convex_H
  have hNH : N ⊆ H := inter_subset_right
  have hdre : ∀ z ∈ N, 0 < (cis (-a) * deriv f z).re ∧ A z - a = (cis (-a) * deriv f z).arg := by
    intro z hz
    have h1 := argOf_rot (hA.2 z (hNH hz)) (-a)
    have h2 := abs_lt.1 (show |A z - a| < π / 2 from hN hz)
    have h3 : cis (-a) * deriv f z = (‖cis (-a) * deriv f z‖ : ℂ) * Complex.exp ((A z - a : ℝ) * Complex.I) := by
      have := h1.2; unfold cis at this ⊢; rwa [← sub_eq_add_neg] at this
    have h4 : 0 < ‖cis (-a) * deriv f z‖ := norm_pos_iff.2 h1.1
    constructor
    · rw [h3, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      exact mul_pos h4 (Real.cos_pos_of_mem_Ioo ⟨by linarith [h2.1], h2.2⟩)
    · rw [h3, Complex.arg_real_mul _ h4, Complex.arg_exp_mul_I, toIocMod_eq_self Real.two_pi_pos |>.2]
      constructor <;> linarith [h2.1, h2.2, Real.pi_pos]
  have hdc : ContinuousOn (deriv f) H := (hd.deriv isOpen_QH).continuousOn
  have hqre : ∀ z ∈ N, ∀ w ∈ N, 0 < (cis (-a) * quo f z w).re := by
    intro z hz w hw
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, w + t * (z - w) ∈ N := fun t ht => by
      have := hNc hw hz (sub_nonneg.2 ht.2) ht.1 (by ring)
      convert this using 1
      simp only [Complex.real_smul]; push_cast; ring
    have hct : ContinuousOn (fun t : ℝ => cis (-a) * deriv f (w + t * (z - w))) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact continuousOn_const.mul (hdc.comp (by fun_prop) fun t ht => hNH (hseg t ht))
    rw [quo_int hd (hNH hz) (hNH hw), ← intervalIntegral.integral_const_mul]
    have h1 := Complex.reCLM.intervalIntegral_comp_comm (hct.intervalIntegrable (μ := MeasureTheory.volume))
    simp only [Complex.reCLM_apply] at h1
    rw [← h1]
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (Complex.continuous_re.comp_continuousOn hct).intervalIntegrable (fun t ht => ?_) zero_lt_one
    exact (hdre _ (hseg t (Ioo_subset_Icc_self ht))).1
  -- both points near `x`
  have hNN : ∀ z ∈ N, ∀ w ∈ N, T z w = a + (cis (-a) * quo f z w).arg := fun z hz w hw =>
    hT.const hd (S := N ×ˢ N) (hNc.prod hNc).isPreconnected (prod_mono hNH hNH) (fun p hp => Or.inl (hqre _ hp.1 _ hp.2)) (p := (z, z)) (q := (z, w))
      ⟨hz, hz⟩ ⟨hz, hw⟩ (by
        show T z z = a + (cis (-a) * quo f z z).arg
        rw [hT.diag z (hNH hz), quo_self]; linarith [(hdre z hz).2])
  have hNn : N ∈ 𝓝[H] (x : ℂ) := by
    rw [hNd, inter_comm]; exact inter_mem_nhdsWithin H (Metric.ball_mem_nhds _ hε)
  have := half_neBot x
  obtain ⟨z₀, hz₀⟩ := Filter.nonempty_of_mem hNn
  refine ⟨z₀, hNH hz₀, ?_⟩
  have hK : IsCompact (segment ℝ z₀ e) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  have hHb : Convex ℝ Hb := convex_halfSpace_im_ge 0
  have hKb : segment ℝ z₀ e ⊆ Hb := hHb.segment_subset (H_sub (hNH hz₀)) he
  -- the points of the segment other than the end are in `H`
  have hKH : ∀ z ∈ segment ℝ z₀ e, z ∈ H ∨ z = e := by
    rintro _ ⟨s, t, hs0, ht0, hst, rfl⟩
    rcases hs0.eq_or_lt with rfl | hs1
    · right; rw [zero_add] at hst; simp [hst]
    · left
      show 0 < (s • z₀ + t • e).im
      have h1 : 0 < z₀.im := hNH hz₀
      have h2 : 0 ≤ e.im := he
      simp only [Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul]
      nlinarith [mul_pos hs1 h1, mul_nonneg ht0 h2]
  have hKx : ∀ z ∈ segment ℝ z₀ e, z ≠ x ∧ cis (-a) * ((f z - f x) / (z - x)) ∈ Complex.slitPlane := by
    intro z hz
    rcases hKH z hz with h | rfl
    · refine ⟨?_, hs z h⟩
      rintro rfl
      have : 0 < (x : ℂ).im := h
      simp at this
    · exact ⟨hex, hse⟩
  have hun : ∀ᶠ w in 𝓝 (x : ℂ), ∀ z ∈ segment ℝ z₀ e, w ∈ H → z ∈ Hb → z ≠ w ∧ cis (-a) * ((f z - f w) / (z - w)) ∈ Complex.slitPlane := by
    refine hK.eventually_forall_of_forall_eventually (P := fun w z => w ∈ H → z ∈ Hb → z ≠ w ∧ cis (-a) * ((f z - f w) / (z - w)) ∈ Complex.slitPlane)
      fun z hz => ?_
    obtain ⟨h1, h2⟩ := hKx z hz
    have hcw : ContinuousWithinAt (fun p : ℂ × ℂ => cis (-a) * ((f p.2 - f p.1) / (p.2 - p.1))) (Hb ×ˢ Hb) ((x : ℂ), z) := by
      have c1 : ContinuousWithinAt (fun p : ℂ × ℂ => f p.2) (Hb ×ˢ Hb) ((x : ℂ), z) :=
        ContinuousWithinAt.comp (t := Hb) (hc z (hKb hz)) continuous_snd.continuousWithinAt fun p hp => hp.2
      have c2 : ContinuousWithinAt (fun p : ℂ × ℂ => f p.1) (Hb ×ˢ Hb) ((x : ℂ), z) :=
        ContinuousWithinAt.comp (t := Hb) (hc x (by simp)) continuous_fst.continuousWithinAt fun p hp => hp.1
      exact continuousWithinAt_const.mul ((c1.sub c2).div (by fun_prop) (sub_ne_zero.2 h1))
    have e1 := hcw.eventually (Complex.isOpen_slitPlane.mem_nhds h2)
    have e2 : ∀ᶠ p : ℂ × ℂ in 𝓝 ((x : ℂ), z), p.2 ≠ p.1 := (isOpen_ne_fun continuous_snd continuous_fst).mem_nhds h1
    filter_upwards [eventually_nhdsWithin_iff.1 e1, e2] with p hp hp2 h3 h4
    exact ⟨hp2, hp ⟨H_sub h3, h4⟩⟩
  filter_upwards [hun.filter_mono nhdsWithin_le_nhds, hNn, self_mem_nhdsWithin] with w hw hwN hwH z hz hzH
  have hpre : IsPreconnected ((fun z : ℂ => (z, w)) '' (segment ℝ z₀ e ∩ H)) :=
    ((convex_segment z₀ e).inter convex_H).isPreconnected.image _ (by fun_prop)
  refine hT.const hd hpre ?_ ?_ (p := (z₀, w)) (q := (z, w)) ⟨z₀, ⟨left_mem_segment ℝ _ _, hNH hz₀⟩, rfl⟩ ⟨z, ⟨hz, hzH⟩, rfl⟩ (hNN z₀ hz₀ w hwN)
  · rintro _ ⟨u, hu, rfl⟩; exact ⟨hu.2, hwH⟩
  · rintro _ ⟨u, hu, rfl⟩
    have := hw u hu.1 hwH (H_sub hu.2)
    show cis (-a) * quo f u w ∈ _
    rw [quo_ne this.1]; exact this.2

theorem div_slit {p q : ℂ} (hp : 0 < p.im) (hq : 0 < q.im) : p / q ∈ Complex.slitPlane := by
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  have hn : 0 < Complex.normSq q := Complex.normSq_pos.2 hq0
  rw [Complex.mem_slitPlane_iff]
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  have h3 : p = p / q * q := (div_mul_cancel₀ p hq0).symm
  have h4 := congrArg Complex.im h3
  rw [Complex.mul_im, h2, zero_mul, add_zero] at h4
  nlinarith

theorem div_real_slit {p : ℂ} {y : ℝ} (hp : p.im ≠ 0) (hy : y ≠ 0) : p / (y : ℂ) ∈ Complex.slitPlane := by
  refine Or.inr ?_
  rw [Complex.div_ofReal_im]; exact div_ne_zero hp hy

theorem arg_turn {q : ℂ} (h : 0 < q.re) : (Complex.I * q).arg = π / 2 + q.arg ∧ (-Complex.I * q).arg = -(π / 2) + q.arg := by
  have h0 : q ≠ 0 := by rintro rfl; simp at h
  have h1 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h))
  have := Real.pi_pos
  constructor
  · rw [(Complex.arg_mul_eq_add_arg_iff Complex.I_ne_zero h0).2, Complex.arg_I]
    rw [Complex.arg_I]; constructor <;> linarith [h1.1, h1.2]
  · rw [(Complex.arg_mul_eq_add_arg_iff (neg_ne_zero.2 Complex.I_ne_zero) h0).2, Complex.arg_neg_I]
    rw [Complex.arg_neg_I]; constructor <;> linarith [h1.1, h1.2]

/-- **The turn from the left edge to the right edge.** -/
theorem turn_eq (hd : DifferentiableOn ℂ f H) (hi : InjOn f H) (hA : Lift H f A) (hc : ContinuousOn f Hb)
    (h0 : Tendsto A (𝓝[H] 0) (𝓝 (-(π / 2)))) {y : ℝ} (hy : y ≠ 0) {k : ℤ} (h1 : Tendsto A (𝓝[H] (y : ℂ)) (𝓝 (π / 2 + k * (2 * π))))
    (hl : ∀ z ∈ H, (f 0).re < (f z).re) (hr : ∀ z ∈ H, (f z).re < (f y).re) : (0 < y → k = 0) ∧ (y < 0 → k = -1) := by
  obtain ⟨T, hT⟩ := Theta.exists hd hi hA
  have hlt : (f 0).re < (f y).re := (hl Complex.I (by show 0 < Complex.I.im; simp)).trans (hr _ (by show 0 < Complex.I.im; simp))
  have ec0 : cis (-(-(π / 2))) = Complex.I := by
    unfold cis; rw [neg_neg]; push_cast; exact Complex.exp_pi_div_two_mul_I
  have ec1 : cis (-(π / 2 + k * (2 * π))) = -Complex.I := by
    have := N79_2.cis_add_int (-(π / 2)) (-k)
    rw [show -(π / 2 + k * (2 * π)) = -(π / 2) + ((-k : ℤ) : ℝ) * (2 * π) by push_cast; ring, this]
    unfold cis
    rw [show ((-(π / 2) : ℝ) : ℂ) * Complex.I = -(π / 2 * Complex.I) by push_cast; ring, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  have hyb : (y : ℂ) ∈ Hb := by simp
  have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy
  obtain ⟨z₀, hz₀, hw⟩ := hT.near_point hd hA hc (x := 0) (a := -(π / 2)) (by simpa using h0) (fun z hz => by
      rw [ec0, ← mul_div_assoc]
      refine div_slit ?_ (by simpa using (show 0 < z.im from hz))
      have := hl z hz
      simpa using this) hyb (by simpa using hyc) (by
      rw [ec0, ← mul_div_assoc, Complex.ofReal_zero, sub_zero]
      refine div_real_slit ?_ hy
      have : (f y).re - (f 0).re ≠ 0 := (sub_pos.2 hlt).ne'
      simpa using this)
  rw [Complex.ofReal_zero] at hw
  -- the sign of the quotient near `(y, 0)`
  have hq : ContinuousWithinAt (fun p : ℂ × ℂ => ((f p.1 - f p.2) / (p.1 - p.2)).re * y) (Hb ×ˢ Hb) ((y : ℂ), 0) := by
    have c1 : ContinuousWithinAt (fun p : ℂ × ℂ => f p.1) (Hb ×ˢ Hb) ((y : ℂ), 0) :=
      ContinuousWithinAt.comp (t := Hb) (hc _ hyb) continuous_fst.continuousWithinAt fun p hp => hp.1
    have c2 : ContinuousWithinAt (fun p : ℂ × ℂ => f p.2) (Hb ×ˢ Hb) ((y : ℂ), 0) :=
      ContinuousWithinAt.comp (t := Hb) (hc 0 (by simp)) continuous_snd.continuousWithinAt fun p hp => hp.2
    exact (Complex.continuous_re.continuousAt.comp_continuousWithinAt ((c1.sub c2).div (by fun_prop) (by simpa using hyc))).mul_const _
  have hqp : 0 < ((f y - f 0) / ((y : ℂ) - 0)).re * y := by
    rw [sub_zero, Complex.div_ofReal_re, div_mul_cancel₀ _ hy, Complex.sub_re]; linarith
  have hev := hq.eventually (lt_mem_nhds hqp)
  rw [nhdsWithin_prod_eq] at hev
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.1 hev
  have := half_neBot 0
  rw [Complex.ofReal_zero] at this
  obtain ⟨w, hw1, hwQ, hwH⟩ := (hw.and ((hQ.filter_mono (nhdsWithin_mono _ H_sub)).and self_mem_nhdsWithin)).exists
  obtain ⟨w₀, hw₀, hz⟩ := hT.near_point hd hA hc (x := y) (a := π / 2 + k * (2 * π)) h1 (fun z hz => by
      rw [ec1, ← mul_div_assoc]
      refine div_slit ?_ (by simpa using (show 0 < z.im from hz))
      have := hr z hz
      simp only [neg_mul, Complex.neg_im, Complex.I_mul_im, Complex.sub_re]; linarith) (H_sub hwH) (by
        rintro rfl; have : 0 < ((y : ℂ)).im := hwH; simp at this) (by
      rw [ec1, ← mul_div_assoc]
      refine div_slit ?_ (by simpa using (show 0 < w.im from hwH))
      have := hr w hwH
      simp only [neg_mul, Complex.neg_im, Complex.I_mul_im, Complex.sub_re]; linarith)
  -- a point of the segment near `y`
  have hpath : Tendsto (fun t : ℝ => (1 - t) • (y : ℂ) + t • z₀) (𝓝[Ioo 0 1] 0) (𝓝[H] (y : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun t : ℝ => (1 - t) • (y : ℂ) + t • z₀ := by fun_prop
      have h2 := this.tendsto 0
      simp only [sub_zero, one_smul, zero_smul, add_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      show 0 < ((1 - t) • (y : ℂ) + t • z₀).im
      have h3 : 0 < z₀.im := hz₀
      simp only [Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul, Complex.ofReal_im, mul_zero, zero_add]
      exact mul_pos ht.1 h3
  have : (𝓝[Ioo (0 : ℝ) 1] 0).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]; simp
  obtain ⟨t, ht1, ht2, ht3, ht4⟩ := ((hpath.eventually hz).and ((hpath.eventually (hP.filter_mono (nhdsWithin_mono _ H_sub))).and
    ((hpath.eventually self_mem_nhdsWithin).and self_mem_nhdsWithin))).exists
  set z := (1 - t) • (y : ℂ) + t • z₀ with hzd
  have hzs : z ∈ segment ℝ z₀ (y : ℂ) := ⟨t, 1 - t, ht4.1.le, sub_nonneg.2 ht4.2.le, by ring, by rw [hzd]; ring⟩
  have a1 := hw1 z hzs ht3
  have a2 := ht1 w (right_mem_segment ℝ _ _) hwH
  rw [hT.symm w hwH z ht3, a1, quo_symm w z, ec0, ec1] at a2
  have a3 := hPQ ht2 hwQ
  have hzw : z ≠ w := by
    rintro e
    rw [e, sub_self, sub_self, zero_div] at a3; simp at a3
  rw [← quo_ne hzw] at a3
  set q := quo f z w
  constructor
  · intro hy0
    have hq0 : 0 < q.re := pos_of_mul_pos_left a3 hy0.le
    rw [(arg_turn hq0).1, (arg_turn hq0).2] at a2
    have : (k : ℝ) * (2 * π) = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_right Real.two_pi_pos.ne'
    exact_mod_cast this
  · intro hy0
    have hq0 : 0 < (-q).re := by
      rw [Complex.neg_re]
      by_contra h
      nlinarith
    have e1 : Complex.I * q = -Complex.I * -q := by ring
    have e2 : -Complex.I * q = Complex.I * -q := by ring
    rw [e1, e2, (arg_turn hq0).1, (arg_turn hq0).2] at a2
    have : ((k : ℝ) + 1) * (2 * π) = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_right Real.two_pi_pos.ne'
    have h5 : ((k + 1 : ℤ) : ℝ) = 0 := by push_cast; exact this
    have h6 : k + 1 = 0 := by exact_mod_cast h5
    omega

end IGBlueprint.Lib.N79_1Pos.Ftm
