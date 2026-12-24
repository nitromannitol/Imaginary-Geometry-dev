import IGBlueprint.Lib.N27_6FinHdk

/-!
# Node 72.4, part 6: the unit disc and the disc cut along `[0, 1)`

`exists_cut`: an explicit univalent map of the unit disc onto the unit disc without `[0, 1)`; it keeps the sign of the imaginary part. So the upper half disc goes to
the upper half disc, and its diameter goes to `(-1, 0)`: the corner of the flat side is a smooth boundary point of the image.
-/

set_option autoImplicit false
noncomputable section

open Set Metric
open scoped Real

namespace IGBlueprint.Lib.N72_4Fin.Mg

open IGBlueprint.Lib.N27_6Fin (qd dq qd_dq dq_qd qd_parts dq_parts rt rt_sq rt_re sq_im)

theorem sq_slit {p : ℂ} (hp : 0 < p.re) : p ^ 2 ∈ Complex.slitPlane := by
  rcases eq_or_ne p.im 0 with h | h
  · refine .inl ?_
    rw [sq, Complex.mul_re, h]; nlinarith
  · refine .inr ?_
    rw [sq_im]; exact mul_ne_zero (mul_ne_zero two_ne_zero hp.ne') h

theorem rt_of_sq {p : ℂ} (hp : 0 < p.re) : rt (p ^ 2) = p := by
  have h1 := rt_sq (w := p ^ 2) (Complex.slitPlane_ne_zero (sq_slit hp))
  have h2 := rt_re (sq_slit hp)
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h | h
  · exact h
  · rw [h, Complex.neg_re] at h2; linarith

theorem rt_im {w : ℂ} (hw : w ∈ Complex.slitPlane) : ∃ c > 0, (rt w).im = c * w.im := by
  have h1 := rt_re hw
  refine ⟨1 / (2 * (rt w).re), by positivity, ?_⟩
  have h2 := sq_im (rt w)
  rw [rt_sq (Complex.slitPlane_ne_zero hw)] at h2
  rw [h2]; field_simp

/-- The Möbius map `X / (1 + s X)`, for `s = ± 1`. -/
theorem mob_im {s : ℝ} {X : ℂ} (h : 1 + (s : ℂ) * X ≠ 0) : ∃ c > 0, (X / (1 + s * X)).im = c * X.im := by
  have h2 := Complex.normSq_pos.2 h
  refine ⟨1 / Complex.normSq (1 + s * X), by positivity, ?_⟩
  rw [Complex.div_im]
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  field_simp; ring

theorem real_of_im {z : ℂ} (h : z.im = 0) : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simpa using h)

/-- **The disc and the cut disc.** -/
theorem exists_cut : ∃ κ : ℂ → ℂ, DifferentiableOn ℂ κ (ball 0 1) ∧ InjOn κ (ball 0 1) ∧ (∀ z ∈ ball (0:ℂ) 1, ∃ c > 0, (κ z).im = c * z.im) ∧
    κ '' ball 0 1 = {q | q ∈ ball (0:ℂ) 1 ∧ (q.im = 0 → q.re < 0)} := by
  -- the step from the right half plane, squared, to the plane without the two rays
  have key : ∀ X ∈ Complex.slitPlane, 1 + X ≠ 0 ∧ X / (1 + X) ∈ Complex.slitPlane ∧ (∃ c > 0, (X / (1 + X)).im = c * X.im) ∧
      (X.im = 0 → (X / (1 + X)).re < 1) := by
    intro X hX
    have h0 : 1 + X ≠ 0 := fun h => by
      rcases hX with h1 | h1
      · have := congrArg Complex.re h; simp at this; linarith
      · have := congrArg Complex.im h; simp at this; exact h1 this
    obtain ⟨c, hc, h1⟩ := mob_im (s := 1) (X := X) (by simpa using h0)
    rw [Complex.ofReal_one, one_mul] at h1
    have hr : X.im = 0 → 0 < X.re ∧ X / (1 + X) = ((X.re / (1 + X.re) : ℝ) : ℂ) := fun h => by
      refine ⟨hX.resolve_right fun h' => h' h, ?_⟩
      nth_rw 1 [real_of_im h]; nth_rw 2 [real_of_im h]; push_cast; rfl
    refine ⟨h0, ?_, ⟨c, hc, h1⟩, fun h => ?_⟩
    · by_cases h : X.im = 0
      · obtain ⟨h2, h3⟩ := hr h
        rw [h3]; refine .inl ?_
        rw [Complex.ofReal_re]; positivity
      · exact .inr (by rw [h1]; exact mul_ne_zero hc.ne' h)
    · obtain ⟨h2, h3⟩ := hr h
      rw [h3, Complex.ofReal_re, div_lt_one (by linarith)]; linarith
  have hnb : ∀ {z : ℂ}, z ∈ ball (0:ℂ) 1 ↔ ‖z‖ < 1 := mem_ball_zero_iff
  have dqr : ∀ {p : ℂ}, 0 < p.re → p.im = 0 → p.re < 1 → (dq p).re < 0 := fun {p} h1 h2 h3 => by
    rw [real_of_im h2, show dq ((p.re : ℝ) : ℂ) = (((p.re - 1) / (p.re + 1) : ℝ) : ℂ) by unfold dq; push_cast; rfl, Complex.ofReal_re]
    exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  set κ : ℂ → ℂ := fun z => dq (rt ((qd z) ^ 2 / (1 + (qd z) ^ 2))) with hκ
  have hp : ∀ z ∈ ball (0:ℂ) 1, 0 < (rt ((qd z) ^ 2 / (1 + (qd z) ^ 2))).re := fun z hz => rt_re (key _ (sq_slit (qd_parts (hnb.1 hz)).1)).2.1
  have him : ∀ z ∈ ball (0:ℂ) 1, ∃ c > 0, (κ z).im = c * z.im := by
    intro z hz
    obtain ⟨h1, c, hc, h2⟩ := qd_parts (hnb.1 hz)
    obtain ⟨-, h3, ⟨c', hc', h4⟩, -⟩ := key _ (sq_slit h1)
    obtain ⟨c'', hc'', h5⟩ := rt_im h3
    obtain ⟨-, d, hd, h6⟩ := dq_parts (rt_re h3)
    refine ⟨d * (c'' * (c' * (2 * (qd z).re * c))), by positivity, ?_⟩
    show (dq _).im = _
    rw [h6, h5, h4, sq_im, h2]; ring
  refine ⟨κ, fun z hz => ?_, fun z hz z' hz' e => ?_, him, Subset.antisymm ?_ ?_⟩
  · have h1 := (qd_parts (hnb.1 hz)).1
    obtain ⟨h2, h3, -⟩ := key _ (sq_slit h1)
    have h4 := hp z hz
    have a1 : DifferentiableAt ℂ qd z := by
      unfold qd
      exact (differentiableAt_const _ |>.add differentiableAt_id).div (differentiableAt_const _ |>.sub differentiableAt_id) (N27_6Fin.ne_one (hnb.1 hz))
    have a2 : DifferentiableAt ℂ (fun z => (qd z) ^ 2 / (1 + (qd z) ^ 2)) z := (a1.pow 2).div ((a1.pow 2).const_add 1) h2
    have a3 : DifferentiableAt ℂ rt ((qd z) ^ 2 / (1 + (qd z) ^ 2)) := by
      unfold rt
      exact ((differentiableAt_id.clog h3).div_const 2).cexp
    have a4 : DifferentiableAt ℂ dq (rt ((qd z) ^ 2 / (1 + (qd z) ^ 2))) := by
      unfold dq
      refine (differentiableAt_id.sub_const 1).div (differentiableAt_id.add_const 1) fun h => ?_
      have := congrArg Complex.re h; simp at this; linarith
    exact (a4.comp z (a3.comp z a2)).differentiableWithinAt
  · have h1 := (qd_parts (hnb.1 hz)).1
    have h1' := (qd_parts (hnb.1 hz')).1
    have e1 : rt ((qd z) ^ 2 / (1 + (qd z) ^ 2)) = rt ((qd z') ^ 2 / (1 + (qd z') ^ 2)) := by
      have := congrArg qd e
      simp only [hκ] at this
      rwa [qd_dq (hp z hz), qd_dq (hp z' hz')] at this
    obtain ⟨h2, h3, -⟩ := key _ (sq_slit h1)
    obtain ⟨h2', h3', -⟩ := key _ (sq_slit h1')
    have e2 : (qd z) ^ 2 / (1 + (qd z) ^ 2) = (qd z') ^ 2 / (1 + (qd z') ^ 2) := by
      rw [← rt_sq (Complex.slitPlane_ne_zero h3), ← rt_sq (Complex.slitPlane_ne_zero h3'), e1]
    have e3 : (qd z) ^ 2 = (qd z') ^ 2 := by
      rw [div_eq_div_iff h2 h2'] at e2; linear_combination e2
    have e4 : qd z = qd z' := by rw [← rt_of_sq h1, ← rt_of_sq h1', e3]
    rw [← dq_qd (hnb.1 hz), ← dq_qd (hnb.1 hz'), e4]
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨hnb.2 (dq_parts (hp z hz)).1, fun h => ?_⟩
    obtain ⟨c, hc, h1⟩ := him z hz
    have hz0 : z.im = 0 := by
      rw [h1] at h; exact (mul_eq_zero.1 h).resolve_left hc.ne'
    obtain ⟨h2, d, -, h3⟩ := qd_parts (hnb.1 hz)
    have h4 : (qd z).im = 0 := by rw [h3, hz0, mul_zero]
    have h5 : ((qd z) ^ 2).im = 0 := by rw [sq_im, h4, mul_zero]
    obtain ⟨-, h6, ⟨c', -, h7⟩, h8⟩ := key _ (sq_slit h2)
    have h9 := h8 h5
    obtain ⟨c'', -, h10⟩ := rt_im h6
    have h11 : (rt ((qd z) ^ 2 / (1 + (qd z) ^ 2))).im = 0 := by rw [h10, h7, h5, mul_zero, mul_zero]
    refine dqr (hp z hz) h11 ?_
    have h12 := congrArg Complex.re (rt_sq (Complex.slitPlane_ne_zero h6))
    rw [sq, Complex.mul_re, h11] at h12
    have h13 := hp z hz
    nlinarith
  · rintro q ⟨hq, hq0⟩
    obtain ⟨h1, c, hc, h2⟩ := qd_parts (hnb.1 hq)
    set p := qd q with hpd
    have hqp : dq p = q := dq_qd (hnb.1 hq)
    have hpr : p.im = 0 → p.re < 1 := fun h => by
      have h3 : q.im = 0 := by rw [h2] at h; exact (mul_eq_zero.1 h).resolve_left hc.ne'
      by_contra h4
      have h5 := hq0 h3
      rw [← hqp, real_of_im h, show dq ((p.re : ℝ) : ℂ) = (((p.re - 1) / (p.re + 1) : ℝ) : ℂ) by unfold dq; push_cast; rfl, Complex.ofReal_re] at h5
      exact absurd h5 (not_lt.2 (div_nonneg (by linarith) (by linarith)))
    have hY : 1 - p ^ 2 ≠ 0 := fun h => by
      have h3 : p ^ 2 = 1 ^ 2 := by linear_combination -h
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h4 | h4
      · have := hpr (by rw [h4]; simp); rw [h4] at this; simp at this
      · rw [h4] at h1; simp at h1; linarith
    set X := p ^ 2 / (1 - p ^ 2) with hX
    have hXs : X ∈ Complex.slitPlane := by
      obtain ⟨d, hd, h3⟩ := mob_im (s := -1) (X := p ^ 2) (by push_cast; rwa [neg_one_mul, ← sub_eq_add_neg])
      push_cast at h3
      rw [neg_one_mul, ← sub_eq_add_neg, ← hX] at h3
      by_cases h : p.im = 0
      · have h4 := hpr h
        have : X = ((p.re ^ 2 / (1 - p.re ^ 2) : ℝ) : ℂ) := by rw [hX, real_of_im h]; push_cast; simp
        rw [this]; refine .inl ?_
        rw [Complex.ofReal_re]
        exact div_pos (by positivity) (by nlinarith)
      · exact .inr (by rw [h3, sq_im]; exact mul_ne_zero hd.ne' (mul_ne_zero (mul_ne_zero two_ne_zero h1.ne') h))
    have hQ := rt_re hXs
    refine ⟨dq (rt X), hnb.2 (dq_parts hQ).1, ?_⟩
    show dq (rt ((qd (dq (rt X))) ^ 2 / (1 + (qd (dq (rt X))) ^ 2))) = q
    rw [qd_dq hQ, rt_sq (Complex.slitPlane_ne_zero hXs)]
    have : X / (1 + X) = p ^ 2 := by
      have h3 : 1 + X = 1 / (1 - p ^ 2) := by rw [hX]; field_simp; ring
      rw [h3, hX]; field_simp
    rw [this, rt_of_sq h1, hqp]

end IGBlueprint.Lib.N72_4Fin.Mg
