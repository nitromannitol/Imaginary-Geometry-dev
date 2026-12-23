import IGBlueprint.Lib.N79_1RulOrdStr

/-!
# Step 1b of 79.1, `OrderStep`: the turns of a line which has stayed above another one

`turns_eq`: both lines come from the left on horizontal half lines, the second one above. In a chart which straightens the first line, the secants
of the first line make `m` turns. As long as the second line has stayed on the closed upper side, its secants to a contact are the ones of the
closed half plane plus the same `m` turns.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1RulOrd

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet SidePair)

variable {f g : ℝ → ℂ} {a b : ℂ} {F : Flattening}

/-- The line comes from the left on the horizontal half line which ends at `a`, and then it stays in the closed right half plane. -/
structure Tail (f : ℝ → ℂ) (a : ℂ) : Prop where
  re : a.re = 0
  left : ∀ t < 0, f t = a + t
  right : ∀ t, 0 ≤ t → 0 ≤ (f t).re

theorem Tail.re_neg (h : Tail f a) {t : ℝ} (ht : t < 0) : (f t).re = t := by rw [h.left t ht]; simp [h.re]

/-- A point with negative real part above the tail is above the line. -/
theorem Tail.above (h : Tail f a) (hf : ProperLine f) {z : ℂ} (hz : z.re < 0) (hi : a.im < z.im) : z ∈ upSet f := by
  refine hf.mem_upSet_of_ray fun t ht => ?_
  rintro ⟨u, hu⟩
  have h1 := congrArg Complex.re hu
  have h2 := congrArg Complex.im hu
  simp at h1 h2
  rcases lt_or_ge u 0 with h3 | h3
  · rw [h.left u h3] at h2; simp at h2; linarith
  · linarith [h.right u h3]

theorem argOf_pos {w : ℂ} (h : w.im = 0) (h' : 0 < w.re) : ArgOf 0 w := by
  have h1 := low_arg (w := w) fun e => by rw [e] at h'; simp at h'
  rwa [low_pos h h'] at h1

theorem turn_inj {m n : ℤ} (h : fullTurn * (m : ℝ) = fullTurn * n) : m = n := by
  have h0 : fullTurn ≠ 0 := by unfold fullTurn; positivity
  exact_mod_cast mul_left_cancel₀ h0 h

theorem turns_first (hf : ProperLine f) (h : Straight F f) :
    ∃ m : ℤ, ∀ r u, r < u → logSecants univ f r u + F.L (f r) (f u) = fullTurn * m := by
  obtain ⟨⟨h1, h2⟩, -⟩ := N29_1.logSecants_spec hf
  have hS : Convex ℝ {p : ℝ × ℝ | p.1 < p.2} := by
    intro x hx y hy a b ha hb hab
    have hx : x.1 < x.2 := hx
    have hy : y.1 < y.2 := hy
    show a * x.1 + b * y.1 < a * x.2 + b * y.2
    rcases ha.eq_or_lt with rfl | ha
    · have : b = 1 := by linarith
      subst this; linarith
    · nlinarith [mul_lt_mul_of_pos_left hx ha, mul_le_mul_of_nonneg_left hy.le hb]
  have hsub : ∀ p ∈ {p : ℝ × ℝ | p.1 < p.2}, p ∈ secantDomain univ := fun p hp => ⟨mem_univ _, mem_univ _, hp⟩
  obtain ⟨m, hm⟩ := N29_13Fin.lift_const (f := fun p : ℝ × ℝ => logSecants univ f p.1 p.2 + F.L (f p.1) (f p.2)) (g := fun _ => 0)
    (B := fun p => F.F (f p.2) - F.F (f p.1)) hS.isPreconnected ⟨(0, 1), show (0:ℝ) < 1 from zero_lt_one⟩
    ((h1.mono hsub).add (h.lift_cont (hf.cont.comp continuous_fst).continuousOn (hf.cont.comp continuous_snd).continuousOn
      fun p hp he => (show p.1 < p.2 from hp).ne (hf.inj he))) continuousOn_const
    (fun p hp => h.argOf_add (fun he => (show p.1 < p.2 from hp).ne (hf.inj he)) (h2 p (hsub p hp)))
    (fun p hp => argOf_pos (by rw [Complex.sub_im, h.real, h.real, sub_zero]) (by rw [Complex.sub_re]; exact sub_pos.2 (h.mono hp)))
  exact ⟨m, fun r u hru => by simpa using hm (r, u) hru⟩

theorem turns_eq (hf : ProperLine f) (hg : ProperLine g) (h : Straight F f) (ta : Tail f a) (tb : Tail g b) (hab : a.im < b.im) :
    ∃ m : ℤ, (∀ r u, r < u → logSecants univ f r u + F.L (f r) (f u) = fullTurn * m) ∧
      ∀ v t, v < t → (∀ w ≤ t, g w ∈ closure (upSet f)) → g t ∈ range f →
        logSecants univ g v t + F.L (g v) (g t) = low (F.F (g t) - F.F (g v)) + fullTurn * m := by
  obtain ⟨m, hm⟩ := turns_first hf h
  refine ⟨m, hm, fun v t hvt hup => ?_⟩
  rintro ⟨s, hs⟩
  obtain ⟨⟨g1, g2⟩, g3⟩ := N29_1.logSecants_spec hg
  obtain ⟨-, f3⟩ := N29_1.logSecants_spec hf
  have hz0 : (F.F (g t)).im = 0 := by rw [← hs]; exact h.real s
  -- along the second line
  have hdom : ∀ {z : ℂ}, z ∈ closure (upSet f) → g t ≠ z → F.F (g t) - F.F z ∈ {w : ℂ | w.im ≤ 0 ∧ w ≠ 0} := fun {z} hz hne =>
    ⟨by rw [Complex.sub_im, hz0]; linarith [h.closed_up hz], sub_ne_zero.2 fun e => hne (F.F.injective e)⟩
  have hgn : ∀ w ∈ Iio t, g t ≠ g w := fun w hw e => (show w < t from hw).ne' (hg.inj e)
  obtain ⟨n, hn⟩ := N29_13Fin.lift_const (S := Iio t) (f := fun w => logSecants univ g w t + F.L (g w) (g t))
    (g := fun w => low (F.F (g t) - F.F (g w))) (B := fun w => F.F (g t) - F.F (g w)) isPreconnected_Iio ⟨v, hvt⟩
    ((g1.comp (f := fun w : ℝ => (w, t)) (by fun_prop) fun w hw => ⟨mem_univ _, mem_univ _, hw⟩).add
      (h.lift_cont hg.cont.continuousOn continuousOn_const fun w hw => (hgn w hw).symm))
    (low_cont.comp (continuousOn_const.sub (F.F.continuous.comp hg.cont).continuousOn) fun w hw =>
      hdom (hup w (le_of_lt hw)) (hgn w hw))
    (fun w hw => h.argOf_add (hgn w hw).symm (g2 (w, t) ⟨mem_univ _, mem_univ _, hw⟩))
    (fun w hw => low_arg (hdom (hup w (le_of_lt hw)) (hgn w hw)).2)
  -- a vertical segment far to the left
  obtain ⟨r, r1, r2, r3, r4, r5, r6⟩ : ∃ r : ℝ, logSecants univ g r t = (g t - g r).arg ∧ logSecants univ f r s = (f s - f r).arg ∧
      r < 0 ∧ r < t ∧ r < s ∧ r < (g t).re :=
    ((g3 t).and ((f3 s).and ((eventually_lt_atBot 0).and ((eventually_lt_atBot t).and ((eventually_lt_atBot s).and
      (eventually_lt_atBot (g t).re)))))).exists
  set c := b.im - a.im with hc
  have hc0 : 0 < c := sub_pos.2 hab
  let w : ℝ → ℂ := fun τ => a + r + τ * Complex.I
  have hw0 : w 0 = f r := by simp [w, ta.left r r3]
  have hwc : w c = g r := by
    rw [tb.left r r3]
    apply Complex.ext <;> simp [w, ta.re, tb.re, hc]
  have hwr : ∀ τ, (w τ).re = r := fun τ => by simp [w, ta.re]
  have hwC : Continuous w := by fun_prop
  have hne : ∀ τ, g t ≠ w τ := fun τ e => r6.ne' (by rw [e, hwr])
  have hwu : ∀ τ ∈ Icc 0 c, w τ ∈ closure (upSet f) := fun τ hτ => by
    rcases hτ.1.eq_or_lt with h0 | h0
    · rw [← h0, hw0]; exact (hf.subset_closure_sides ⟨r, rfl⟩).1
    · refine subset_closure (ta.above hf (by rw [hwr]; exact r3) ?_)
      simp only [w]; simp [h0]
  have hslit : ∀ τ, g t - w τ ∈ Complex.slitPlane := fun τ => Or.inl (by rw [Complex.sub_re, hwr]; linarith)
  have hargc : Continuous fun τ => (g t - w τ).arg := continuous_iff_continuousAt.2 fun τ =>
    (Complex.continuousAt_arg (hslit τ)).comp (f := fun τ => g t - w τ) (continuousAt_const.sub hwC.continuousAt)
  obtain ⟨k, hk⟩ := N29_13Fin.lift_const (S := Icc 0 c) (f := fun τ => (g t - w τ).arg + F.L (w τ) (g t))
    (g := fun τ => low (F.F (g t) - F.F (w τ))) (B := fun τ => F.F (g t) - F.F (w τ)) isPreconnected_Icc ⟨0, le_rfl, hc0.le⟩
    (hargc.continuousOn.add
      (h.lift_cont hwC.continuousOn continuousOn_const fun τ _ => (hne τ).symm))
    (low_cont.comp (continuousOn_const.sub (F.F.continuous.comp hwC).continuousOn) fun τ hτ => hdom (hwu τ hτ) (hne τ))
    (fun τ _ => h.argOf_add (hne τ).symm (N27_3Fin.argOf_arg (sub_ne_zero.2 (hne τ))))
    (fun τ hτ => low_arg (hdom (hwu τ hτ) (hne τ)).2)
  have e0 := hk 0 ⟨le_rfl, hc0.le⟩
  have ec := hk c ⟨hc0.le, le_rfl⟩
  have en := hn r r4
  have em := hm r s r5
  simp only [hw0, hwc] at e0 ec
  rw [r1] at en
  rw [r2, hs] at em
  have hp : low (F.F (g t) - F.F (f r)) = 0 := by
    rw [← hs]
    exact low_pos (by rw [Complex.sub_im, h.real, h.real, sub_zero]) (by rw [Complex.sub_re]; exact sub_pos.2 (h.mono r5))
  have h1 : k = m := turn_inj (by linarith)
  have h2 : n = k := turn_inj (by linarith)
  have := hn v hvt
  rw [h2, h1] at this
  exact this

end IGBlueprint.Lib.N79_1RulOrd
