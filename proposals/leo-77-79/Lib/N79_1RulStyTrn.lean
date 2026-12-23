import IGBlueprint.Lib.N79_1RulOrdAbv
import IGBlueprint.Lib.N79_1RulBasSid

/-!
# Step 1b of 79.1, `StayStep`: turns of a line which has stayed on one side of another one

`near e f`, `far e f`: the two sides of the line `f`, `near .left` is the upper one. `turns_side`: the secants of a line which has stayed on the
closed side `near e` carry, at a contact, the same number of turns as `f`. For the upper side this is `turns_eq` of `N79_1RulOrdTrn`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1RulSty

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1RulOrd
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

variable {f g : ℝ → ℂ} {a b : ℂ} {F : Flattening}

/-- The side `e` of a line. The left side is the upper one. -/
def near (e : Side) (f : ℝ → ℂ) : Set ℂ := e.select (upSet f) (downSet f)
/-- The other side. -/
def far (e : Side) (f : ℝ → ℂ) : Set ℂ := e.select (downSet f) (upSet f)

theorem closed_down (h : Straight F f) {z : ℂ} (hz : z ∈ closure (downSet f)) : (F.F z).im ≤ 0 := by
  have hc : IsClosed {z | (F.F z).im ≤ 0} := isClosed_le (Complex.continuous_im.comp F.F.continuous) continuous_const
  exact closure_minimal (fun w hw => ((h.down w).2 hw).le) hc hz

theorem closed_near (h : Straight F f) {e : Side} {z : ℂ} (hz : z ∈ closure (near e f)) : 0 ≤ -e.sign * (F.F z).im := by
  cases e
  · have := h.closed_up hz; simpa [Side.sign] using this
  · have := closed_down h hz; simpa [Side.sign] using this

theorem far_iff (h : Straight F f) {e : Side} {z : ℂ} : z ∈ far e f ↔ -e.sign * (F.F z).im < 0 := by
  cases e
  · refine (h.down z).symm.trans ?_; simp [Side.sign]
  · refine (h.up z).symm.trans ?_; simp [Side.sign]

theorem mem_near (hf : ProperLine f) {e : Side} {z : ℂ} : z ∈ closure (near e f) ↔ z ∉ far e f := by
  cases e
  · exact N29_5Fin.mem_closure_upSet hf
  · exact N29_5Fin.mem_closure_downSet hf

theorem turns_below (hf : ProperLine f) (hg : ProperLine g) (h : Straight F f) (ta : Tail f a) (tb : Tail g b) (hab : b.im < a.im) :
    ∃ m : ℤ, (∀ r u, r < u → logSecants univ f r u + F.L (f r) (f u) = fullTurn * m) ∧
      ∀ v t, v < t → (∀ w ≤ t, g w ∈ closure (downSet f)) → g t ∈ range f →
        logSecants univ g v t + F.L (g v) (g t) = Flattening.halfArg .right (F.F (g t) - F.F (g v)) + fullTurn * m := by
  set up : ℂ → ℝ := Flattening.halfArg .right with hupd
  have up_cont : ContinuousOn up {w : ℂ | 0 ≤ w.im ∧ w ≠ 0} := by
    refine (N29_13Fin.hf_cont .left).mono fun w hw => ⟨?_, hw.2⟩
    simpa [Side.sign] using hw.1
  have up_arg : ∀ {w : ℂ}, w ≠ 0 → ArgOf (up w) w := fun hw => N29_13Fin.hf_arg .left hw
  have up_pos : ∀ {w : ℂ}, w.im = 0 → 0 < w.re → up w = 0 := fun h h' => N29_13Fin.hf_pos .left h h'
  obtain ⟨m, hm⟩ := turns_first hf h
  refine ⟨m, hm, fun v t hvt hup => ?_⟩
  rintro ⟨s, hs⟩
  obtain ⟨⟨g1, g2⟩, g3⟩ := N29_1.logSecants_spec hg
  obtain ⟨-, f3⟩ := N29_1.logSecants_spec hf
  have hz0 : (F.F (g t)).im = 0 := by rw [← hs]; exact h.real s
  have hdom : ∀ {z : ℂ}, z ∈ closure (downSet f) → g t ≠ z → F.F (g t) - F.F z ∈ {w : ℂ | 0 ≤ w.im ∧ w ≠ 0} := fun {z} hz hne =>
    ⟨by rw [Complex.sub_im, hz0]; linarith [closed_down h hz], sub_ne_zero.2 fun e => hne (F.F.injective e)⟩
  have hgn : ∀ w ∈ Iio t, g t ≠ g w := fun w hw e => (show w < t from hw).ne' (hg.inj e)
  obtain ⟨n, hn⟩ := N29_13Fin.lift_const (S := Iio t) (f := fun w => logSecants univ g w t + F.L (g w) (g t))
    (g := fun w => up (F.F (g t) - F.F (g w))) (B := fun w => F.F (g t) - F.F (g w)) isPreconnected_Iio ⟨v, hvt⟩
    ((g1.comp (f := fun w : ℝ => (w, t)) (by fun_prop) fun w hw => ⟨mem_univ _, mem_univ _, hw⟩).add
      (h.lift_cont hg.cont.continuousOn continuousOn_const fun w hw => (hgn w hw).symm))
    (up_cont.comp (continuousOn_const.sub (F.F.continuous.comp hg.cont).continuousOn) fun w hw =>
      hdom (hup w (le_of_lt hw)) (hgn w hw))
    (fun w hw => h.argOf_add (hgn w hw).symm (g2 (w, t) ⟨mem_univ _, mem_univ _, hw⟩))
    (fun w hw => up_arg (hdom (hup w (le_of_lt hw)) (hgn w hw)).2)
  obtain ⟨r, r1, r2, r3, r4, r5, r6⟩ : ∃ r : ℝ, logSecants univ g r t = (g t - g r).arg ∧ logSecants univ f r s = (f s - f r).arg ∧
      r < 0 ∧ r < t ∧ r < s ∧ r < (g t).re :=
    ((g3 t).and ((f3 s).and ((eventually_lt_atBot 0).and ((eventually_lt_atBot t).and ((eventually_lt_atBot s).and
      (eventually_lt_atBot (g t).re)))))).exists
  set c := a.im - b.im with hc
  have hc0 : 0 < c := sub_pos.2 hab
  let w : ℝ → ℂ := fun τ => a + r - τ * Complex.I
  have hw0 : w 0 = f r := by simp [w, ta.left r r3]
  have hwc : w c = g r := by
    rw [tb.left r r3]
    apply Complex.ext <;> simp [w, ta.re, tb.re, hc]
  have hwr : ∀ τ, (w τ).re = r := fun τ => by simp [w, ta.re]
  have hwC : Continuous w := by fun_prop
  have hne : ∀ τ, g t ≠ w τ := fun τ e => r6.ne' (by rw [e, hwr])
  have hwu : ∀ τ ∈ Icc 0 c, w τ ∈ closure (downSet f) := fun τ hτ => by
    rcases hτ.1.eq_or_lt with h0 | h0
    · rw [← h0, hw0]; exact (hf.subset_closure_sides ⟨r, rfl⟩).2
    · refine subset_closure (N79_1RulBas.below ta hf (by rw [hwr]; exact r3) ?_)
      simp only [w]; simp [h0]
  have hslit : ∀ τ, g t - w τ ∈ Complex.slitPlane := fun τ => Or.inl (by rw [Complex.sub_re, hwr]; linarith)
  have hargc : Continuous fun τ => (g t - w τ).arg := continuous_iff_continuousAt.2 fun τ =>
    (Complex.continuousAt_arg (hslit τ)).comp (f := fun τ => g t - w τ) (continuousAt_const.sub hwC.continuousAt)
  obtain ⟨k, hk⟩ := N29_13Fin.lift_const (S := Icc 0 c) (f := fun τ => (g t - w τ).arg + F.L (w τ) (g t))
    (g := fun τ => up (F.F (g t) - F.F (w τ))) (B := fun τ => F.F (g t) - F.F (w τ)) isPreconnected_Icc ⟨0, le_rfl, hc0.le⟩
    (hargc.continuousOn.add
      (h.lift_cont hwC.continuousOn continuousOn_const fun τ _ => (hne τ).symm))
    (up_cont.comp (continuousOn_const.sub (F.F.continuous.comp hwC).continuousOn) fun τ hτ => hdom (hwu τ hτ) (hne τ))
    (fun τ _ => h.argOf_add (hne τ).symm (N27_3Fin.argOf_arg (sub_ne_zero.2 (hne τ))))
    (fun τ hτ => up_arg (hdom (hwu τ hτ) (hne τ)).2)
  have e0 := hk 0 ⟨le_rfl, hc0.le⟩
  have ec := hk c ⟨hc0.le, le_rfl⟩
  have en := hn r r4
  have em := hm r s r5
  simp only [hw0, hwc] at e0 ec
  rw [r1] at en
  rw [r2, hs] at em
  have hp : up (F.F (g t) - F.F (f r)) = 0 := by
    rw [← hs]
    exact up_pos (by rw [Complex.sub_im, h.real, h.real, sub_zero]) (by rw [Complex.sub_re]; exact sub_pos.2 (h.mono r5))
  have h1 : k = m := turn_inj (by linarith)
  have h2 : n = k := turn_inj (by linarith)
  have := hn v hvt
  rw [h2, h1] at this
  exact this

/-- **The turns of a line which has stayed on the side `e`.** -/
theorem turns_side (e : Side) (hf : ProperLine f) (hg : ProperLine g) (h : Straight F f) (ta : Tail f a) (tb : Tail g b)
    (hab : 0 < -e.sign * (b.im - a.im)) :
    ∃ m : ℤ, (∀ r u, r < u → logSecants univ f r u + F.L (f r) (f u) = fullTurn * m) ∧
      ∀ v t, v < t → (∀ w ≤ t, g w ∈ closure (near e f)) → g t ∈ range f →
        logSecants univ g v t + F.L (g v) (g t) = Flattening.halfArg e (F.F (g t) - F.F (g v)) + fullTurn * m := by
  cases e
  · exact turns_eq hf hg h ta tb (by simpa [Side.sign] using hab)
  · exact turns_below hf hg h ta tb (by simpa [Side.sign] using hab)

/-- A point far to the left on the side where the second line starts. -/
theorem tail_near (e : Side) (ta : Tail f a) (hf : ProperLine f) {z : ℂ} (hz : z.re < 0) (hi : 0 < -e.sign * (z.im - a.im)) : z ∈ near e f := by
  cases e
  · exact ta.above hf hz (by simpa [Side.sign] using hi)
  · exact N79_1RulBas.below ta hf hz (by simpa [Side.sign] using hi)

end IGBlueprint.Lib.N79_1RulSty
