import IGBlueprint.Lib.N27_1_RotatedAngle
import IGBlueprint.Lib.N27_1_ReceiverSlit

/-! 27.1: the continuous angle from the past to a point near a nonzero real point. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N27_1
open N4_2

theorem ReceiverAngle {s u : ℝ} (hsu : s < u) {c : ℝ → ℂ} (hc : ContinuousOn c (Icc s u))
    (hc0 : c s = 0) (hH : ∀ b ∈ Ioc s u, c b ∈ IGBlueprint.H)
    {x' : ℝ} (hx : x' ≠ 0)
    {ε : ℤ} (he : (0 < x' ∧ ε = 0) ∨ (x' < 0 ∧ ε = 1)) :
    ∀ᶠ y in 𝓝 (x' : ℂ), y ∈ IGBlueprint.H →
      ∃ d : ℝ → ℝ, ContinuousOn d (Icc s u) ∧ d s = y.arg ∧
        (∀ b ∈ Icc s u, ArgOf (d b) (y - c b)) ∧
        d u = (y - c u).arg + (ε : ℝ) * (2*π) := by
  have h1 := ReceiverSlit hsu hc hc0 hH hx
  have hcu : 0 < (c u).im := hH u ⟨hsu, le_rfl⟩
  have h2 : ∀ᶠ y in 𝓝 (x' : ℂ), y.im < (c u).im :=
    (isOpen_lt Complex.continuous_im continuous_const).mem_nhds (by simpa using hcu)
  have h3 : ∀ᶠ y in 𝓝 (x' : ℂ), (0 < x' → 0 < y.re) ∧ (x' < 0 → y.re < 0) := by
    rcases lt_or_gt_of_ne hx with h | h
    · have : ∀ᶠ y in 𝓝 (x' : ℂ), y.re < 0 :=
        (isOpen_lt Complex.continuous_re continuous_const).mem_nhds (by simpa using h)
      exact this.mono fun y hy => ⟨fun h' => absurd h' (not_lt.2 h.le), fun _ => hy⟩
    · have : ∀ᶠ y in 𝓝 (x' : ℂ), 0 < y.re :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simpa using h)
      exact this.mono fun y hy => ⟨fun _ => hy, fun h' => absurd h' (not_lt.2 h.le)⟩
  filter_upwards [h1, h2, h3] with y hs hyu hyx hy
  have hyim : 0 < y.im := hy
  have hnz : ∀ b ∈ Icc s u, y - c b ≠ 0 := fun b hb e =>
    Complex.slitPlane_ne_zero (hs b hb) (by rw [e, mul_zero])
  refine ⟨fun b => (Complex.I * (y - c b)).arg - π / 2 + (ε : ℝ) * (2 * π), ?_, ?_, ?_, ?_⟩
  · refine (ContinuousOn.sub (fun b hb => ?_) continuousOn_const).add continuousOn_const
    have h4 : ContinuousWithinAt (fun b => Complex.I * (y - c b)) (Icc s u) b :=
      continuousWithinAt_const.mul (continuousWithinAt_const.sub (hc b hb))
    exact (Complex.continuousAt_arg (hs b hb)).tendsto.comp h4
  · have hsm : s ∈ Icc s u := left_mem_Icc.2 hsu.le
    have hys : y - c s = y := by rw [hc0, sub_zero]
    have hy0 : y ≠ 0 := hys ▸ hnz s hsm
    have R := RotatedAngle hy0
    dsimp only
    rw [hys]
    rcases he with ⟨hxp, rfl⟩ | ⟨hxn, rfl⟩
    · rw [R.2.2.1 hyim (hyx.1 hxp)]
      simp
    · have h := R.2.2.2 hyim (hyx.2 hxn)
      push_cast
      rw [one_mul]
      exact h
  · intro b hb
    have R := (RotatedAngle (hnz b hb)).1
    rcases he with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · simpa using R
    · have h2pi : ArgOf (2 * π) 1 := by
        refine ⟨one_ne_zero, ?_⟩
        unfold IGBlueprint.cis
        push_cast
        rw [Complex.exp_two_pi_mul_I]
        simp
      have h := N4_5X.argOf_mul R h2pi
      rw [mul_one] at h
      simpa using h
  · have him : (y - c u).im < 0 := by
      rw [Complex.sub_im]
      linarith
    dsimp only
    rw [(RotatedAngle (hnz u (right_mem_Icc.2 hsu.le))).2.1 him]

end IGBlueprint.Lib.N27_1
