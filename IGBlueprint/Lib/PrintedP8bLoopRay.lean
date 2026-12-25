import IGBlueprint.Lib.PrintedP8bLoopArc
import IGBlueprint.Lib.PrintedP8bChartDisc

/-!
# Angles in two charts, and an arc which fills a half line

`arg_change`: an angle of one chart at a point gives an angle of another chart there. `ray_after`, `ray_before`:
if a chart makes an arc straight, then the short half lines of the chart consist of points of the arc.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.PrintedP8bLoopTwo

open IGBlueprint
open IGBlueprint.Lib.N29_13Fin
open IGBlueprint.Lib.N27_1Fin (argOf_diff)
open IGBlueprint.Lib.PrintedP8bLoopGap

variable {y : ℝ → ℂ} {t ρ ρ' : ℝ} {G F : ℂ → ℂ} {Λ Θ : ℂ → ℂ → ℝ} {e : Side} {p : ℂ}

theorem turn_ray {i : ℤ} {z : ℂ} (h : ArgOf (fullTurn * i) z) : z.im = 0 ∧ 0 < z.re := by
  have h1 : fullTurn * (i : ℝ) = i * (2 * π) := mul_comm _ _
  have h2 : fullTurn * (i : ℝ) = ((2 * i : ℤ) : ℝ) * π := by unfold fullTurn; push_cast; ring
  constructor
  · rw [N27_3Fin.argOf_im h, h2, Real.sin_int_mul_pi, mul_zero]
  · rw [N27_3Fin.argOf_re h, h1, Real.cos_int_mul_two_pi, mul_one]
    exact norm_pos_iff.2 h.1

/-- Half a turn on the side `e` turns the direction. -/
theorem arg_flip {φ : ℝ} {z : ℂ} (e : Side) (h : ArgOf φ z) : ArgOf (φ + e.sign * π) (-z) := by
  cases e
  · have h1 := N27_3Fin.argOf_neg' h
    rwa [show φ + Side.left.sign * π = φ - π by simp only [Side.sign]; ring]
  · have h1 := N27_3Fin.argOf_neg h
    rwa [show φ + Side.right.sign * π = φ + π by simp only [Side.sign]; ring]

theorem half_ray {i : ℤ} {z : ℂ} (h : ArgOf (fullTurn * i - e.sign * π) z) : z.im = 0 ∧ z.re < 0 := by
  have h1 := arg_flip e h
  rw [sub_add_cancel] at h1
  obtain ⟨h2, h3⟩ := turn_ray h1
  rw [Complex.neg_im] at h2
  rw [Complex.neg_re] at h3
  exact ⟨by linarith, by linarith⟩

/-- An angle of the first chart gives one of the second chart. -/
theorem arg_change (hG : Chart p ρ G Λ) (hF : Chart p ρ' F Θ) {w : ℂ} (h1 : w ∈ ball p ρ) (h2 : w ∈ ball p ρ')
    (hw : p ≠ w) {φ : ℝ} (h : ArgOf φ (G w)) : ArgOf (φ + (Θ p w - Λ p w)) (F w) := by
  have hL := Complex.exp_log (sub_ne_zero.2 hw.symm)
  have a1 := hG.add (mem_ball_self hG.pos) h1 hw hL
  have a2 := hF.add (mem_ball_self hF.pos) h2 hw hL
  rw [hG.zero, sub_zero] at a1
  rw [hF.zero, sub_zero] at a2
  obtain ⟨i, hi⟩ := argOf_diff h a1
  have a3 := N27_3Fin.argOf_add_turn a2 i
  rwa [show φ + (Θ p w - Λ p w) = (Complex.log (w - p)).im + Θ p w + i * fullTurn by linarith]

/-- The points of the chart on the short half line are points of the arc after its time `t`. -/
theorem ray_after {r : ℝ} (hF : Chart p ρ' F Θ) (htr : t < r) (hc : ContinuousOn y (Icc t r)) (hy : y t = p)
    (h : ∀ v ∈ Ioc t r, y v ∈ ball p ρ' ∧ (F (y v)).im = 0 ∧ 0 < (F (y v)).re) {w : ℂ} (hw : w ∈ ball p ρ')
    (h1 : (F w).im = 0) (h2 : 0 < (F w).re) (h3 : (F w).re ≤ (F (y r)).re) : ∃ v ∈ Ioc t r, y v = w := by
  have hb : ∀ v ∈ Icc t r, y v ∈ ball p ρ' := fun v hv => by
    rcases hv.1.eq_or_lt with h4 | h4
    · rw [← h4, hy]; exact mem_ball_self hF.pos
    · exact (h v ⟨h4, hv.2⟩).1
  obtain ⟨v, hv, h5⟩ := intermediate_value_Icc htr.le (Complex.continuous_re.comp_continuousOn (hF.cont.comp hc hb))
    (show (F w).re ∈ Icc (F (y t)).re (F (y r)).re from ⟨by rw [hy, hF.zero, Complex.zero_re]; exact h2.le, h3⟩)
  have h5 : (F (y v)).re = (F w).re := h5
  have hv' : v ∈ Ioc t r := by
    refine ⟨hv.1.lt_of_ne fun h6 => ?_, hv.2⟩
    rw [← h6, hy, hF.zero, Complex.zero_re] at h5
    linarith
  exact ⟨v, hv', hF.inj (hb v hv) hw (Complex.ext h5 ((h v hv').2.1.trans h1.symm))⟩

/-- The same before the time `t`, on the negative half line. -/
theorem ray_before {r : ℝ} (hF : Chart p ρ' F Θ) (hrt : r < t) (hc : ContinuousOn y (Icc r t)) (hy : y t = p)
    (h : ∀ v ∈ Ico r t, y v ∈ ball p ρ' ∧ (F (y v)).im = 0 ∧ (F (y v)).re < 0) {w : ℂ} (hw : w ∈ ball p ρ')
    (h1 : (F w).im = 0) (h2 : (F w).re < 0) (h3 : (F (y r)).re ≤ (F w).re) : ∃ v ∈ Ico r t, y v = w := by
  have hb : ∀ v ∈ Icc r t, y v ∈ ball p ρ' := fun v hv => by
    rcases hv.2.eq_or_lt with h4 | h4
    · rw [h4, hy]; exact mem_ball_self hF.pos
    · exact (h v ⟨hv.1, h4⟩).1
  obtain ⟨v, hv, h5⟩ := intermediate_value_Icc hrt.le (Complex.continuous_re.comp_continuousOn (hF.cont.comp hc hb))
    (show (F w).re ∈ Icc (F (y r)).re (F (y t)).re from ⟨h3, by rw [hy, hF.zero, Complex.zero_re]; exact h2.le⟩)
  have h5 : (F (y v)).re = (F w).re := h5
  have hv' : v ∈ Ico r t := by
    refine ⟨hv.1, hv.2.lt_of_ne fun h6 => ?_⟩
    rw [h6, hy, hF.zero, Complex.zero_re] at h5
    linarith
  exact ⟨v, hv', hF.inj (hb v hv) hw (Complex.ext h5 ((h v hv').2.1.trans h1.symm))⟩

end IGBlueprint.Lib.PrintedP8bLoopTwo
