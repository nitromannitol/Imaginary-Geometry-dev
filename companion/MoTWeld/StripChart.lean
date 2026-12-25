import MoTWeld.Dictionary

/-!
# The strip chart of a bead, its two shores and their lengths

A bead of `MoT` is a field `h` on the half-plane with the marked points `0` and `∞`. The bead of Section 76 is the same surface on the strip
`ℝ × (0, π)`, that is the field `chg γ quantumStrip exp h`. The length of a shore of the strip is the length of the bank of `h` (`edgeLen_shore`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Weld

open MoT.Anc

theorem points_strip : points quantumStrip = stripArea := by
  have h : IsOpen stripArea :=
    (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const)
  exact h.interior_eq

theorem mem_strip {z : ℂ} : z ∈ points quantumStrip ↔ 0 < z.im ∧ z.im < π := by rw [points_strip]; rfl

theorem mem_hWin {z : ℂ} : z ∈ points hWin ↔ 0 < z.im := Iff.rfl

theorem exp_inj_strip : InjOn Complex.exp (points quantumStrip) := by
  intro z hz w hw h
  rw [mem_strip] at hz hw
  refine Complex.exp_inj_of_neg_pi_lt_of_le_pi ?_ ?_ ?_ ?_ h <;> linarith [Real.pi_pos]

/-- The chart `exp` of the strip. -/
theorem conf_exp : Conf Complex.exp quantumStrip hWin where
  diff := Complex.differentiable_exp.differentiableOn
  inj := exp_inj_strip
  maps z hz := by
    rw [mem_strip] at hz
    rw [mem_hWin, Complex.exp_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2)

theorem confOnto_exp : ConfOnto Complex.exp quantumStrip hWin := by
  refine ⟨conf_exp.diff, conf_exp.maps, conf_exp.inj, fun w hw => ?_⟩
  rw [mem_hWin] at hw
  have h0 : w ≠ 0 := fun h => by simp [h] at hw
  refine ⟨Complex.log w, ?_, Complex.exp_log h0⟩
  rw [mem_strip, Complex.log_im]
  refine ⟨?_, ?_⟩
  · rcases (Complex.arg_nonneg_iff.2 hw.le).lt_or_eq with h | h
    · exact h
    · exact absurd (Complex.arg_eq_zero_iff.1 h.symm).2 hw.ne'
  · exact (Complex.arg_lt_pi_iff.2 (.inr hw.ne'))

/-- The turn of the strip, which exchanges its ends and its shores. -/
theorem conf_turn : Conf (fun z => π * Complex.I - z) quantumStrip quantumStrip where
  diff := by fun_prop
  inj z _ w _ h := by simpa using h
  maps z hz := by
    rw [mem_strip] at hz ⊢
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re]
    constructor <;> linarith [hz.1, hz.2]

/-- The chart in which the shore `s` of a bead is the real line: `exp` for the right shore, `exp (πi - z)` for the left one. -/
def shoreChart : Side → ℂ → ℂ
  | .left => fun z => Complex.exp (π * Complex.I - z)
  | .right => Complex.exp

theorem conf_shoreChart (s : Side) : Conf (shoreChart s) quantumStrip hWin := by
  cases s
  · exact conf_exp.comp conf_turn
  · exact conf_exp

theorem shoreChart_real (s : Side) (y : ℝ) : shoreChart s y = ((s.sign * Real.exp (s.sign * y) : ℝ) : ℂ) := by
  cases s
  · simp only [shoreChart, Side.sign, Complex.exp_sub, Complex.exp_pi_mul_I]
    push_cast
    rw [neg_one_mul, neg_one_mul, Complex.exp_neg, neg_div, one_div]
  · simp [shoreChart, Side.sign]

/-- **The shores of a bead** in one formula. -/
theorem stripShore_exp (γ : ℝ) (h : HField) (s : Side) :
    stripShore (chg γ quantumStrip Complex.exp h) s = chg γ quantumStrip (shoreChart s) h := by
  cases s
  · rw [stripShore_left γ, chg_comp γ conf_exp conf_turn]; rfl
  · rw [stripShore_right]; rfl

theorem flatEdge_strip : FlatEdge quantumStrip univ := by
  refine ⟨isOpen_univ, fun x _ => ⟨π, Real.pi_pos, ?_⟩⟩
  ext z
  simp only [mem_inter_iff, mem_strip, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h2, h1⟩
  · rintro ⟨h2, h1⟩
    refine ⟨⟨h1, ?_⟩, h2⟩
    have h3 : |(z - x).im| ≤ ‖z - x‖ := Complex.abs_im_le_norm _
    rw [Metric.mem_ball, dist_eq_norm] at h2
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at h3
    linarith [le_abs_self z.im]

theorem edgeChart_shore (s : Side) :
    EdgeChart (shoreChart s) quantumStrip hWin univ {0}ᶜ (fun y => s.sign * Real.exp (s.sign * y)) := by
  refine ⟨conf_shoreChart s, flatEdge_strip, fun y _ => ⟨?_, ?_⟩⟩
  · have := (Real.exp_pos (s.sign * y)).ne'
    cases s <;> simp [Side.sign]
  · rw [← shoreChart_real]
    have : Continuous (shoreChart s) := by
      cases s
      · exact Complex.continuous_exp.comp (continuous_const.sub continuous_id)
      · exact Complex.continuous_exp
    exact this.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- **The length of a shore**: the length on the shore `s` of the strip, read as distance `exp (± y)` in the half-plane, is the length of
the bank `s`. -/
theorem edgeLen_shore {γ : ℝ} {h : HField} (H : EdgeRule γ hWin {0}ᶜ h) (s : Side) :
    (edgeLen γ univ (stripShore (chg γ quantumStrip Complex.exp h) s)).map (fun y => Real.exp (s.sign * y)) = bankLen γ h s := by
  have h1 := (H (fun _ => 0) continuousOn_const quantumStrip (shoreChart s) univ _ (edgeChart_shore s)).2.2
  have e0 : h + regular hWin (fun _ => (0 : ℝ)) = h := by
    rw [Lib.N25_2.regular_zero, add_zero]
  rw [e0, ← stripShore_exp] at h1
  have me : Measurable fun y : ℝ => Real.exp (s.sign * y) := by fun_prop
  ext B hB
  rw [Measure.map_apply me hB, h1 _ (subset_univ _) (me hB)]
  simp only [mul_zero, Real.exp_zero, ENNReal.ofReal_one, lintegral_one, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  rw [edgeLen_half]
  unfold bankLen
  rw [Measure.restrict_apply hB, Measure.map_apply (measurable_const_mul _) (hB.inter measurableSet_Ioi)]
  congr 1
  ext x
  have hs : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]
  simp only [mem_image, mem_preimage, mem_inter_iff, mem_Ioi]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [← mul_assoc, hs, one_mul]; exact ⟨hy, Real.exp_pos _⟩
  · rintro ⟨h2, h3⟩
    refine ⟨s.sign * Real.log (s.sign * x), ?_, ?_⟩
    · rw [← mul_assoc, hs, one_mul, Real.exp_log h3]; exact h2
    · rw [← mul_assoc s.sign s.sign, hs, one_mul, Real.exp_log h3, ← mul_assoc, hs, one_mul]

end MoT.Weld
