import IGBlueprint.Lib.N27_2Lift
import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N27_3_RealWindow
import IGBlueprint.Lib.N27_1WallGap
import IGBlueprint.Lib.N27_1_BankReal
import IGBlueprint.Lib.N27_1_SwapPaths
import IGBlueprint.Lib.N27_1_SwapIncrement

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem BankOrder {K : Set ℂ} {g : ℂ → ℂ} {f : Flattening} {e : Side}
    (hc : ContinuousOn g K) (hi : InjOn g K) {L : ℂ → ℂ → ℝ} (hl : PairLift K g L)
    (hf : PairLift univ f.F f.L)
    (hv : Convex ℝ K) (hI : Complex.I ∈ K)
    (hr : ∀ z ∈ K, z.im = 0 → (f.F (g z)).im = 0)
    (hs : ∀ z ∈ K, 0 < z.im → 0 < e.sign * (-f.F (g z)).im)
    {x y : ℝ} (hx : (x : ℂ) ∈ K) (hy : (y : ℂ) ∈ K)
    (hxy : (f.F (g x)).re < (f.F (g y)).re) :
    0 < e.sign * (x-y) := by
  have hn : x ≠ y := fun h => by
    rw [h] at hxy
    exact lt_irrefl _ hxy
  obtain ⟨p, q, cp, cq, p0, q0, p1, q1, hm⟩ := SwapPaths hv hI hx hy hn
  have hm' : ∀ t, p t ∈ K ∧ q t ∈ K ∧ p t ≠ q t ∧ (p t).im = 0 ∧ 0 ≤ (q t).im := fun t => by
    obtain ⟨a, b, c, d, h⟩ := hm t
    refine ⟨a, b, c, d, ?_⟩
    rcases h with h | rfl | rfl
    · exact h.le
    · simp [q0]
    · simp [q1]
  have h := SwapIncrement hc hi hl hf hr hs cp cq hm' (p0.trans q1.symm) (q0.trans p1.symm)
  have h' : bankAngle e (-(f.F (g (p 0)) - f.F (g (q 0))))
      - bankAngle e (f.F (g (p 0)) - f.F (g (q 0)))
      = bankAngle .left (-(p 0 - q 0)) - bankAngle .left (p 0 - q 0) := h
  rw [p0, q0] at h'
  have hv0 : f.F (g x) - f.F (g y) = (((f.F (g x)).re - (f.F (g y)).re : ℝ) : ℂ) := by
    apply Complex.ext <;>
      simp [hr _ hx (Complex.ofReal_im x), hr _ hy (Complex.ofReal_im y)]
  have hr0 : (f.F (g x)).re - (f.F (g y)).re < 0 := sub_neg.2 hxy
  have hn0 : x - y ≠ 0 := sub_ne_zero.2 hn
  rw [hv0, ← Complex.ofReal_sub x y, ← Complex.ofReal_neg, ← Complex.ofReal_neg,
    BankReal e (neg_ne_zero.2 hr0.ne), BankReal e hr0.ne,
    BankReal .left (neg_ne_zero.2 hn0), BankReal .left hn0] at h'
  rw [if_neg (by linarith : ¬ -((f.F (g x)).re - (f.F (g y)).re) < 0), if_pos hr0] at h'
  rcases lt_or_gt_of_ne hn0 with h1 | h1
  · rw [if_neg (by linarith : ¬ -(x-y) < 0), if_pos h1] at h'
    cases e <;> simp only [Side.sign] at h' ⊢ <;> linarith [Real.pi_pos]
  · rw [if_pos (by linarith : -(x-y) < 0), if_neg (by linarith : ¬ x-y < 0)] at h'
    cases e <;> simp only [Side.sign] at h' ⊢ <;> linarith [Real.pi_pos]

end IGBlueprint.Lib.N27_1
