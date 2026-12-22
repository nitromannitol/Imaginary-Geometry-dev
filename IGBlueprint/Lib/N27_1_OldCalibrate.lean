import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N27_1WallGap
import IGBlueprint.Lib.N27_1_LiftPath
import IGBlueprint.Lib.N27_1_OldBranch

/-! 27.1: the old turn calibrated by one bank point. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem OldCalibrate {K : Set ℂ} {g : ℂ → ℂ} {L : ℂ → ℂ → ℝ} {f : Flattening}
    {a : Passage} {s x : ℝ} {e : Side}
    (hc : ContinuousOn g K) (hi : InjOn g K) (hl : PairLift K g L)
    (hcv : Convex ℝ K) (hx : (x : ℂ) ∈ K)
    (hside : ∀ z ∈ K, 0 < z.im → 0 < e.sign * (-f.F (g z)).im)
    (hf : f.straight a s) (ha : a.localArc s) (hg : g x = a.pos s)
    (hcal : ∀ᶠ u in 𝓝[>] s, ∃ r : ℝ, (r : ℂ) ∈ K ∧ 0 < e.sign * (x-r) ∧
      g r = a.pos u ∧ a.arg s u = e.select 0 π + L x r) :
    ∃ m : ℤ, (∀ᶠ u in 𝓝[>] s, f.angle a s u = fullTurn*m) ∧
    ∃ r : ℝ, (r : ℂ) ∈ K ∧ 0 < e.sign * (x-r) ∧
      (f.F (g r)).im = 0 ∧ 0 < (f.F (g r)).re ∧
      e.select 0 π + bankLift f g L x r = fullTurn*m := by

  obtain ⟨m, hm⟩ := OldBranch ha hf
  refine ⟨m, hm.mono fun u h => h.2.2, ?_⟩
  obtain ⟨u, h1, r, hrK, hr, hgr, harg⟩ := (hm.and hcal).exists
  have hrx : (r : ℂ) ≠ x := by
    intro h
    have : r = x := Complex.ofReal_injective h
    rw [this, sub_self, mul_zero] at hr
    exact lt_irrefl _ hr
  refine ⟨r, hrK, hr, by rw [hgr]; exact h1.1, by rw [hgr]; exact h1.2.1, ?_⟩
  have s1 := (hl.2 _ hx _ hrK hrx.symm).2
  have s2 := (hf.1.2 _ (mem_univ (g x)) _ (mem_univ (g r)) (hi.ne hrK hx hrx).symm).2
  have h3 := h1.2.2
  unfold Flattening.angle at h3
  rw [harg, ← hg, ← hgr, s1, s2] at h3
  unfold bankLift
  linarith

end IGBlueprint.Lib.N27_1
