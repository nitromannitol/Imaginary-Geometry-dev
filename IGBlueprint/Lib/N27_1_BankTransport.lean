import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N27_1WallGap
import IGBlueprint.Lib.ArcTurn
import IGBlueprint.Lib.N27_1_BankCancel
import IGBlueprint.Lib.N27_1_LiftChange
import IGBlueprint.Lib.N27_1_InteriorPath

/-! 27.1: transport of the old turn to an interior point. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem BankTransport {K : Set ℂ} {g : ℂ → ℂ} {L : ℂ → ℂ → ℝ} {f : Flattening}
    (hc : ContinuousOn g K) (hi : InjOn g K) (hl : PairLift K g L)
    (hf : PairLift univ f.F f.L) {x : ℝ} (hx : (x : ℂ) ∈ K) (hz : f.F (g x) = 0)
    {e : Side} {r : ℝ} (hr : 0 < e.sign * (x-r))
    (hr0 : (f.F (g r)).im = 0) (hr1 : 0 < (f.F (g r)).re)
    (hcv : Convex ℝ K) (hrK : (r : ℂ) ∈ K)
    (hside : ∀ z ∈ K, 0 < z.im → 0 < e.sign * (-f.F (g z)).im)
    {m : ℤ} (hm : e.select 0 π + bankLift f g L x r = fullTurn*m)
    {z : ℂ} (hzK : z ∈ K) (hzH : 0 < z.im) :
    ((x : ℂ) - z).arg + (e.select (0 : ℤ) 1 : ℤ)*fullTurn + bankLift f g L x z =
      Flattening.halfArg e (-f.F (g z)) + fullTurn*m := by

  have hne : r ≠ x := by
    rintro rfl
    simp at hr
  obtain ⟨w, hw, hwK, hwn, hw0, hw1, hwu⟩ := InteriorPath hcv hrK hne hzK hzH
  have h := LiftChange hc hi hl hf hx hz hr hr0 hr1 hw hwK hwn hw0 hwu
    (fun t ht => hside _ (hwK t) (hwu t ht))
  rw [hw1] at h
  exact BankCancel e h hm

end IGBlueprint.Lib.N27_1
