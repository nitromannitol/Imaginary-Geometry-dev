import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N27_1WallGap
import IGBlueprint.Lib.ArcTurn
import IGBlueprint.Lib.N27_1_BankChange
import IGBlueprint.Lib.N27_1_LiftPath

/-! 27.1: the change of the bank lift from a real point to an interior point. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem LiftChange {K : Set ℂ} {g : ℂ → ℂ} {L : ℂ → ℂ → ℝ} {f : Flattening}
    (hc : ContinuousOn g K) (hi : InjOn g K) (hl : PairLift K g L)
    (hf : PairLift univ f.F f.L) {x : ℝ} (hx : (x : ℂ) ∈ K) (hz : f.F (g x) = 0)
    {e : Side} {r : ℝ} (hr : 0 < e.sign * (x-r))
    (hr0 : (f.F (g r)).im = 0) (hr1 : 0 < (f.F (g r)).re)
    {w : unitInterval → ℂ} (hw : Continuous w)
    (hK : ∀ t, w t ∈ K) (hn : ∀ t, w t ≠ (x : ℂ))
    (hw0 : w 0 = r)
    (hu : ∀ t, 0 < t → 0 < (w t).im)
    (hv : ∀ t, 0 < t → 0 < e.sign * (-f.F (g (w t))).im) :
    bankLift f g L x (w 1) - bankLift f g L x r =
      Flattening.halfArg e (-f.F (g (w 1))) - ((x : ℂ) - w 1).arg - e.select 0 π := by

  obtain ⟨cont, harg⟩ := LiftPath hc hi hl hf hx hz hw hK hn
  have cu : Continuous fun t => (x : ℂ) - w t := continuous_const.sub hw
  have cv : Continuous fun t => -f.F (g (w t)) :=
    (f.F.continuous.comp (hc.comp_continuous hw hK)).neg
  have nu : ∀ t, (x : ℂ) - w t ≠ 0 := fun t => sub_ne_zero.2 (hn t).symm
  have nv : ∀ t, -f.F (g (w t)) ≠ 0 := fun t => neg_ne_zero.2 fun h =>
    hi.ne (hK t) hx (hn t) (f.F.injective (h.trans hz.symm))
  have hcase : ∀ t : unitInterval, t = 0 ∨ 0 < t := fun t => by
    rcases t.2.1.lt_or_eq with h | h
    · exact Or.inr (Subtype.coe_lt_coe.1 h)
    · exact Or.inl (Subtype.ext h.symm)
  have him : ∀ t, ((x : ℂ) - w t).im = -(w t).im := fun t => by simp
  have h1 : (0 : unitInterval) < 1 := Subtype.coe_lt_coe.1 (show (0 : ℝ) < 1 from one_pos)
  have h := BankChange (e := e) (u := fun t => (x : ℂ) - w t) (v := fun t => -f.F (g (w t)))
    (B := fun t => bankLift f g L x (w t)) cu cv cont nu nv
    (fun t => by
      rw [him]
      rcases hcase t with rfl | ht
      · rw [hw0]
        simp
      · have := hu t ht
        linarith)
    (fun t => by
      rcases hcase t with rfl | ht
      · rw [hw0]
        simp [hr0]
      · exact (hv t ht).le)
    harg (r := x - r) (l := -(f.F (g r)).re) hr (by linarith)
    (by
      rw [hw0]
      push_cast
      rfl)
    (by
      rw [hw0]
      exact Complex.ext (by simp) (by simp [hr0]))
    (by
      show ((x : ℂ) - w 1).im < 0
      rw [him]
      have := hu 1 h1
      linarith)
    (hv 1 h1)
  rw [hw0] at h
  exact h

end IGBlueprint.Lib.N27_1
