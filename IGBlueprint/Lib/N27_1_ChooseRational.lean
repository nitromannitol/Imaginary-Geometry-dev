import IGBlueprint.Lib.N27_1_OppositeCut
import IGBlueprint.Lib.N27_1_CircleStop
import IGBlueprint.Lib.N27_1_CircleTrace
import IGBlueprint.Lib.N27_1_FinalArc
import IGBlueprint.Lib.N27_1_FirstClear
import IGBlueprint.Lib.N27_1_RationalBefore
import IGBlueprint.Lib.N27_1_CutComponent
import IGBlueprint.Lib.N22_1CutContinuity

/-! Node 27.1, card 231: a rational cut with access data exists on a stopped ray. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib LQGMetric
open TipCut

theorem ChooseRational {O : Window} {a : PlaneRay} (hs : a.stoppedAt O)
    (ha : a.admissibleTo (a.exitTime O)) (ho : ball (0 : ℂ) (1/2) ⊆ points O)
    (hl : ContinuousOn a.tipLog (Iic (a.exitTime O)) ∧ InjOn a.tipLog (Iic (a.exitTime O)) ∧
      ∀ t ≤ a.exitTime O, Complex.exp (a.tipLog t) = a.η t)
    (hx : ∀ s : ℚ, (s : ℝ) ≤ a.exitTime O → a.X s ∈ Ioo 0 fullTurn) :
    ∃ s : ℚ, rationalAccess a s := by
  obtain ⟨hTO, hdist, hfirst⟩ := CircleStop hs ha ho
  obtain ⟨hcomp, _, hI, hKb, hmem, _⟩ := CircleTrace hs ha ho
  have hc : Continuous a.η := (N22_1.continuous_stopped_plane hs ha).1.2
  have h0 : Tendsto a.η atBot (𝓝 0) := ha.1.1
  have hsub : Iic (a.exitTime tipBall) ⊆ Iic (a.exitTime O) := Iic_subset_Iic.2 hTO
  obtain ⟨u, hu, hinj⟩ := FinalArc (hl.1.mono hsub) (hl.2.1.mono hsub)
    (fun t ht => hl.2.2 t (ht.trans hTO))
  have hn : ‖a.η (a.exitTime tipBall)‖ = 1/2 := by
    have h := hdist
    rw [tipPoint, dist_eq_norm, add_sub_cancel_right] at h
    exact h
  have hclear := FirstClear hc h0 hn hfirst hu hinj
  have hσ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 ≤ σ*(tipPoint a).re := by
    rcases le_total 0 (tipPoint a).re with h | h
    · exact ⟨1, Or.inl rfl, by linarith⟩
    · exact ⟨-1, Or.inr rfl, by linarith⟩
  obtain ⟨σ, hσ, hsp⟩ := hσ
  obtain ⟨q, hqK, hqn, hqim, hqseg, hqb, hqd⟩ :=
    OppositeCut hcomp hI hKb hmem hdist hσ hsp
  obtain ⟨s, hsT, hsx, hsc, hsq, hsn⟩ :=
    RationalBefore (a := a) (T := a.exitTime tipBall) (q := q) hqK hqn hclear
      (fun s h => hx s (h.le.trans hTO))
  exact ⟨s, CutComponent hc h0 hKb hdist hσ hsp hsT hsx hsc hsq hsn hqim hqseg hqb hqd⟩

end IGBlueprint.Lib.N27_1
