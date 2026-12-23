import IGBlueprint.Lib.N47_2FinPieStp
import IGBlueprint.Lib.N47_2FinSliFib
import IGBlueprint.Lib.N43_5FinInF
import IGBlueprint.Lib.N43_4FinFrm
import IGBlueprint.Lib.N40_1FinSeq

/-!
# Node 47.2, `PieceStep`: the field of a state is the field in the chart of the state

`Lifted`: the current field of a state is the first field in the coordinates of the chart, with a lift of the argument of its derivative.
`lifted_path`: this holds for all states of a program. `lifted_skel`: on the fibres of the data of a state the lift is fixed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_2Fin.Pie

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_2Fin

variable {k : ℝ} {b : Steps} {u : BoundaryPlan} {c : Outward} {ω : HField}

/-- The field of the state is the field `ω` in the chart of the state. -/
def Lifted (k : ℝ) (c : Outward) (ω : HField) : Prop :=
  ∃ a : ℂ → ℝ, Lift H (localCoord c.state.chart) a ∧ c.state.h = coordField hWin (localCoord c.state.chart) a (chi k) ω

theorem lift_id : Lift H (fun z => z) fun _ => 0 :=
  ⟨continuousOn_const, fun z _ => by
    refine ⟨by rw [deriv_id'']; exact one_ne_zero, ?_⟩
    rw [deriv_id'']; simp [cis]⟩

theorem lift_add (y : ℂ) : Lift H (fun z => z + y) fun _ => 0 :=
  ⟨continuousOn_const, fun z _ => by
    have h : deriv (fun z : ℂ => z + y) z = 1 := by simp
    refine ⟨by rw [h]; exact one_ne_zero, ?_⟩
    rw [h]; simp [cis]⟩

/-- **One more chart.** -/
theorem lifted_comp {f : SphereMap} {g : ℂ → ℂ} {F : SphereMap} {a' : ℂ → ℝ} {q : Curve} {h h' : HField} (hf : Geo f q) (hh : Hol f)
    (hg : Conf g) (hgl : Lift H g a') (hF : ∀ z ∈ H, F (pt z) = f (pt (g z)))
    (hl : ∃ a : ℂ → ℝ, Lift H (localCoord f) a ∧ h = coordField hWin (localCoord f) a (chi k) ω)
    (hh' : h' = pullAdd hWin g (fun z => -chi k * a' z) h) :
    ∃ a : ℂ → ℝ, Lift H (localCoord F) a ∧ h' = coordField hWin (localCoord F) a (chi k) ω := by
  obtain ⟨a, h1, rfl⟩ := hl
  have hc := hf.conf hh
  have he : EqOn (localCoord F) (localCoord f ∘ g) H := fun z hz => by
    show value (F (pt z)) = value (f (pt (g z)))
    rw [hF z hz]
  refine ⟨fun z => a (g z) + a' z, N43_4Fin.lift_congr (N14_1.lift_comp_on N1_2.isOpen_H N1_2.isOpen_H hc.hol hg.hol hg.maps h1 hgl) he, ?_⟩
  rw [hh']
  unfold coordField
  have e1 : ContinuousOn (fun z => -chi k * a z) H := continuousOn_const.mul h1.1
  have e2 : ContinuousOn (fun z => -chi k * a' z) H := continuousOn_const.mul hgl.1
  rw [hc.pullAdd_comp hg e1 e2]
  refine pullAdd_congr (fun z hz => (he hz).symm) (fun z _ => ?_) ω
  ring

theorem lifted_start (h : HField) : Lifted k (Outward.atStage k b u h 0) h := by
  refine ⟨fun _ => 0, ?_, ?_⟩
  · exact lift_add ((0 : ℝ) : ℂ)
  · show pullAdd hWin (fun z => z + ((0 : ℝ) : ℂ)) (fun _ => 0) h = pullAdd hWin (fun z => z + ((0 : ℝ) : ℂ)) (fun z => -chi k * 0) h
    simp only [mul_zero]

/-- **One step.** -/
theorem lifted_step (h : St k b u c) (hg : N42_1Fin.Launch k u c) (hl : Lifted k c ω) : Lifted k (c.step k u) ω := by
  by_cases he : c.ended u
  · rwa [step_ended he]
  obtain ⟨hd, i, hi, hidx⟩ := exists_turn he
  obtain ⟨hfit, hhol⟩ := h.live hd
  by_cases hr : c.state.runs k i.θ
  · rw [step_flow he hidx hr]
    have hs := (hg i hidx hr).ok
    rcases lt_or_eq_of_le (le_top : ftime c k i ≤ ⊤) with ht | ht
    · rw [flow_fin ht]
      have ht' : ((ftime c k i).toNNReal : ℝ≥0∞) ≤ (c.state.strand k i.θ).life := by
        rw [ENNReal.coe_toNNReal ht.ne]; exact min_le_right _ _
      refine lifted_comp hfit.geo hhol (N40_1Fin.conf_unzip hs.reg ht')
        (N43_5Fin.lift_unzip hs.reg.drv hs.reg.drv0 (NNReal.coe_nonneg _)) (fun z hz => ?_) hl ?_
      · exact congrArg c.state.chart ((hs.reg.unzip ht').1 z hz)
      · show Stage.active _ _ _ _ = _
        rw [N40_1Fin.active_eq]
        refine pullAdd_congr (fun z _ => rfl) (fun z _ => ?_) _
        show chi k * _ = -chi k * -_
        ring
    · rw [flow_top ht]; exact hl
  · rw [step_walk he hidx hr]
    rcases lt_or_eq_of_le (le_top : wtime c k i ≤ ⊤) with ht | ht
    · rw [walk_fin ht]
      refine lifted_comp hfit.geo hhol (conf_shift _) (lift_add _) (fun z _ => rfl) hl ?_
      show pullAdd _ _ _ _ = _
      simp only [mul_zero]
    · rw [walk_top ht]; exact hl

/-- **All states of a program.** -/
theorem lifted_path {h : HField} (hP : N42_1Fin.Path k b u h) (n : ℕ) : Lifted k (Outward.atStage k b u h n) h := by
  induction n with
  | zero => exact lifted_start h
  | succ n ih => rw [atStage_succ]; exact lifted_step (hP.st n) (hP.launch n) ih

/-- **The lift of the data of a state.** -/
theorem lifted_skel {S : Skel} (hS : Conf (localCoord S.f)) (hm : ContinuousOn S.m H) (hc : Same c (S.out ω)) (hd : c.state.done = false)
    (hl : Lifted k c ω) :
    ∃ a : ℂ → ℝ, Lift H (localCoord S.f) a ∧ ∀ h : HField, S.fld h = coordField hWin (localCoord S.f) a (chi k) h := by
  obtain ⟨a, h1, h2⟩ := hl
  rw [show c.state.chart = S.f from hc.f] at h1 h2
  rw [show c.state.h = S.fld ω from hc.h hd] at h2
  refine ⟨a, h1, fun h => N25_2Pin.fld_ext fun φ => ?_⟩
  have h3 : ContinuousOn (fun z => -chi k * a z) H := continuousOn_const.mul h1.1
  have h4 := congrArg (fun g : HField => g φ) h2
  unfold Skel.fld coordField at h4 ⊢
  rw [hS.pull hm, hS.pull h3] at h4 ⊢
  linarith

end IGBlueprint.Lib.N47_2Fin.Pie
