import IGBlueprint.Lib.N29_1

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N29_1

theorem ReadLogStage {U : Window} {γ : Ray}
    (ho : ∀ n, Ray.endTime U γ n < Ray.endTime U γ (n+1) ∧
      ∀ t ≤ Ray.endTime U γ n, (γ n).absolute t = (γ (n+1)).absolute t)
    {n : ℕ} {t : ℝ} (ht : t ≤ Ray.endTime U γ n) :
    Ray.logPath U γ t = (γ n).tipLog t ∧ Ray.atClock U γ t = (γ n).absolute t := by
  have hmono : StrictMono (Ray.endTime U γ) := strictMono_nat_of_lt_succ fun m => (ho m).1
  have hrec : ∀ i m, i ≤ m → ∀ u ≤ Ray.endTime U γ i, (γ i).absolute u = (γ m).absolute u := by
    intro i m him u hu
    induction m, him using Nat.le_induction with
    | base => rfl
    | succ m him ih => exact ih.trans ((ho m).2 u (hu.trans (hmono.monotone him)))
  set i := sInf {m | t ≤ Ray.endTime U γ m} with hi
  have hti : t ≤ Ray.endTime U γ i := Nat.sInf_mem (s := {m | t ≤ Ray.endTime U γ m}) ⟨n, ht⟩
  have hin : i ≤ n := Nat.sInf_le (s := {m | t ≤ Ray.endTime U γ m}) ht
  have hclock : Ray.atClock U γ t = (γ n).absolute t := by
    show (γ i).absolute t = (γ n).absolute t
    exact hrec i n hin t hti
  refine ⟨?_, hclock⟩
  show (Ray.atClock U γ t).tipLog t = (γ n).tipLog t
  rw [hclock]
  exact tipLog_absolute le_rfl

end IGBlueprint.Lib.N27_1
