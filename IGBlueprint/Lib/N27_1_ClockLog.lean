import IGBlueprint.Lib.N27_1_StageLog
import IGBlueprint.Lib.N27_1_ReadLogStage

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N29_1

/-- The regularity of the log clock of a sampled ray. -/
def regularLog (U : Window) (γ : Ray) : Prop :=
  let J := {t | Ray.live U γ t}
  let v := Ray.logPath U γ
  IsOpen J ∧ J.Nonempty ∧ (∀ t ∈ J, Iic t ⊆ J) ∧ ContinuousOn v J ∧
    InjOn v J ∧ Tendsto (Complex.re ∘ v) atBot atBot ∧
    ∀ t ∈ J, Complex.exp (v t) = (Ray.atClock U γ t).η t

theorem ClockLog {U : Window} {γ : Ray}
    (ho : ∀ n, Ray.endTime U γ n < Ray.endTime U γ (n+1) ∧
      ∀ t ≤ Ray.endTime U γ n, (γ n).absolute t = (γ (n+1)).absolute t)
    (he : Exhausts U (exhauster U)) (hs : ∀ n, logStage (exhauster U n) (γ n)) :
    regularLog U γ := by
  have hmono : StrictMono (Ray.endTime U γ) := strictMono_nat_of_lt_succ fun m => (ho m).1
  have hstage : ∀ n, ContinuousOn (γ n).tipLog (Iic (Ray.endTime U γ n)) ∧
      InjOn (γ n).tipLog (Iic (Ray.endTime U γ n)) ∧
      (∀ t ∈ Iic (Ray.endTime U γ n), Complex.exp ((γ n).tipLog t) = (γ n).η t) ∧
      Tendsto (Complex.re ∘ (γ n).tipLog) atBot atBot :=
    fun n => StageLog (he.1 n).1 (hs n)
  have hread : ∀ n t, t ≤ Ray.endTime U γ n →
      Ray.logPath U γ t = (γ n).tipLog t ∧ Ray.atClock U γ t = (γ n).absolute t :=
    fun n t ht => ReadLogStage ho ht
  have hlt : ∀ t, Ray.live U γ t → ∃ n, t < Ray.endTime U γ n := by
    rintro t ⟨n, hn⟩
    exact ⟨n+1, hn.trans_lt (ho n).1⟩
  have hopen : IsOpen {t | Ray.live U γ t} := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨n, hn⟩ := hlt t ht
    filter_upwards [Iio_mem_nhds hn] with s hs
    exact ⟨n, le_of_lt hs⟩
  refine ⟨hopen, ⟨Ray.endTime U γ 0, 0, le_rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro t ⟨n, hn⟩ s hs
    exact ⟨n, le_trans hs hn⟩
  · intro t ht
    obtain ⟨n, hn⟩ := hlt t ht
    have hmem : Iic (Ray.endTime U γ n) ∈ 𝓝 t := Iic_mem_nhds hn
    have hc : ContinuousAt (γ n).tipLog t := (hstage n).1.continuousAt hmem
    refine (hc.congr ?_).continuousWithinAt
    filter_upwards [hmem] with s hs
    exact (hread n s hs).1.symm
  · rintro s ⟨n, hn⟩ t ⟨m, hm⟩ hst
    have hs' : s ≤ Ray.endTime U γ (max n m) := hn.trans (hmono.monotone (le_max_left n m))
    have ht' : t ≤ Ray.endTime U γ (max n m) := hm.trans (hmono.monotone (le_max_right n m))
    rw [(hread _ s hs').1, (hread _ t ht').1] at hst
    exact (hstage (max n m)).2.1 hs' ht' hst
  · refine (hstage 0).2.2.2.congr' ?_
    filter_upwards [eventually_le_atBot (Ray.endTime U γ 0)] with t ht
    simp only [Function.comp, (hread 0 t ht).1]
  · rintro t ⟨n, hn⟩
    rw [(hread n t hn).1, (hread n t hn).2, (hstage n).2.2.1 t hn]
    show (γ n).η t = (γ n).η (min t t)
    rw [min_self]

end IGBlueprint.Lib.N27_1
