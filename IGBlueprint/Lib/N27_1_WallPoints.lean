import IGBlueprint.Lib.N27_1_WallClock
import IGBlueprint.Lib.N27_1Lands

/-! Node 27.1, piece 5: the read points of a usable ray at live and stage times. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open N29_1

namespace Items
namespace WallReadout
variable {k d : ℝ} {e : Side} {R : Reader} {A : Ang} {x : WallSample}

theorem pointR_live (hr : correct WallU R) {v : Ray} (hu : usable WallU v) {t : ℝ}
    (ht : Ray.live WallU v t) :
    pointR R v t = Complex.exp (Ray.logPath WallU v t) + Complex.I := by
  unfold pointR
  rw [(hr.2.2 v hu).2 t ht]

theorem pointR_stage (hr : correct WallU R) {v : Ray} (hu : usable WallU v) {i : ℕ} {t : ℝ}
    (ht : t ≤ Ray.endTime WallU v i) : pointR R v t = (v i).η t + Complex.I := by
  have htl : Ray.live WallU v t := ⟨i, ht⟩
  have hmono : StrictMono (Ray.endTime WallU v) :=
    strictMono_nat_of_lt_succ fun m => (hu.2.2.1 m).1
  have hstep : ∀ n, ∀ r ≤ Ray.endTime WallU v n, (v (n+1)).η r = (v n).η r := by
    intro n r hr'
    have h := congrArg (fun a : PlaneRay => a.η r) ((hu.2.2.1 n).2 r hr')
    have h' : (v n).η (min r r) = (v (n+1)).η (min r r) := h
    rw [min_self] at h'
    exact h'.symm
  obtain ⟨-, -, -, -, -, -, hexp⟩ := hu.1
  rw [pointR_live hr hu htl]
  have h1 : Complex.exp (Ray.logPath WallU v t) = (Ray.atClock WallU v t).η t := hexp t htl
  rw [h1]
  exact atPoint_agree (U := hWin) (z := Complex.I) hmono.monotone hstep ht

theorem contPoint {v : Ray} (hu : usable WallU v) :
    ContinuousOn (fun t => Complex.exp (Ray.logPath WallU v t) + Complex.I)
      {t | Ray.live WallU v t} := by
  obtain ⟨-, -, -, hc, -⟩ := hu.1
  exact (Complex.continuous_exp.comp_continuousOn hc).add continuousOn_const

/-- A closed condition that holds at the rational times of an open set holds at all its times. -/
theorem closed_of_rat {J O : Set ℝ} {C : Set ℂ} {g : ℝ → ℂ} (hJ : IsOpen J) (hO : IsOpen O)
    (hg : ContinuousOn g J) (hC : IsClosed C)
    (h : ∀ q : ℚ, (q : ℝ) ∈ J → (q : ℝ) ∈ O → g q ∈ C) {t : ℝ} (ht : t ∈ J) (htO : t ∈ O) :
    g t ∈ C := by
  have hd : Dense (range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast
  have h1 : t ∈ closure (J ∩ O ∩ range ((↑) : ℚ → ℝ)) :=
    hd.open_subset_closure_inter (hJ.inter hO) ⟨ht, htO⟩
  have h2 : ContinuousWithinAt g (J ∩ O ∩ range ((↑) : ℚ → ℝ)) t :=
    (hg.continuousAt (hJ.mem_nhds ht)).continuousWithinAt
  refine hC.closure_subset_iff.2 ?_ (h2.mem_closure_image h1)
  rintro _ ⟨s, ⟨⟨hsJ, hsO⟩, q, rfl⟩, rfl⟩
  exact h q hsJ hsO

end WallReadout
end Items
end IGBlueprint.Lib.N27_1.Q025
