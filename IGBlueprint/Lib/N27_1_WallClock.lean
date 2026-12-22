import IGBlueprint.Lib.N27_1Pieces
import IGBlueprint.Lib.N27_1Law
import IGBlueprint.Lib.N27_1_StageOrder
import IGBlueprint.Lib.N27_1_ReadLogStage
import IGBlueprint.Lib.N27_1FreshClear
import IGBlueprint.Lib.N27_1StopAgree
import IGBlueprint.Lib.N27_1TermIndex

/-! # Piece 5d of node 27.1: the wall ray runs a regular clock -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open TipCut
open N22_1 InteractingSLE.GFF
open RefLaw RefScale RefSucc
open InteractingSLE.Chart (pullField)
open N25_2

namespace Items

section
namespace WallReadout

variable {k d : ℝ} {e : Side} {x : WallSample} {R : Reader}

/-- The stages of a typical wall ray increase and agree. -/
theorem wallOrder (hk : flowing k) (ht : typical k e d x) :
    (∀ n, Ray.endTime WallU x.1 n < Ray.endTime WallU x.1 (n+1) ∧
      ∀ t ≤ Ray.endTime WallU x.1 n, (x.1 n).absolute t = (x.1 (n+1)).absolute t) ∧
    Exhausts WallU (exhauster WallU) := by
  have hp : (Seed.flow k 0 0).good := flow_good' hk
  have hU : properData WallU (fun _ => e.sign * lam k) := properData_aroundI _
  have h22 : H22 := fun p U m hp hU => IGBlueprint.n22_1 p U m hp hU
  have hex := exhausts_exhauster h22 hp hU
  exact ⟨StageOrder hex ht.1 (fun n => ⟨(ht.2.1 n).1, (ht.2.1 n).2.1.1⟩), hex⟩

theorem wallEta (hk : flowing k) (ht : typical k e d x) {n : ℕ} {t : ℝ}
    (htn : t ≤ Ray.endTime WallU x.1 n) :
    Ray.atPoint hWin Complex.I x.1 t = (x.1 n).η t + Complex.I := by
  have h := (ReadLogStage (wallOrder hk ht).1 htn).2
  show (Ray.atClock WallU x.1 t).η t + Complex.I = _
  rw [h, StopAgree.absolute_eta_of_le le_rfl]

theorem wallClock (hk : flowing k) (ht : typical k e d x) :
    usable WallU x.1 ∧
    (∀ t, Ray.live WallU x.1 t → Ray.atPoint hWin Complex.I x.1 t ∈ IGBlueprint.H) ∧
    Tendsto (Ray.endTime WallU x.1) atTop (late {t | Ray.live WallU x.1 t}) := by
  obtain ⟨ho, hex⟩ := wallOrder hk ht
  have hgeo : ∀ i, (x.1 i).geometricTo (Ray.endTime WallU x.1 i) := fun i => (ht.2.1 i).2.1
  refine ⟨⟨ht.2.2.1, fun n => ⟨(ht.2.1 n).1, (ht.2.1 n).2.1.1⟩, ho, ?_⟩, ?_, ?_⟩
  · rintro t ⟨n, hn⟩
    rw [(ReadLogStage ho hn).2]
    have h := ((hgeo n).2.2.2 t hn).2.1
    unfold PlaneRay.atTip at h ⊢
    rw [StopAgree.trace_absolute le_rfl, StopAgree.inv_absolute le_rfl,
      StopAgree.w_absolute le_rfl, StopAgree.absolute_eta_of_le le_rfl]
    exact h
  · intro t hl
    have h := mem_aroundI.1 (FreshClear.atPoint_mem hex ht.1 hgeo hl)
    simp at h
    show 0 < (Ray.atPoint hWin Complex.I x.1 t).im
    linarith
  · have hmono : StrictMono (Ray.endTime WallU x.1) :=
      strictMono_nat_of_lt_succ fun m => (ho m).1
    intro S hS
    rw [TermIndex.mem_late_iff ht.2.2.1.2.1] at hS
    obtain ⟨s, ⟨m, hm⟩, hsub⟩ := hS
    show ∀ᶠ n in atTop, Ray.endTime WallU x.1 n ∈ S
    filter_upwards [eventually_gt_atTop m] with n hn
    exact hsub ⟨⟨n, le_rfl⟩, hm.trans_lt (hmono hn)⟩

/-- The reader returns the true end times and the true live points. -/
theorem wallPoint (hk : flowing k) (ht : typical k e d x) (hr : correct WallU R) :
    R.T x.1 = Ray.endTime WallU x.1 ∧
    ∀ t, Ray.live WallU x.1 t → pointR R x.1 t = Ray.atPoint hWin Complex.I x.1 t := by
  obtain ⟨hT, hZ⟩ := hr.2.2 x.1 (wallClock hk ht).1
  refine ⟨hT, fun t hl => ?_⟩
  unfold pointR
  rw [hZ t hl]
  have h := ht.2.2.1.2.2.2.2.2.2 t hl
  rw [h]
  rfl

end WallReadout
end
end Items
end IGBlueprint.Lib.N27_1.Q025
