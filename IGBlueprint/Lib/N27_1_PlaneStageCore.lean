import IGBlueprint.Lib.N27_1_PlanePicture
import IGBlueprint.Lib.N27_1_ReadFinal
import IGBlueprint.Lib.N29_1

/-! Node 27.1, piece 9.07: the plane stage source, from the domination of piece 9.06. -/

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
variable {Ω : Type} [MeasurableSpace Ω] {k : ℝ} {d : Exp Ω}

/-- An absolute exit law on the plane, on a window equal to the plane, gives the picture law at
every stop of its exhaustion. -/
theorem pictureLaw_of_planeLaw (hk : flowing k) (seven : I7 k) (eight : I8 k) (n : ℕ)
    (V : Window) (J : Measure (ExitPair V)) (h : V = ⊤)
    (hS : let S : Measure (ExitPair ⊤) := h ▸ J
          AbsoluteExitLaw (Seed.flow k 0 0) (exhauster ⊤ n) S ∧ unpinned S)
    (τ : PlaneRay → ℝ) (ht : exitStop (exhauster V n) J τ) : PictureLaw k V J τ := by
  subst h
  have hv : exitWindow (exhauster ⊤ n) ⊤ := (N29_1.exhauster_top.1 n).1
  obtain ⟨hj, hp⟩ := hS
  exact planePicture hk hv hj ht
    ((readFinal hk seven eight).2 (exhauster ⊤ n) J τ hv hj hp ht)

theorem planeStageSource_of_dominates (hk : flowing k) (seven : I7 k) (eight : I8 k) (n : ℕ)
    (hdom : ∃ J : Measure (ExitPair (ctr d)), DominatesStage d k n J ∧
      ∃ h : ctr d = ⊤, let S : Measure (ExitPair ⊤) := h ▸ J
                       AbsoluteExitLaw (Seed.flow k 0 0) (exhauster ⊤ n) S ∧ unpinned S) :
    ∃ J, StageSource d k n J := by
  obtain ⟨J, hD, h, hS⟩ := hdom
  exact ⟨J, hD, fun τ ht => pictureLaw_of_planeLaw hk seven eight n (ctr d) J h hS τ ht⟩

end

end Items

end IGBlueprint.Lib.N27_1.Q025
