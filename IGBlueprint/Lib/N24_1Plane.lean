import IGBlueprint.S24WindowData
import IGBlueprint.DiskWindow
import IGBlueprint.Lib.N24_1Assembly

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N24_1
open IGBlueprint

/-- The plane half of 24.1, separate from the root file so that proofs of 24.2 can use it. -/
theorem planeWindows_all : ∀ p : Seed, p.good → PlaneWindows p := by
  have hGraph : ∀ (q b C : ℝ) (o : Opening), 0 < q → o.valid →
      ∀ J, DiskSurvival q b C o.a J → o.graph q b C J :=
    fun _ _ _ _ hq hv _ hDS => Lib.N24_1.diskGraph_of_diskSurvival hq hv hDS
  have hψv := Classical.epsilon_spec
    (p := fun f : ℝ → ℝ => smoothReal f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ioo (1 / 2 : ℝ) 1 ∧
      (∀ x, 0 ≤ f x) ∧ (∫ x, f x) = 1)
    (Lib.N24_1.exists_smooth_bump_in_Ioo (by norm_num : (1 / 2 : ℝ) < 1))
  have hψh : ∀ o : Opening, o.valid → ∃ δ : ℝ, 0 < δ ∧
      (∀ y ∈ Icc (o.x - δ) (o.x + δ), |y| ∈ Ioo (3 * o.R / 2) (2 * o.R) ∧ y ∉ o.word.marks) ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (bumpIn o.interval) ∧
      HasCompactSupport (bumpIn o.interval) ∧ tsupport (bumpIn o.interval) ⊆ Ioo (o.x - δ) (o.x + δ) ∧
      (∀ x, 0 ≤ bumpIn o.interval x) ∧ (∫ x, bumpIn o.interval x) = 1 := by
    intro o hv
    let δ := Classical.epsilon fun d : ℝ => 0 < d ∧
      ∀ y ∈ Icc (o.x - d) (o.x + d), |y| ∈ Ioo (3 * o.R / 2) (2 * o.R) ∧ y ∉ o.word.marks
    have hδ : 0 < δ ∧ ∀ y ∈ Icc (o.x - δ) (o.x + δ), |y| ∈ Ioo (3 * o.R / 2) (2 * o.R) ∧ y ∉ o.word.marks :=
      Classical.epsilon_spec (Lib.N24_1.exists_opening_halfWidth hv)
    have hbm := Classical.epsilon_spec
      (p := fun f : ℝ → ℝ => smoothReal f ∧ HasCompactSupport f ∧ tsupport f ⊆ o.interval ∧
        (∀ x, 0 ≤ f x) ∧ (∫ x, f x) = 1)
      (Lib.N24_1.exists_smooth_bump_in_Ioo (by linarith [hδ.1] : o.x - δ < o.x + δ))
    exact ⟨δ, hδ.1, hδ.2, hbm⟩
  exact fun p hp => Lib.N24_1.planeWindows_of_diskGraph_param hGraph hp
      (fun o => bumpIn o.interval) (bumpIn (Ioo (1 / 2) 1))
      (fun o n => bankTest (hCap (2 * o.R)) (bumpIn o.interval) n)
      (fun _ _ => rfl) hψv hψh

end IGBlueprint.Lib.N24_1
