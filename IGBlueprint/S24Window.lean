import IGBlueprint.S24WindowData
import IGBlueprint.DiskWindow
import IGBlueprint.Lib.N24_1Assembly
import IGBlueprint.Lib.N24_2_Identify
import IGBlueprint.Lib.N24_2_Restart

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 24.1. The graph reads the actual 2R cap. The disk equation
subtracts the difference with the chordal calibration on the anchor. -/
theorem n24_1 :
    (∀ p : Seed, p.good → PlaneWindows p) ∧
    ∀ (q b C : ℝ) (o : Opening), 0 < q → o.valid →
      o.graph q b C (diskK q b C o.a) ∧
      ∀ J, DiskSurvival q b C o.a J → o.graph q b C J := by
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
  refine ⟨fun p hp => Lib.N24_1.planeWindows_of_diskGraph_param hGraph hp
      (fun o => bumpIn o.interval) (bumpIn (Ioo (1 / 2) 1))
      (fun o n => bankTest (hCap (2 * o.R)) (bumpIn o.interval) n)
      (fun _ _ => rfl) hψv hψh,
    fun q b C o hq hv => ⟨hGraph q b C o hq hv (diskK q b C o.a)
      (Lib.N24_1.diskSurvival_of_diskKernels hq (Classical.epsilon_spec (n21_1 q b C hq).2) hv.1),
      hGraph q b C o hq hv⟩⟩

/-- 24.2. Both the driven trace and the full coupled law are identified. -/
theorem n24_2 (q b C : ℝ) (a : CircleWord) (hq : 0 < q) (ha : a.legal)
    (J : Measure DiskPair) (hJ : DiskSurvival q b C a J) :
    Recovers J Prod.snd Prod.fst ∧ J = diskK q b C a := by
  have hK : DiskSurvival q b C a (diskK q b C a) :=
    Lib.N24_1.diskSurvival_of_diskKernels hq (Classical.epsilon_spec (n21_1 q b C hq).2) ha
  exact Lib.N24_2.identify hq ha hJ hK (Lib.N24_2.restart hq ha hJ) (Lib.N24_2.restart hq ha hK)

end IGBlueprint
