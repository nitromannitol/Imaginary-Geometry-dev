import IGBlueprint.Lib.N57_2FinCov
import IGBlueprint.Lib.N57_1Fin

/-!
# Node 57.2, `ProjStep`: the projection of the lift is the branch

`good_ae`: the radial path of the root word is whole, generated after each time, and starts at the angle of the target. `lift_in`: the image of the
lift under the cover onto the half-plane is the branch.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Whole pathF path_def)
open IGBlueprint.Lib.N49_2Fin (RR JR FineR fineRStep word_ok bk bk_mem)
open IGBlueprint.Lib.N23_1Fin (AllGen)

variable {K : ℝ} {s : Side} {u v : ℂ}

theorem _root_.IGBlueprint.Lib.N49_2Fin.FineR.whole' {r : Radial} (F : FineR s v r) : Whole r := ⟨F.life, F.valid, F.tends, F.cW⟩

/-- **The radial path of the root word.** -/
theorem good_ae (h35 : Open35_3) (hK : narrow K) (s : Side) (hv : v ∈ H) : ∀ᵐ g ∂JR K s,
    FineR s v (RR K s v g) ∧ AllGen (RR K s v g).W := by
  filter_upwards [fineRStep h35 K s hK v hv, N49_3Fin.runStep (N51_1Fin.diskLaw h35) K (s.rootWord K) hK (word_ok hK).1 v hv] with g h1 h2
  exact ⟨h1, h2.gen⟩

theorem lift_in {r : Radial} (h : Whole r) (hA : AllGen r.W) (hu : u ∈ H) (h0 : r.W 0 = 2 * u.arg) :
    (liftC r).map (coverIn u) = r.path.map (diskToHalf u) := by
  have hT := N59_2Fin.continuous_diskToHalf u hu
  have e : ∀ s, coverIn u (liftF r s) = diskToHalf u (pathF r s) := fun s => congrArg (diskToHalf u) (liftF_cover hA u h0 s)
  unfold liftC
  rw [N62_7Fin.map_ofFun (liftF_cont h hA) (by simp only [e]; exact hT.comp_continuousOn h.cont_path), path_def,
    N62_7Fin.map_ofFun h.cont_path (hT.comp_continuousOn h.cont_path)]
  simp only [e]

/-- **The step `ProjStep`.** -/
theorem projStep : ProjStep := fun h35 K s hK => by
  refine ⟨(word_ok hK).1, fun u hu => ?_⟩
  have hL := N57_1Fin.lawStep K s 0 hK
  refine ⟨hL, ?_⟩
  have hv : bk 0 u ∈ H := bk_mem hu 0
  have ev : bk 0 u = -u⁻¹ := by unfold bk; simp
  have h1 := good_ae h35 hK s hv
  rw [show JR K s = _ from hL.2.symm] at h1
  filter_upwards [ae_of_ae_map hL.1 h1] with g ⟨F, hA⟩
  have h2 : fullLift K (s.rootWord K) (bk 0 u) (rootSigned K 0 g) = liftC (RR K s (bk 0 u) (rootSigned K 0 g)) := trace_eq F.whole' hA _ F.start
  rw [← ev, h2, lift_in F.whole' hA hv F.start]
  show _ = (targetBranch K (s.rootWord K) (rootBack 0 (pt u)) (rootSigned K 0 g)).map (rootMap 0)
  rw [N49_2Fin.rootBack_pt 0 hu, N49_2Fin.branch_int hv]

end IGBlueprint.Lib.N57_2Fin
