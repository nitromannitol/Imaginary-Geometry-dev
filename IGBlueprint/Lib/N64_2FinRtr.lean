import IGBlueprint.Lib.N51_1FinRotBlk
import IGBlueprint.Lib.N51_1FinLst
import IGBlueprint.Lib.N61_3FinPln
import IGBlueprint.Lib.N49_3FinRun
import IGBlueprint.Lib.N49_3FinHlf
import IGBlueprint.Lib.N49_2FinEnd
import IGBlueprint.Lib.N49_2FinNstGra
import IGBlueprint.Lib.N51_1FinKrnSid

/-!
# Node 64.2: the rooted branch stays in the closed half-plane

`rtr_ae`: for almost every field, the branch from the root to `i` for the field after the fusion has its trace in the closed half-plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N64_2Fin

open IGBlueprint IGBlueprint.Lib

variable {K : ℝ} {w : Word} {u : ℂ}

theorem rtr_law (h35 : N36_2Fin.Open35_3) (hK : narrow K) (s : Side) :
    ∀ᵐ h ∂s.rootLaw K, (N49_2Fin.rootBranch K s 0 (pt Complex.I) h).trace ⊆ closure half := by
  have hI : Complex.I ∈ H := show (0:ℝ) < Complex.I.im by simp
  have hv : N49_2Fin.bk 0 Complex.I ∈ H := by
    have h1 := N49_2Fin.rootBack_pt 0 hI
    show 0 < (N49_2Fin.bk 0 Complex.I).im
    unfold N49_2Fin.bk
    simp
  have hl := N49_2Fin.law_root (s := s) (show 0 < K by linarith [hK.1]) 0
  have hp : ∀ᵐ g ∂N49_2Fin.JR K s, ((N36_2Fin.targetBranch K (s.rootWord K) (rootBack 0 (pt Complex.I)) g).map (rootMap 0)).trace ⊆ closure half := by
    filter_upwards [N49_3Fin.runStep (N51_1Fin.diskLaw h35) K (s.rootWord K) hK (N49_2Fin.word_ok hK).1 _ hv] with g hR
    rw [N49_2Fin.rootBack_pt 0 hI, N51_1Fin.Krn.tb_eq hv]
    have h1 : ∀ x ∈ (N33_1Rep.radialTarget K (s.rootWord K) (N49_2Fin.bk 0 Complex.I) g).path.trace, ∃ ζ ∈ closedBall (0:ℂ) 1, x = pt ζ := fun x hx =>
      N61_3Fin.path_mem hR.whole isClosed_closedBall (fun t => mem_closedBall_zero_iff.2 (N49_3Fin.norm_tip hR.gen t)) hx
    have hT := N47_2Fin.turn_exchange
    have e : ∀ x : Sph, rootMap 0 x = exchange x := fun x => by
      show translate ((0:ℝ) : ℂ) (exchange x) = _
      generalize exchange x = y
      induction y using OnePoint.rec with
      | infty => rfl
      | coe z => show pt (z + ((0:ℝ) : ℂ)) = pt z; simp
    have hc : Continuous (rootMap 0) := by rw [show rootMap 0 = exchange from funext e]; exact hT.cont
    rw [N6_3Fin.map_trace_of hc, N6_3Fin.map_trace_of (N59_2Fin.continuous_diskToHalf _ hv)]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨ζ, hζ, rfl⟩ := h1 x hx
    rw [e]
    exact hT.maps' (N47_2Fin.dth_mem hv (mem_closedBall_zero_iff.1 hζ))
  rw [← hl.2] at hp; exact ae_of_ae_map hl.1 hp

theorem rtr_ae (h35 : N36_2Fin.Open35_3) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) : ∀ᵐ g ∂w.field K,
    (N49_2Fin.rootBranch K (Fusion.side (fusedAt K w g u)) 0 (pt Complex.I) (Fusion.unsigned (fusedAt K w g u))).trace ⊆ closure half :=
  N51_1Fin.cell_law h35 N51_1Fin.lawStep hK hw hu (p := fun s h => (N49_2Fin.rootBranch K s 0 (pt Complex.I) h).trace ⊆ closure half)
    fun s => rtr_law h35 hK s

end IGBlueprint.Lib.N64_2Fin
