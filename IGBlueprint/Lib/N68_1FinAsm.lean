import IGBlueprint.Lib.N68_1FinFrm
import IGBlueprint.Lib.N51_3FinBrb
import IGBlueprint.Lib.N68_1FinClf
import IGBlueprint.Lib.N60_2Fin
import IGBlueprint.Lib.N51_1FinAsm

/-!
# Node 68.1: the assembly of the steps
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N68_1Fin

open IGBlueprint IGBlueprint.Lib

theorem prof_two {K : ℝ} {w : Word} (hw : w.stoppedProfile K) : w.twoEnded K := ⟨hw.1, fun e r hr => (hw.2 e r hr).2⟩

/-- **68.1 from the steps.** -/
theorem statement_of (s1 : MainStep) (s2 : CellStep) (s4 : LastStep) (h35 : Open35_3) (h645 : N64_5Fin.Statement) (h652 : N65_2Fin.Statement)
    (h66 : N56_9Fin.Used66_3) (hB : N67_1Fin.BankMatch) (hR : N65_4Fin.RideStep) (h67 : N56_9Fin.Open67_1) : Statement := by
  intro K w u e hK hw hu he
  have hb := N51_3Fin.two_branching hK.1 (prof_two hw)
  have hrun := N60_2Fin.pathStep (N51_1Fin.diskLaw h35) K w hK hb u hu
  by_cases he0 : e = pt 0
  · filter_upwards [hrun] with g ⟨g2, g3⟩ C D₀ d hwit
    refine absurd ?_ hwit.2.1
    have h1 : (Fusion.past (fusedAt K w g u)).trace = N49_3Fin.toH u '' (radialTip (radialTarget K w u g).W '' Icc 0 (Fusion.time (fusedAt K w g u))) :=
      N49_3Fin.cut_trace g2.whole hu _
    rw [he0, h1]
    refine ⟨_, ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩, ?_⟩
    rw [N49_3Fin.tip_zero g2.gen, g3]
    have h2 := cover_EE u 0
    rw [N57_2Fin.wp_zero, N56_9Fin.coverIn_pole hu] at h2
    show diskToHalf u (pt (cis (2 * u.arg))) = pt 0
    rw [h2]; unfold EE; simp
  · filter_upwards [hrun, s1 h35 h645 h652 h66 hB hR h67 K w u hK hw hu, s2 h35 h66 h67 K w u e hK hw hu he he0, frameStep K w e hK hb he he0] with g ⟨g2, g3⟩ g4 g5 g6 C D₀ d hwit hsur hred
    exact s4 d u C D₀ ⟨hK, hw, hu, he, he0, g4, g2, g3, g6, hwit, hsur, hred, g5 C D₀ hsur hred⟩

end IGBlueprint.Lib.N68_1Fin
