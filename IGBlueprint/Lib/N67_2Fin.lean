import IGBlueprint.Lib.N67_2FinClo
import IGBlueprint.Lib.N49_4FinBra
import IGBlueprint.Lib.N65_2Fin
import IGBlueprint.Lib.N49_2FinAsm
import IGBlueprint.Lib.N64_5FinRnd

/-!
# Node 67.2: winding of the completed arms in a boundary-filling cell

`n67_2_of`: 67.2 (`Statement`), for the rooted filling `rootFill`.
Hypotheses: 35.3, the first clause of 49.4, 64.5, 64.7, the part `Used66_3` of 66.3, and 67.1. Nothing of 35.4, 51.1, 60.4, 65.4.
`statement_of` is the same for any choice of the rooted fillings.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N67_2Fin

open IGBlueprint IGBlueprint.Lib

theorem filling_stopped {K : ℝ} {w : Word} (hK : narrow K) (hw : w.filling K) : w.stoppedProfile K :=
  ⟨hw.1, fun e r hr => ⟨hw.1.2 e r hr, (N49_4Fin.filling_twoEnded hK hw).2 e r hr⟩⟩

/-- The intrinsic band of the fusion, from the geometric banks of the rooted word at the target `i`. -/
theorem inn_ae (h35 : Open35_3) (h66 : N56_9Fin.Used66_3) {K : ℝ} {w : Word} {u : ℂ} (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, (N65_2Fin.intrinsic (fusedAt K w g u)).encloses (N64_5Fin.liftY (fusedAt K w g u)) := by
  refine N57_2Fin.avg_ae h35 hK hw hu (R := fun s h => (N57_2Fin.rootBanks K s Complex.I h).encloses
    (N57_2Fin.fullLift K (s.rootWord K) Complex.I (rootSigned K 0 h))) fun s => ?_
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨⟨-, -, hE⟩, -⟩ := h66 K (s.rootWord K) Complex.I hK (N49_2Fin.word_ok hK).1 N65_2Fin.I_mem
  rw [show (s.rootWord K).field K = N49_2Fin.JR K s from rfl, ← (N49_2Fin.law_root hK0 0).2] at hE
  filter_upwards [ae_of_ae_map (N49_2Fin.law_root hK0 0).1 hE] with h hh
  have h1 := hh.1.2.2.2.2.1
  unfold N57_2Fin.rootBanks
  rw [N65_2Fin.I_inv]
  exact h1

/-- **The facts on the fusion**, with the geometry of 64.5 as an input. -/
theorem base_ae (h35 : Open35_3) (h64 : N64_5Fin.Statement) (h66 : N56_9Fin.Used66_3) {K : ℝ} {w : Word} {u : ℂ} (hK : narrow K) (hw : w.branching K)
    (hu : u ∈ H) : ∀ᵐ g ∂w.field K, N64_5Fin.Base (fusedAt K w g u) := by
  filter_upwards [N65_2Fin.good_ae h35 hK hw hu, h64 K w u hK hw hu, N64_5Fin.root_ae h35 hK hw hu, inn_ae h35 h66 hK hw hu]
    with g ⟨_, _, hgood⟩ hglue ⟨_, _, _, _, y1, y2⟩ hinn
  have hlap := hglue.2.2.1
  exact ⟨hgood hlap.2.1.2.2.1, hglue.1, ⟨_, _, hlap⟩, hinn, y1, y2⟩

/-- **67.2 for a choice of the rooted fillings**, from 49.4, 64.5, 64.7, 66.3 and 67.1. -/
theorem statement_of {R : Rooting} (h35 : Open35_3) (h49 : Open49_4 R) (h64 : N64_5Fin.Statement) (h647 : Open64_7 R) (h66 : N56_9Fin.Used66_3)
    (h67 : N56_9Fin.Open67_1) : Statement R := by
  intro K w u hK hw hu
  have hbr := N49_4Fin.filling_branching hK hw
  obtain ⟨z, hz, i, hi⟩ := N49_2Fin.exists_inHalf_mem hu
  obtain ⟨⟨⟨-, -, hends, -, hdense⟩, -⟩, hins⟩ := h49 K w hK hw
  filter_upwards [hends, hdense z hz, hins z hz, N49_4Fin.chd_ae hK hw, base_ae h35 h64 h66 hK hbr hu, h64 K w u hK hbr hu, h647 K w u hK hbr hu,
    (h66 K w u hK hbr hu).1.2.2, (h67 K w u hK (filling_stopped hK hw) hu).2.2] with g he hd hI hC hB hglue hpast hshape hstop
  have h : Sit R K w u g z (insertedFill R K w g) := ⟨hu, hB.good, hC, hz, ⟨i, hi⟩, hI, he.1, he.2.1, hd, hshape.1, hstop.1, hglue, hpast⟩
  exact h.main hB

/-- **67.2**, winding of the completed arms in a boundary-filling cell. -/
theorem n67_2_of (h35 : Open35_3) (h49 : Open49_4 N49_2Fin.rootFillN) (h64 : N64_5Fin.Statement) (h647 : Open64_7 N49_2Fin.rootFillN)
    (h66 : N56_9Fin.Used66_3) (h67 : N56_9Fin.Open67_1) : Statement N49_2Fin.rootFillN :=
  statement_of h35 h49 h64 h647 h66 h67

end IGBlueprint.Lib.N67_2Fin
