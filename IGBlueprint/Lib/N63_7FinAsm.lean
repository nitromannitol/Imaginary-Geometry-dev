import IGBlueprint.Lib.N63_7FinPrb
import IGBlueprint.Lib.N63_7FinNrm
import IGBlueprint.Lib.N57_2FinInD
import IGBlueprint.Lib.N57_2FinFus
import IGBlueprint.Lib.N57_2FinPrj

/-!
# Node 63.7: the assembly

`root_out`: the outward arrival of a root word is regular, has its jumps and pieces, and its completed curve is the bank.
`goal_of`: 63.7 from the steps.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit)

variable {K : ℝ}

theorem root_out (hL : LandStep) (hM : MainStep) (h25 : N43_2Fin.R25.Repaired25_6) (h35 : Open35_3) (h633 : Open63_3)
    (h636 : N63_6Fin.Goal) (hK : narrow K) (s : Side) {v : ℂ} (hv : v ∈ H) (e : Side) :
    returnLaw K (s.rootWord K) v (e.θ + π) ∧ ∀ᵐ g ∂JR K s, Rt K s v e g := by
  have hR := N62_5Fin.n62_5 K (s.rootWord K) v (e.θ + π) hK (N49_2Fin.word_ok hK).1 hv (angle_mem e)
  refine ⟨hR, ?_⟩
  have hS : ∀ᵐ g ∂JR K s, (outw K s v e g).regularHit := hL h25 K s v e hK hv
  have h1 : ∀ᵐ g ∂JR K s, (outw K s v e g).regularHit → (outw K s v e g).jumpLaw := by
    have h2 := N62_1Fin.jumpStep K hK ((s.rootWord K).outerSteps K) (N47_2Fin.outerSteps_valid K _) (-v⁻¹) (N62_7Fin.seed_mem hv) (e.θ + π - π)
    rw [← N56_9Fin.out_law K _] at h2
    exact ae_of_ae_map (N56_9Fin.meas_out _).aemeasurable h2
  have h2 : ∀ᵐ g ∂JR K s, pieces (outw K s v e g) := by
    have h3 := (hR.2 (root_range hK s)).2
    have h4 : (JR K s).restrict {g | (outw K s v e g).regularHit} = JR K s := Measure.restrict_eq_self_of_ae_mem hS
    rw [show ((s.rootWord K).field K).restrict {g | (outwardArrival K (s.rootWord K) v (e.θ + π) g).regularHit} = JR K s from h4] at h3
    exact h3.mono fun g hg => hg.1
  filter_upwards [hS, h1, h2, hM h35 h633 h636 K s v hK hv (fun e => hL h25 K s v e hK hv), pcp_ae (s := s) hK hv e] with g a1 a2 a3 a4 a5
  exact ⟨a1, a2 a1, a3, a4 e, (a5 a1).slit⟩

/-- **63.7 from the steps.** -/
theorem goal_of (hL : LandStep) (hR : RayStep) (hT : TwinStep) (hMk : MarkStep) (hM : MainStep) (h25 : N43_2Fin.R25.Repaired25_6) (h35 : Open35_3)
    (h633 : Open63_3) (h636 : N63_6Fin.Goal) : Goal := by
  intro K hK
  have h1 : ∀ s : Side, ∀ u ∈ H, ∀ᵐ h ∂s.rootLaw K, rootReturns K s u h := fun s u hu =>
    root_returns hR hT hMk hK hu fun e => (root_out hL hM h25 h35 h633 h636 hK s (N62_7Fin.seed_mem hu) e).2
  refine ⟨h1, fun s u hu e => ?_, fun w hw u hu => ?_, fun k c n m _ => jump_move k c n m⟩
  · obtain ⟨h2, h3⟩ := root_out hL hM h25 h35 h633 h636 hK s hu e
    exact ⟨h2, h3.mono fun g hg => ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1⟩⟩
  · exact N57_2Fin.fuseStep h35 K w hK hw u hu _ (fun s => h1 s Complex.I (by show (0:ℝ) < Complex.I.im; simp)) (N57_2Fin.inRootStep h35 K w hK hw u hu)

end IGBlueprint.Lib.N63_7Fin
