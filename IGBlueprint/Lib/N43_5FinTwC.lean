import IGBlueprint.Lib.N43_5FinTwB
import IGBlueprint.Lib.N43_5FinCor
import IGBlueprint.Lib.N43_5FinRgC
import IGBlueprint.Lib.N43_5FinRayA

/-!
# Node 43.5: the kernel of the first arc in a frame

`first_kernel`: the kernel given the first ray, with the Poisson pieces off the first arc. `ae_regs`: the regular shape of the landings.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_3Fin
open IGBlueprint.Lib.N43_2Fin (R25.Repaired25_6)
open IGBlueprint.Lib.N28_2Fin (RayStd encR decR measurable_encR measurable_decR decR_encR)

variable {K : ℝ} {w : Word} {z : ℂ}

theorem ae_regs (h25 : R25.Repaired25_6) (h27 : type_of% @IGBlueprint.n27_6) (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H) :
    ∀ᵐ h ∂(w.unsigned K).law, Reg (inp K w z h) ∅ :=
  ae_reg (frozen43_2 h25) (vertexStep h25) innerStep (gapStep h27) hK hw hz ∅ N15_8Fin.strip_down

theorem first_kernel (h25 : R25.Repaired25_6) (h27 : type_of% @IGBlueprint.n27_6) (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H) :
    ∃ M, GreenGiven (w.unsigned K).law (readSigma (w.unsigned K).law (cod K w z)) id M (fun h => off (inp K w z h).first) ∧
      ∀ᵐ h ∂(w.unsigned K).law, poissonPieces (dual K) (off (inp K w z h).first) (M h) := by
  have hF := ae_facts h25 h27 hK hw hz
  have := prob_unsigned hK w
  obtain ⟨M, hM⟩ := exists_first h25 h27 hK hw hz
  refine ⟨M, hM.green, ?_⟩
  set F : HField → RayStd × Curve := fun h => (cod K w z h, Ray.limitPath hWin z (decR (cod K w z h))) with hFd
  have e1 : ∀ᵐ h ∂(w.unsigned K).law, (inp K w z h).first = (F h).2 := hF.mono fun h f => by rw [hFd]; dsimp only; rw [f.dec]; rfl
  have hc := mea_cod (w := w) hK hz
  have sig : readSigma (w.unsigned K).law F = readSigma (w.unsigned K).law (cod K w z) :=
    le_antisymm (sig_fun hc (Φ := fun p => (p, Ray.limitPath hWin z (decR p))) (ae_of_all _ fun h => rfl))
      (N42_1Fin.readSigma_mono_of (f := fun y : RayStd × Curve => y.1) measurable_fst (ae_of_all _ fun _ => rfl))
  have hker : Kern (w.unsigned K).law F (fun y => y.2.finiteTrace) M := by
    refine ⟨hc.aemeasurable.prodMk ((aem_initial (w := w) hK hz .left).congr e1), fun O hO _ => ?_, ae_of_all _ fun h => isOpen_off _, ?_, ?_⟩
    · have h := ((measurable_snd : Measurable (Prod.snd : RayStd × Curve → Curve)) (N4_5ZR.measurableSet_meet hO)).compl
      convert h using 1
      ext a
      simp only [mem_ofPred_eq, mem_compl_iff, mem_preimage, not_nonempty_iff_eq_empty, disjoint_iff_inter_eq_empty]
    · rw [sig]
      refine ⟨hM.green.1, hM.green.2.1, fun φ => ?_⟩
      filter_upwards [hM.green.2.2 φ, e1] with h a1 a2
      rw [a1, a2]; rfl
    · filter_upwards [hM.harm, e1] with h a1 a2
      rw [a2] at a1; exact a1
  filter_upwards [hF, ae_regs h25 h27 hK hw hz, hM.harm, hM.post, growStep _ _ _ _ _ (mean_unsigned K w) gff_unsigned hker, e1] with h f R a1 a2 a3 a4
  exact first_piece (dual_flowing hK).1 (steps_valid K w) hz f.run (R.simple .left) (R.inside .left) a1 (by rw [a4]; exact a3) a2

end IGBlueprint.Lib.N43_5Fin
