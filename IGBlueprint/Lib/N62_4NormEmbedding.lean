import IGBlueprint.Lib.N7_1Norm

set_option autoImplicit false
noncomputable section
open Set Finset
open scoped Classical
namespace IGBlueprint.Lib.N62_4
open N7_1N
open InteractingSLE.LP (amXL amClsL amPos amCls amWeight)

/-- The actual normalized Steps word embeds into the amalgamated version
of the seeded original word. Keep the exact two embeddings, so the same
integrated evolution and field can be projected for the joint law. -/
theorem norm_embeddings {k : ℝ} (hk : 0<k) {w : Word} (hw : w.ordered) :
    let W := N6_3.seeded w
    let v := fw k w
    ∃ (eL : Fin v.left.length ↪o Fin (Finset.univ.image W.xL).card)
      (eR : Fin v.right.length ↪o Fin (Finset.univ.image W.xR).card),
      (∀ i,amXL W.xL (eL i)=v.xL i) ∧ (∀ i,amPos W.xR (eR i)=v.xR i) ∧
      (∀ i,amWeight (amClsL W.xL) W.ρL (eL i)=v.ρL i) ∧
      (∀ i,amWeight (amCls W.xR) W.ρR (eR i)=v.ρR i) ∧
      (∀ t,t∉range eL → amWeight (amClsL W.xL) W.ρL t=0) ∧
      (∀ t,t∉range eR → amWeight (amCls W.xR) W.ρR t=0) := by
  dsimp only
  obtain ⟨LM,LW,LR,-⟩ := XL_facts hk hw
  obtain ⟨RM,RW,RR,-⟩ := XR_facts hk hw
  let W := N6_3.seeded w
  have exL := N5_2.word_xL (N7_1H.stepsOf k w) k 0 0
  have exR := N5_2.word_xR (N7_1H.stepsOf k w) k 0 0
  have erL := N5_2.word_ρL (N7_1H.stepsOf k w) k 0 0
  have erR := N5_2.word_ρR (N7_1H.stepsOf k w) k 0 0
  have hlL := N5_2.word_left_length (N7_1H.stepsOf k w) k 0 0
  have hlR := N5_2.word_right_length (N7_1H.stepsOf k w) k 0 0
  have hyL : StrictAnti (fw k w).xL := fun i i' h => by
    rw [exL]
    exact InteractingSLE.Theorem14.GW0.flowLineXL_lt _ _ _ h
  have hyR : StrictMono (fw k w).xR := fun i i' h => by
    rw [exR]
    exact InteractingSLE.Theorem14.GW0.flowLineXR_lt _ _ _ h
  obtain ⟨eL,h1L,h2L,h3L⟩ := embL W.xL W.ρL (fw k w).xL (fw k w).ρL hyL
    (fun i => by rw [exL]; exact LM _) (fun i => by rw [erL,exL]; exact LW _)
    (fun j hj => by
      obtain ⟨i,hi⟩ := LR j hj
      refine ⟨Fin.cast hlL.symm i,?_⟩
      rw [exL]
      exact (congrArg (InteractingSLE.flowLineXL (w.heights k) (N7_1H.marksF w) 0)
        (Fin.ext rfl)).trans hi)
  obtain ⟨eR,h1R,h2R,h3R⟩ := embR W.xR W.ρR (fw k w).xR (fw k w).ρR hyR
    (fun i => by rw [exR]; exact RM _) (fun i => by rw [erR,exR]; exact RW _)
    (fun j hj => by
      obtain ⟨i,hi⟩ := RR j hj
      refine ⟨Fin.cast hlR.symm i,?_⟩
      rw [exR]
      exact (congrArg (InteractingSLE.flowLineXR (w.heights k) (N7_1H.marksF w) 0)
        (Fin.ext rfl)).trans hi)
  exact ⟨eL,eR,h1L,h1R,h2L,h2R,h3L,h3R⟩

end IGBlueprint.Lib.N62_4
