import IGBlueprint.Lib.N57_1FinChd
import IGBlueprint.Lib.N57_1FinBra
import IGBlueprint.Lib.N57_1FinLaw
import IGBlueprint.Lib.N47_2FinAsm
import IGBlueprint.Lib.N49_2FinEnd

/-!
# Node 57.1: separating cuts at a common root

`statement_of`: the assembly from the four steps and 35.3. `n57_1_of`: **57.1** from 35.3 alone.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N57_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Whole pathF)

variable {K : ℝ} {w : Word}

/-- An almost sure property of the chordal law holds for the graph. -/
theorem of_graph (hK : 0 < K) (hw : w.ordered) (h : FieldGraph K w (graphPath K w)) {p : Curve → Prop} (hp : ∀ᵐ c ∂chordal K w, p c) :
    ∀ᵐ g ∂w.field K, p (graphPath K w g) := by
  have hC := StageLaw.isProbabilityMeasure_chordal hK hw
  have hP : IsProbabilityMeasure (paired K w) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).1 (by rw [N15_6.paired_fst hK hw]; exact hC)
  rw [← N15_6.paired_fst hK hw] at hp
  rw [← N37_3.paired_snd hK hw]
  refine AeFactor.ae_map_of_ae measurable_snd ?_
  filter_upwards [h.2, ae_of_ae_map measurable_fst.aemeasurable hp] with x h1 h2
  rw [h1]; exact h2

/-- The chord of the root word starts well. -/
theorem screen_ae (hK : narrow K) (s : Side) : ∀ᵐ c ∂chordal K (s.rootWord K), halfChord c ∧ EndScreen c := by
  have hK0 : 0 < K := by linarith [hK.1]
  have h1 : (-2 : ℝ) < K - 6 := by linarith [hK.1]
  have h2 : (-2 : ℝ) < 0 := by norm_num
  have h3 : K - 6 < avoid K := by unfold avoid; linarith [hK.2]
  have h4 : 0 < avoid K := by unfold avoid; linarith [hK.1]
  have key : ∀ a b : ℝ, -2 < a → -2 < b → a < avoid K → b < avoid K → ∀ᵐ c ∂adjLaw K a b, halfChord c ∧ EndScreen c :=
    fun a b ha hb ha' hb' => by
      filter_upwards [N16_1Fin.ae_halfChord hK0 ha hb,
        (n15_1 K hK.1).1 (Word.adjacent a b) (N5_2.ready_of_legal (N7_1.legal_adj ha hb))] with c hc h
      refine ⟨hc, (h.2 fun s => ?_).2.1⟩
      rw [N3_2.cum_adjacent_side _ _ _ le_rfl]
      cases s
      · exact ⟨ha, ha'⟩
      · exact ⟨hb, hb'⟩
  cases s
  · exact key _ _ h1 h2 h3 h4
  · exact key _ _ h2 h1 h4 h3

/-- **The assembly.** -/
theorem statement_of (hC : ChordStep) (hB : BranchStep) (hM : MapStep) (hL : LawStep) (h35 : Open35_3) : Stm57_1 := by
  intro K s x u hK hu
  have hK0 : 0 < K := by linarith [hK.1]
  have hw := (N49_2Fin.word_ok (s := s) hK).1
  set w := s.rootWord K
  set v := N49_2Fin.bk x u with hvdef
  have hv : v ∈ H := N49_2Fin.bk_mem hu x
  have hvh : pt v ∈ half := ⟨v, hv, rfl⟩
  obtain ⟨g1, g2, -, g4⟩ := h35 K w hK.1 hw half (pt 0) pole id N17_2Close.stripChart_id
  have hi := (g2 v hv).1
  have hpc : pole ∈ closure half := by
    rw [← show (alongRay .right).finish = pole from N17_1Fin.ray_good.2.2.1]
    exact N17_1Fin.ray_good.2.2.2 (N15_8Fin.finish_mem _)
  have hp0 : pt v ≠ pole := OnePoint.coe_ne_infty v
  have h1 := of_graph hK0 hw.1.1 g1 (hC K s hK)
  have h2 := of_graph hK0 hw.1.1 g1 (screen_ae hK s)
  have h3 := N47_2Fin.of_radial hK0 hi (N35_4FinRad.ae_fine hK0 hi.1 (by rw [hi.2.1]; linarith [hK.1]))
  have h4 := g4 pole hpc (pt v) (subset_closure hvh) hp0
  have hv0 : pt v ≠ pt 0 := fun h => ne_zero_of_H hv (OnePoint.coe_injective h)
  have key : ∀ᵐ g ∂w.field K, ((targetBranch K w (pt v) g).map (rootMap x)).rootCuts := by
    filter_upwards [h1, h2, h3, h4] with g a1 a2 a3 a4
    have e1 : targetBranch K w pole g = graphPath K w g := by
      unfold targetBranch
      rw [ite_eq_right (show pole ≠ pt 0 from (OnePoint.coe_ne_infty (0 : ℂ)).symm), ite_eq_left rfl]
    have e2 : targetBranch K w (pt v) g = (radialTarget K w v g).path.map (diskToHalf v) := by
      unfold targetBranch
      rw [ite_eq_right hv0, ite_eq_right (show pt v ≠ pole from OnePoint.coe_ne_infty v), ite_eq_left hvh]; rfl
    rw [N1_1.map_id, N1_1.map_id, e1, e2] at a4
    have hW : Whole (radialTarget K w v g) := ⟨a3.life, a3.valid, a3.lim, a3.cont⟩
    obtain ⟨b1, b2⟩ := hB _ _ v hv a2.1 a2.2 a1 a3.life a3.valid a3.lim a3.cont a4
    rw [e2]
    have hmov := N49_2Fin.mov_map x
    refine hM _ (rootMap x) hmov.cont.continuousOn ?_ ?_ b1 b2
    · exact (Function.LeftInverse.injective (N49_2Fin.rootBack_rootMap x)).injOn
    · rw [N6_3Fin.map_trace_of (N59_2Fin.continuous_diskToHalf v hv), N47_2Fin.path_def, N5_2.trace_ofFun hW.cont_path]
      rintro _ ⟨_, ⟨Q, hQ, rfl⟩, rfl⟩
      unfold pathF
      split_ifs
      · exact N47_2Fin.dth_mem hv (hW.tip_mem _)
      · exact N47_2Fin.dth_mem hv (by simp)
  obtain ⟨l1, l2⟩ := hL K s x hK
  rw [show w.field K = _ from l2.symm] at key
  filter_upwards [ae_of_ae_map l1 key] with h hh
  unfold rootBranch
  rw [N49_2Fin.rootBack_pt x hu]
  exact hh

/-- **57.1**, from 35.3. -/
theorem n57_1_of (h35 : Open35_3) (K : ℝ) (s : Side) (x : ℝ) (u : ℂ) (hK : narrow K) (hu : u ∈ H) :
    ∀ᵐ h ∂s.rootLaw K, (rootBranch K s x (pt u) h).rootCuts :=
  statement_of chordStep branchStep mapStep lawStep h35 K s x u hK hu

end IGBlueprint.Lib.N57_1Fin
