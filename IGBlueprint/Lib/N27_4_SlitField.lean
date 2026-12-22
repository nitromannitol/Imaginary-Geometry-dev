import IGBlueprint.Lib.N27_4_DenseValues
import IGBlueprint.Lib.N27_4_SlitFormula
import IGBlueprint.Lib.N27_4_SlitTests

/-! The field of a word given one slit (Node 27.4, card 113). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem slit_field {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.legal) (t : ℝ≥0)
    (hs : ∀ᵐ h ∂w.field k, let a := N62_4.uniformStageGraph ((k,w),h)
      a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧ a.life = ⊤) :
    let b := Background.proper hWin (w.mean k)
    let P := w.field k
    let S := fun h => N62_4.uniformStageGraph ((k,w),h)
    ∃ (A : HField → Window) (M : HField → HField),
      Measurable A ∧ Measurable M ∧ (∀ h, A h ≤ hWin) ∧
      (∀ᵐ h ∂P, points (A h) = QuantumZipper.H \ (S h).track t ∧
        SlitRead k w t (S h) (M h) 0) ∧
      LocalMean b P id A M ∧ LocalExperiment b P id A := by
  intro b P S
  obtain ⟨A, M, hA, hM, hsub, heq, htest, hpath, hLM, hLE⟩ :=
    singleSlit_localExperiment_of_legal_tested hk hw t
  have hv := ae_slit_values (P := P) (fun h => QuantumZipper.H \ fillH ((S h).track t)) M
    (fun h => N4_5W.stageMean k w (S h) t) (fun φ => by
      filter_upwards [htest φ, hs] with h h1 h2 h3
      obtain ⟨g1, -, -, g4⟩ := h2
      have hf : QuantumZipper.fwdHull (fun r : ℝ => (S h).W r.toNNReal) (t : ℝ) =
          fillH ((S h).track t) :=
        InteractingSLE.Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace g1.1 (by
          change (t : ℝ≥0∞) < (S h).life
          rw [show (S h).life = ⊤ from g4]
          exact ENNReal.coe_lt_top)
      refine h1 ?_
      change Disjoint (tsupport φ) (QuantumZipper.fwdHull (fun r : ℝ => (S h).W r.toNNReal) (t : ℝ))
      rw [hf]
      exact disjoint_left.2 fun z hz h4 => (h3 hz).2 h4)
  refine ⟨A, M, hA, hM, fun h z hz => hsub h hz, ?_, hLM, hLE⟩
  filter_upwards [hv, heq, hpath, hs, hLM.2.2.2.1] with h h1 h2 h3 h4 h5
  obtain ⟨g1, g2, g3, g4⟩ := h4
  obtain ⟨Bb, hB⟩ := h3
  have hal : (t : ℝ≥0∞) < (S h).life := by
    rw [show (S h).life = ⊤ from g4]
    exact ENNReal.coe_lt_top
  have ho : ((S h).reword w t).ordered := (N15_1M.ready_reword_of_path hB hal).1
  obtain ⟨f1, f2⟩ := slit_formula t g1 g2 g3 g4 ho
  have hDo : IsOpen (QuantumZipper.H \ fillH ((S h).track t)) :=
    (N29_3.isHPHull (N2_5.continuous_eta_of_generated g1) g1.1.1 t).isOpen
  have hDA : QuantumZipper.H \ fillH ((S h).track t) ⊆ points (A h) := fun z hz => by
    rw [h2]
    exact ⟨hz.1, fun h6 => hz.2 (inter_subset_fillH h6)⟩
  obtain ⟨g, hg, hr⟩ := h5
  have e1 := h1 hDo (fun z hz => hz.1)
    ⟨g, fun z hz => hg z (hDA hz), fun φ hφ => hr φ (hφ.trans hDA)⟩
    (fun z hz => (InnerProductSpace.harmonicAt_congr_nhds
      (Filter.eventuallyEq_of_mem (hDo.mem_nhds hz) f1)).2 (f2 z hz))
  refine ⟨h2.trans diff_self_inter, fun z hz => ?_, fun hH => ?_⟩
  · change hvalue (M h) z = slitValue k w (S h) t z + 0
    rw [add_zero]
    exact (e1 hz).trans (f1 hz)
  · exact exists_free_collar_reword g1 hB hal hH

end IGBlueprint.Lib.N27_4
