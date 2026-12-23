import IGBlueprint.Lib.N49_3FinRun
import IGBlueprint.Lib.N49_3FinHlf
import IGBlueprint.Lib.N47_2FinSliLaw
import IGBlueprint.Lib.N36_2FinTarEnd
import IGBlueprint.Lib.N35_3Sums
import IGBlueprint.Lib.N77_3FinNeg

/-!
# Node 49.3: every branch starts on the boundary and stays in the closed half-plane

`target_law`: `targetField K e` carries the field law of a word to that of the retargeted word. `graph_side`: the path read from the field
of a legal word starts at zero, ends at the pole and stays in the closed half-plane. `startStep`: the step `StartStep`, by the four kinds
of targets; the open input `DiskLaw` is used for interior targets only, through `runStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Whole pathF path_def)
open InteractingSLE.Sec7.StripSysField (returnField measurable_returnField)

local notation "I" => unitInterval

/-- **The law of the field seen from a real target.** -/
theorem target_law {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered) {e : ℝ} (he : e ≠ 0) :
    (w.field K).map (targetField K e) = (w.retarget K e).field K := by
  have hP := N7_1F.isProb_word K w
  have hP' := N7_1F.isProb_word K (w.retarget K e)
  have hm := N33_1FinBd.measurable_targetField (K := K) he
  have h1 := InteractingSLE.Supp9.IsGFFWithBoundaryData.recenter N19_1Cor.outS_valid (-e⁻¹) (N47_2Fin.out_gff K w)
  have h2 := N47_2Fin.out_gff K (w.retarget K e)
  have h3 : (w.field K).map (centeredOut (dual K) ∘ targetField K e) = (N19_1Cor.pastS K w (-e)).law := by
    change (w.field K).map (fun g => centeredOut (dual K) (targetField K e g)) = _
    refine N47_2Fin.law_of_gff N19_1Cor.pastS_valid ?_
    simp only [N47_2Fin.out_target hK he]
    unfold N19_1Cor.pastS
    rw [inv_neg]
    exact h1
  have h4 : ((w.retarget K e).field K).map (centeredOut (dual K)) = (N19_1Cor.outS K (w.retarget K e)).law :=
    N47_2Fin.law_of_gff N19_1Cor.outS_valid h2
  obtain ⟨S, hS, h5⟩ := N47_2Fin.retarget_out hK hw he
  have h6 : (N19_1Cor.pastS K w (-e)).law = (N19_1Cor.outS K (w.retarget K e)).law :=
    N47_2Fin.law_congr N19_1Cor.pastS_valid N19_1Cor.outS_valid hS fun y hy => by rw [N47_2Fin.outS_eq]; exact h5 y hy
  have hr := measurable_returnField (π * chi (dual K)) (chi (dual K))
  have h7 := congrArg (Measure.map (returnField (π * chi (dual K)) (chi (dual K)))) (h3.trans (h6.trans h4.symm))
  have hc : Measurable (centeredOut (dual K)) := h2.1
  rw [Measure.map_map hr (hc.comp hm), Measure.map_map hr hc] at h7
  have e1 : returnField (π * chi (dual K)) (chi (dual K)) ∘ centeredOut (dual K) = id :=
    funext fun g => N47_2Fin.ret_out (dual K) g
  have e2 : (returnField (π * chi (dual K)) (chi (dual K)) ∘ centeredOut (dual K) ∘ targetField K e) = targetField K e :=
    funext fun g => N47_2Fin.ret_out (dual K) _
  rw [e1, Measure.map_id] at h7
  rw [← e2]; exact h7

/-- **The path read from the field of a legal word.** -/
theorem graph_side {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.legal) :
    ∀ᵐ g ∂w.field K, (graphPath K w g).start = pt 0 ∧ (graphPath K w g).finish = pole ∧ (graphPath K w g).trace ⊆ closure half := by
  have h := N15_6.fieldGraph_graphPath hK hw.1
  have h1 : ∀ᵐ c ∂chordal K w, c.start = pt 0 ∧ c.finish = pole ∧ c.trace ⊆ closure half := by
    filter_upwards [N6_3.ae_finish_legal hK hw, N16_1Fin.ae_nice hK hw.1] with c h1 h2
    obtain ⟨a, ha, rfl⟩ := h2 h1
    exact ⟨by rw [N4_3Start.path_start ha.1]; simp [realPt], h1, N4_1.trace_path_subset ha.1⟩
  rw [← N15_6.paired_fst hK hw.1] at h1
  have h3 : ∀ᵐ p ∂paired K w, (graphPath K w p.2).start = pt 0 ∧ (graphPath K w p.2).finish = pole ∧
      (graphPath K w p.2).trace ⊆ closure half := by
    filter_upwards [h.2, ae_of_ae_map measurable_fst.aemeasurable h1] with p h2 h3
    rw [h2]; exact h3
  rw [← N37_3.paired_snd hK hw.1]
  exact (ae_map_iff measurable_snd.aemeasurable (h.1 (N77_3Fin.meas_conf (pt 0) pole isClosed_closure))).2 h3

/-- An interior target. -/
theorem inner_side {K : ℝ} {w : Word} {u : ℂ} (hu : u ∈ H) {g : HField} (hR : Run (w.circular K u) (radialTarget K w u g)) :
    (IGBlueprint.interiorTarget K w u g).start ∈ frontier half ∧ (IGBlueprint.interiorTarget K w u g).trace ⊆ closure half := by
  set r := radialTarget K w u g with hr
  have hw := hR.whole
  have hA := hR.gen
  have hT := N59_2Fin.continuous_diskToHalf u hu
  have e : IGBlueprint.interiorTarget K w u g = Curve.ofFun (diskToHalf u ∘ pathF r) := by
    show r.path.map (diskToHalf u) = _
    rw [path_def]; exact N5_2.map_ofFun hw.cont_path hT
  have hc : ContinuousOn (diskToHalf u ∘ pathF r) I := hT.comp_continuousOn hw.cont_path
  rw [e]
  constructor
  · rw [N4_3Rep.start_ofFun hc]
    have h : (diskToHalf u ∘ pathF r) 0 = toH u (cis (r.W 0)) := by
      have h1 : pathF r 0 = pt (r.tip 0) := by simp [pathF]
      show diskToHalf u (pathF r 0) = _
      rw [h1, ← tip_zero hA]; rfl
    rw [h]; exact toH_frontier hu (norm_cis _)
  · rw [N5_2.trace_ofFun hc]
    rintro _ ⟨x, -, rfl⟩
    show diskToHalf u (pathF r x) ∈ _
    unfold pathF
    split_ifs with hx
    · exact toH_mem hu (norm_tip hA _)
    · exact toH_mem hu (by simp)

theorem startStep (hD : DiskLaw) : StartStep := by
  intro K w hK hw v hv
  have hK0 : 0 < K := by linarith [hK.1]
  have h0 : pt 0 ∈ frontier half := by simpa using N17_2Far.pt_real_mem 0
  have hF : ∀ {z}, z ∈ frontier half → z ∈ closure half := fun h => frontier_subset_closure h
  by_cases h1 : v = pt 0
  · refine Eventually.of_forall fun g => ?_
    simp only [targetBranch, ite_eq_left h1]
    refine ⟨?_, ?_⟩
    · have : (Curve.const (pt 0)).start ∈ (Curve.const (pt 0)).trace := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
      rw [DefectA06.trace_const, mem_singleton_iff] at this
      rw [this]; exact h0
    · rw [DefectA06.trace_const, singleton_subset_iff]; exact hF h0
  by_cases h2 : v = pole
  · filter_upwards [graph_side hK0 hw.1] with g hg
    simp only [targetBranch, ite_eq_right h1, ite_eq_left h2]
    exact ⟨hg.1 ▸ h0, hg.2.2⟩
  rcases N7_3Fin.closed_cases hv with h3 | h3 | ⟨x, rfl⟩
  · obtain ⟨u, hu, rfl⟩ := h3
    filter_upwards [runStep hD K w hK hw u hu] with g hg
    simp only [targetBranch, ite_eq_right h1, ite_eq_right h2, ite_eq_left (show pt u ∈ half from ⟨u, hu, rfl⟩)]
    exact inner_side hu hg
  · exact absurd h3 h2
  · have hx : x ≠ 0 := fun h => h1 (by rw [h]; simp [realPt])
    have h4 : realPt x ∉ half := (N4_5B.realPt_mem_frontier x).2
    have hl := N35_3.sums35 K w hK.1 hw x hx
    have h5 := graph_side hK0 hl
    rw [← target_law hK0 hw.1.1 hx] at h5
    have hm := N33_1FinBd.mob_target hx
    filter_upwards [ae_of_ae_map (N33_1FinBd.measurable_targetField hx).aemeasurable h5] with g hg
    simp only [targetBranch, ite_eq_right h1, ite_eq_right h2, ite_eq_right h4]
    show (boundaryTarget K w x g).start ∈ _ ∧ (boundaryTarget K w x g).trace ⊆ _
    unfold boundaryTarget
    obtain ⟨a1, -, a2⟩ := N59_2Fin.map_facts' (K := univ) isCompact_univ (subset_univ _) hm.cont.continuousOn
      (c := graphPath K (w.retarget K x) (targetField K x g))
    rw [a1, a2, hg.1]
    refine ⟨?_, ?_⟩
    · have : targetMap x (pt 0) = pt 0 := by
        have hx' : (0 : ℂ) ≠ -(x : ℂ) := fun h => hx (by simpa using h.symm)
        show (if (0 : ℂ) = -(x : ℂ) then pole else pt (x * 0 / (x + 0))) = pt 0
        rw [ite_eq_right hx']; simp
      rw [this]; exact h0
    · refine (image_mono hg.2.2).trans ?_
      refine (image_closure_subset_closure_image hm.cont).trans (closure_mono ?_)
      rw [hm.half.image_eq]

end IGBlueprint.Lib.N49_3Fin
