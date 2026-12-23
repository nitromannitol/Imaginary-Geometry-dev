import IGBlueprint.Lib.N27_4_LinkFacts
import IGBlueprint.Lib.N27_4PosCutActual
import IGBlueprint.Lib.N27_4_CutData
import IGBlueprint.Lib.N27_4_SlitField
import IGBlueprint.Lib.N27_4_RightMean
import IGBlueprint.Lib.N27_4_ValueRules

/-! The two slits of the reference pair with their means (Node 27.4, card 116). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem slit_pair {k d : ℝ} (hk : flowing k) (hd : 0 < d) (s t : ℝ≥0) :
    let L := refWordL k d
    let R := refWordR k d
    let P := L.field k
    let S := fun h => N62_4.uniformStageGraph ((k,L),h)
    let T := fun h => N62_4.uniformStageGraph ((k,R),shift h (-d))
    ∃ (A B : HField → Window) (M N : HField → HField),
      SlitData k L s 0 (L.mean k) P S A M ∧ SlitData k R t d (L.mean k) P T B N := by
  intro L R P S T
  obtain ⟨hP, -, -, -, -⟩ := refPair_couplings hk hd
  haveI : IsProbabilityMeasure P := hP
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := refPair_ae_facts hk hd
  have iS : ∀ᵐ h ∂P, InnerStage (S h) := by
    filter_upwards [f1, f3, f5] with h h1 h3 h5
    have h1' : (S h).path = graphPath k L h := h1
    refine ⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2, ?_⟩
    rw [h1']
    exact h5
  have iT : ∀ᵐ h ∂P, InnerStage (T h) := by
    filter_upwards [f2, f4, f6] with h h1 h3 h5
    have h1' : (T h).path = graphPath k R (shift h (-d)) := h1
    refine ⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2, ?_⟩
    rw [h1']
    exact h5
  have mF : Measurable fun h : HField => shift h (-d) := N25_2.measurable_add_fld _
  have mS : Measurable S :=
    N62_4.measurable_uniformStageGraph.comp (measurable_const.prodMk measurable_id)
  have mT : Measurable T := N62_4.measurable_uniformStageGraph.comp (measurable_const.prodMk mF)
  obtain ⟨A, M, hA, hM, hAu, hAs, hAl, -⟩ := slit_field hk.1 (refWordL_legal hk hd) s f3
  have hlaw : P.map (fun h => shift h (-d)) = R.field k := (shift_hasLaw_refWordR hk hd).2
  have g4 : ∀ᵐ h ∂ R.field k, let a := N62_4.uniformStageGraph ((k, R), h)
      a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧ a.life = ⊤ := by
    rw [← hlaw]
    exact AeFactor.ae_map_of_ae mF f4
  obtain ⟨B₀, N₀, hB, hN, hBu, hBs, hBl, -⟩ := slit_field hk.1 (refWordR_legal hk hd) t g4
  have hl : LocalMean (Background.proper hWin (L.mean k)) P id
      (fun h => B₀ (shift h (-d))) (fun h => shift (N₀ (shift h (-d))) d) := by
    refine restore_right_mean (m := R.mean k) hB hN hBu ?_
    rw [hlaw]
    exact hBl
  refine ⟨A, fun h => B₀ (shift h (-d)), M, fun h => shift (N₀ (shift h (-d))) d,
    ⟨mS, hA, hM, hAu, hAl, ?_⟩,
    ⟨mT, hB.comp mF, (N25_2.measurable_add_fld _).comp (hN.comp mF), fun h => hBu _, hl, ?_⟩⟩
  · filter_upwards [iS, hAs] with h h1 h2
    exact ⟨h1, h2.1, h2.2⟩
  · have q1 := ae_of_ae_map (μ := P) mF.aemeasurable (by rw [hlaw]; exact hBs)
    have q2 := ae_of_ae_map (μ := P) mF.aemeasurable (by rw [hlaw]; exact hBl.2.2.2.1)
    filter_upwards [iT, q1, q2, hl.2.2.2.1] with h h1 h2 h3 h4
    refine ⟨h1, h2.1, fun z hz => ?_, h2.2.2⟩
    have hz' : z ∈ points (B₀ (shift h (-d))) := by
      rw [h2.1]
      exact ⟨hz.1, fun hm => hz.2 (inter_subset_fillH ⟨hz.1, hm⟩)⟩
    have h5 : hvalue (N₀ (shift h (-d))) z = slitValue k R (T h) t z + 0 := h2.2.1 hz
    have h6 : hvalue (shift (N₀ (shift h (-d))) d) z = hvalue (N₀ (shift h (-d))) z + d :=
      shifted_value (hBu _) h3 h4 hz'
    change hvalue (shift (N₀ (shift h (-d))) d) z = slitValue k R (T h) t z + d
    rw [h6, h5, add_zero]

end IGBlueprint.Lib.N27_4
