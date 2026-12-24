import IGBlueprint.S04Local
import IGBlueprint.Lib.N37_3CapPath
import IGBlueprint.Lib.N62_4NormJoint
import IGBlueprint.Lib.N14_1Pair
import IGBlueprint.Lib.N79_1PosStaEnd
import IGBlueprint.Lib.N11_1FinNor

/-!
# Node 78.1, `SameStep`: one nest

`nest_ae`: the field in two charts. In one the curve `c` is read in the nest by the decoder of the opening `w₁`; in the other the field has the law of `v`. If the second chart is a launch which matches
the opening, then by node 4.1 the curve `c` up to the inner edge is the segment of the flow line of `v`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N78_Myp

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_1N (fw)

attribute [-instance] IGBlueprint.curveTopology

theorem nest_ae {q : ℝ} (hq : flowing q) {N : Nest} (hN : N.valid) {v w : Word} (hv : v.ready) (hw : w.ready) {B : Launch} (hBw : B.word = fw q v) (hB : B.valid N)
    (hm : (N37_3.idLaunch (fw q w)).matchesOn N q B) {κ : Measure HField} {Y Y₁ : HField → HField} (hY : Measurable Y) (hκ : κ.map Y = v.field q)
    (hf : ∀ h, B.localField N q (Y h) = restrictField N.middle.inside (Y₁ h)) {G : Fld N.middle.inside → Curve} (hG : atOpening N q w G) {c : HField → Curve}
    (hc : ∀ᵐ h ∂κ, G (restrictField N.middle.inside (Y₁ h)) = (c h).through N.inner.edge.trace) :
    ∀ᵐ h ∂κ, (c h).through N.inner.edge.trace = B.segment N (graphPath q v (Y h)) := by
  have hfw := N11_1FinWord.ready_norm hq.1 hw
  have hA := N37_3.idLaunch_valid hN hfw
  obtain ⟨⟨-, hac⟩, G', hG', ⟨agA, -⟩, ⟨agB, -⟩⟩ := (n4_1 q hq.1).1 N _ B hN hA hB hm
  have pA : paired q (N37_3.idLaunch (fw q w)).word = paired q w := N62_4.paired_normalized hq.1 hw.1
  have pB : paired q B.word = paired q v := by rw [hBw]; exact N62_4.paired_normalized hq.1 hv.1
  have : StandardBorelSpace Curve := inferInstance
  have hS : MeasurableSet {z : Curve × Fld N.middle.inside | G z.2 = G' z.2} :=
    measurableSet_eq_fun (hG.1.comp measurable_snd) (hG'.comp measurable_snd)
  -- the two decoders agree in the opening
  have a1 : ∀ᵐ z ∂(N37_3.idLaunch (fw q w)).experiment N q, z ∈ {z : Curve × Fld N.middle.inside | G z.2 = G' z.2} := by
    refine (ae_map_iff (N4_1.experiment_aemeasurable hN hA hq.1) hS).2 ?_
    have h1 := hG.2
    have h2 := N79_1PosSta.ae_chord hq hw
    rw [← pA] at h1 h2
    filter_upwards [h1, h2, agA] with x b1 ⟨b2, b3⟩ b4
    show G ((N37_3.idLaunch (fw q w)).localField N q x.2) = G' ((N37_3.idLaunch (fw q w)).localField N q x.2)
    rw [b4, N37_3.localField_id hN, b1, N37_3.segment_id hN _ b2 b3]
  -- so in the other launch
  have a2 := ae_of_ae_map (N4_1.experiment_aemeasurable hN hB hq.1) (hac.ae_le a1)
  have a3 : ∀ᵐ x ∂paired q v, G (B.localField N q x.2) = B.segment N x.1 := by
    rw [pB] at a2 agB
    filter_upwards [a2, agB] with x b1 b2
    exact Eq.trans b1 b2
  have hpath : AEMeasurable (fun g => (graphPath q v g, g)) (v.field q) ∧ (v.field q).map (fun g => (graphPath q v g, g)) = paired q v :=
    N14_1.pathOf_graphPath hq.1 hv.1 (N14_1.hasLawOn_id (v.field q))
  rw [← hpath.2] at a3
  have a4 := ae_of_ae_map hpath.1 a3
  rw [← hκ] at a4
  filter_upwards [ae_of_ae_map hY.aemeasurable a4, hc] with h b1 b2
  rw [← b2, ← hf h]; exact b1

end IGBlueprint.Lib.N78_Myp
