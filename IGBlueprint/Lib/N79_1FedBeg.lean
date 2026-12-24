import IGBlueprint.Lib.N79_1FedBegCrv
import IGBlueprint.Lib.N79_1FedBegAbs
import IGBlueprint.Lib.N22_1FinMeas
import IGBlueprint.Lib.N37_4FinTipChr

/-!
# `BeginStep` of node 79.1

Near its start the flow line of the word `w`, read by `Υ`, runs along the line of the steps `b` from the point `-y`. 4.1 for the two launches gives
one function `R` of the field in the common coordinate; the laws of the fields in the half disc are comparable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1FedBeg
open IGBlueprint.AnnularCut (halfDisc)

/-- **The start** (`BeginStep`). -/
theorem beginStep : BeginStep := by
  intro q hq w hw b hb v₁ v₂ y hv Υ Φ a δ c ε h hB h0 hy hd hW F hF
  have hwr := N5_2.ready_of_legal hw
  have hε := hB.pos
  obtain ⟨s, hs, hsδ, hS⟩ := exists_small h h0 hy
  obtain ⟨α, a1, a2, a3, a4, R, -, r1, r2⟩ := launches hq.1 hwr hb hW hv hs hsδ hd (gee_flt h h0 hs hsδ)
  have hα0 : α 0 = 0 := by simpa using a2 0 (by norm_num)
  -- the property of the field in the half disc
  let P : Fld (halfDisc c ε) → Prop := fun k => (F k).through (bigJ Υ s '' N79_1PosSta.Arc) = (R (readTo Υ α q s k)).map (bigJ Υ s)
  have hle : halfDisc c ε ≤ hWin := fun z hz => (mem_disc.1 hz).1
  have hlaw := N79Transfer.field_law hq.1 hb (-y) 0 hW
  have p1 : ∀ᵐ g ∂b.law, P (restrictField (halfDisc c ε) g) := by
    filter_upwards [hF.2, ae_of_ae_map hlaw.1.1 (hlaw.1.2 ▸ r2), ae_of_ae_map hlaw.1.1 (hlaw.1.2 ▸ N79_1PosSta.ae_graph hq hW)] with g e1 e2 e3
    show (F _).through _ = _
    rw [e1, hlaw.2 g, field_right h h0 hs hsδ hS a1 g, e2]
    exact right_curve h hs hsδ hS a4 e3.2.1 e3.2.2
  have hprob := HalfDiscLine.prob_steps hb
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : StandardBorelSpace (Fld (halfDisc c ε)) := LQGMetric.standardBorelSpace_distOn _
  have p2 : ∀ᵐ k ∂b.law.map (restrictField (halfDisc c ε)), P k :=
    N22_1Fin.ae_map_of_ae' (N79Transfer.measurable_restrict hle) (N37_4Fin.stdAe_std _) (N37_4Fin.stdAe_std _) p1
  have hsub : points (halfDisc c ε) ⊆ points (halfDisc c (2*ε)) := disc_mono (by linarith)
  have hm : Measurable (coordField (halfDisc c ε) Φ a (chi q) : HField → Fld (halfDisc c ε)) :=
    N79Transfer.measurable_pull ((phi_diff h hB).mono (hsub.trans disc_dsc)) ((phi_inj h hB).mono (hsub.trans disc_dsc))
      (fun ζ hζ => (phi_spec h hB (disc_dsc (hsub hζ))).2.2.1 (mem_disc.1 hζ).1) (continuousOn_const.mul (hB.lift.1.mono hsub))
  have p3 : ∀ᵐ g ∂w.field q, P (coordField (halfDisc c ε) Φ a (chi q) g) := ae_of_ae_map hm.aemeasurable ((field_abs h hB h0 hb hv hd).ae_le p2)
  rw [← N37_3.paired_snd hq.1 hwr.1] at p3
  filter_upwards [ae_of_ae_map measurable_snd.aemeasurable p3, r1, N37_3.ae_paired_geom hq.1 hwr.1] with k e1 e2 e3
  obtain ⟨v, hv', b1, b2⟩ := left_curve h hs hsδ a3 e3.1 e3.2
  refine ⟨v, hv', b1, 0, ⟨le_rfl, zero_le_one⟩, _, N15_3G1Cut.firstTime_mem (F (coordField (halfDisc c ε) Φ a (chi q) k.2)) (bigJ Υ s '' N79_1PosSta.Arc), ?_⟩
  refine Eq.trans ?_ b2.symm
  refine Eq.trans e1 ?_
  rw [field_left (w := w) h hB h0 hy hs hsδ hS a1 hα0, e2]

end IGBlueprint.Lib.N79_1Fed
