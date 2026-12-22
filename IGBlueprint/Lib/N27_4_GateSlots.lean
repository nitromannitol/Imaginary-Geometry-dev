import IGBlueprint.Lib.N27_4_RefSupply
import IGBlueprint.Lib.N27_4_SlotAgreement
import IGBlueprint.Lib.N27_4_SlotDefs

/-! Both gate lines read from the observed window (Node 27.4, card 184). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem gate_slots {k δ : ℝ} {g : GatePair} (hk : flowing k)
    (hg : g.valid k) (p : CorridorNestSpec g δ) :
    let A := N4_6.idLaunch (g.steps.word k g.x g.α)
    let B := N4_6.idLaunch (g.steps.word k g.y g.β)
    let μ := g.steps.law.map (restrictField p.obsWin)
    ∃ (G : Fld p.nx.toNest.middle.inside → Curve) (J : Fld p.ny.toNest.middle.inside → Curve),
      Measurable G ∧ Measurable J ∧ A.agreement p.nx.toNest k G ∧ B.agreement p.ny.toNest k J ∧
      μ.map (slotField p.obsWin p.nx.toNest g.x g.α k) = openingLaw k p.nx.toNest A ∧
      μ.map (slotField p.obsWin p.ny.toNest g.y g.β k) = openingLaw k p.ny.toNest B ∧
      Measurable (gateSlots k p G J) ∧ GateGraph k g p (gateSlots k p G J) := by
  intro A B μ
  have hW : p.obsWin ≤ hWin := p.obsWin_sub_H
  have hsx : (fun z => z + (g.x : ℂ)) '' points p.nx.toNest.middle.inside ⊆ points p.obsWin := by
    rw [p.obsWin_points]
    exact p.hsub_x
  have hsy : (fun z => z + (g.y : ℂ)) '' points p.ny.toNest.middle.inside ⊆ points p.obsWin := by
    rw [p.obsWin_points]
    exact p.hsub_y
  obtain ⟨G, hG, hGa, hGl, hGr⟩ := slot_agreement hk hg.1 hg.2.2.1 p.nx.toNest_valid hW hsx
  obtain ⟨J, hJ, hJa, hJl, hJr⟩ := slot_agreement hk hg.1 hg.2.2.2 p.ny.toNest_valid hW hsy
  refine ⟨G, J, hG, hJ, hGa, hJa, hGl, hJl, ?_, ?_⟩
  · exact ((N17_2Chart.continuous_mapCurve (N5_2.continuous_translate (g.x : ℂ))).measurable.comp
      (hG.comp (slot_field p.nx.toNest_valid hW g.x g.α k hsx).1)).prodMk
      ((N17_2Chart.continuous_mapCurve (N5_2.continuous_translate (g.y : ℂ))).measurable.comp
      (hJ.comp (slot_field p.ny.toNest_valid hW g.y g.β k hsy).1))
  · filter_upwards [hGr, hJr] with h h1 h2
    exact ⟨congrArg (fun c : Curve => c.map (translate g.x)) h1,
      congrArg (fun c : Curve => c.map (translate g.y)) h2⟩

end IGBlueprint.Lib.N27_4
