import IGBlueprint.Lib.N78_MtoGeo
import IGBlueprint.Lib.N78_MhdDef
import IGBlueprint.Lib.N5_2FinP

/-!
# Node 78.1: the change of the target, and `flowPart_unique`

`terminal_law`: the law of the path in the last chamber up to the outer edge does not depend on the record of this chamber (its exit may be any point of
the edge) nor on the terminal word. `flowPart_unique`: the chamber clauses fix the law of the moving path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

attribute [-instance] IGBlueprint.curveTopology

/-- **The change of the target.** Two records of the last chamber of a held path, with terminal words, give one law of the chord up to the outer edge. -/
theorem terminal_law (p : PairParameters) (hp : p.good) (I : AnnularCut) (hI : I.marked) (A : Curve) (second : Bool) (hA : HeldPath I A second)
    (D D' : Chamber) (hD : D ∈ I.disks A second) (hD' : D' ∈ I.disks A second)
    (e : (closure D.U ∩ I.oneEdge).Nonempty) (e' : (closure D'.U ∩ I.oneEdge).Nonempty) (w w' : Word)
    (hw : I.terminalWord p second A D w) (hw' : I.terminalWord p second A D' w') :
    (inChart D.chart (chordal p.q w)).map (fun B => B.through I.oneEdge)
      = (inChart D'.chart (chordal p.q w')).map (fun B => B.through I.oneEdge) := by
  obtain ⟨X, o⟩ := hA
  obtain ⟨hU, hen⟩ := Lib.N78_Mto.last_same hI o hD hD' e e'
  exact Lib.N78_Mto.edge_law I p hp hI A second D D' hD hD' w w' hw hw' hU hen (Lib.N78_Mto.last_facts hI o hD e) (Lib.N78_Mto.last_facts hI o hD' e')

/-- The first clause of `FlowPart`, with the law of the pair of the piece and its field. -/
theorem pieces_paired {p : PairParameters} (hp : p.good) {I : AnnularCut} {A : Curve} {second : Bool} {ν : Measure Curve} (h : FlowPart I p A second ν) :
    let S := {D ∈ I.disks A second | Disjoint (closure D.U) I.oneEdge}
    ∃ G : Chamber → Curve → HField,
      (∀ D ∈ S, HasLawOn ν (fun B => ((D.piece B).map (InverseOn D.chart (closure half)), G D B)) (paired p.q (I.word p second A D))) ∧
      iIndepFun (fun D : S => fun B => (D.val.piece B, G D.val B)) ν := by
  obtain ⟨⟨G, hG, hi⟩, -⟩ := h
  refine ⟨G, fun D hD => ?_, hi⟩
  obtain ⟨ho, ⟨hm, hl⟩, hg⟩ := hG D hD
  have hk : 0 < p.q := hp.1.1
  have hGm : Measurable fun x : HField => (graphPath p.q (I.word p second A D) x, x) :=
    (Lib.N15_6.fieldGraph_graphPath hk ho).1.prodMk measurable_id
  have he : (fun B => ((D.piece B).map (InverseOn D.chart (closure half)), G D B)) =ᵐ[ν]
      (fun x : HField => (graphPath p.q (I.word p second A D) x, x)) ∘ G D := hg.mono fun B hB => Prod.ext hB rfl
  refine ⟨(hGm.comp_aemeasurable hm).congr he.symm, ?_⟩
  rw [Measure.map_congr he, ← AEMeasurable.map_map_of_aemeasurable hGm.aemeasurable hm, hl]
  exact Lib.N5_2Fin.graph_pair hk ho

/-- The chamber clauses fix the law of the moving path. So there are countably many success laws, and `means_dom`
has its dominating measure for the pairs. -/
theorem flowPart_unique (p : PairParameters) (hp : p.good) (I : AnnularCut) (hI : I.marked) (A : Curve) (second : Bool)
    (hA : HeldPath I A second) (ν ν' : Measure Curve) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (h : FlowPart I p A second ν) (h' : FlowPart I p A second ν') : ν = ν' := by
  have hS := pieces_paired hp h
  have hS' := pieces_paired hp h'
  obtain ⟨-, ⟨D, hD, he, w, hw, hcond⟩, -, hord⟩ := h
  obtain ⟨-, ⟨D', hD', he', w', hw', hcond'⟩, -, hord'⟩ := h'
  have ww := terminal_law p hp I hI A second hA D D' hD hD' he he' w w' hw hw'
  obtain ⟨X, o⟩ := hA
  have hs : I.separated := (Lib.N78_Mhd.exists_seat hI o).1
  have hen := (Lib.N78_Mto.last_same hI o hD hD' he he').2
  have past := Root782.past_determined I p hI hs A second ν ν' hord hord' hS hS' D hD he
  dsimp only at hcond hcond'
  rw [← hen, ← ww] at hcond'
  by_cases hz : D.enter = I.start second
  · have side : ∀ μ : Measure Curve, (∀ᵐ B ∂μ, I.ordered (if second then (A, B) else (B, A))) → ∀ᵐ B ∂μ, B.Simple ∧ B.start = D.enter := by
      intro μ hμ
      filter_upwards [hμ] with B hB
      have := hB.1 second
      rw [hz]
      cases second <;> exact ⟨this.1, this.2.1⟩
    rw [Root782.law_of_given_start ν _ _ (side ν hord) hcond, Root782.law_of_given_start ν' _ _ (side ν' hord') hcond']
  · have good : ∀ μ : Measure Curve, (∀ᵐ B ∂μ, I.ordered (if second then (A, B) else (B, A))) →
        ∀ᵐ B ∂μ, B.Simple ∧ D.enter ∈ B.trace ∧ B.start ≠ D.enter ∧ B.finish ≠ D.enter := by
      intro μ hμ
      filter_upwards [hμ] with B hB
      have q := Root782.passes I hI hs A B second hB D hD he
      have t : B.Simple ∧ B.start = I.start second ∧ B.finish ∈ I.oneEdge := by
        have := hB.1 second
        cases second <;> exact ⟨this.1, this.2.1, this.2.2.1⟩
      exact ⟨t.1, q.1, fun c => hz (c.symm.trans t.2.1), fun c => q.2 (c ▸ t.2.2)⟩
    rw [Root782.law_of_given_past ν _ D.enter (good ν hord) hcond, Root782.law_of_given_past ν' _ D.enter (good ν' hord') hcond', past]

end IGBlueprint.E3
