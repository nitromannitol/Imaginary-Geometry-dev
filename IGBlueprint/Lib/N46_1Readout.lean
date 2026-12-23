import IGBlueprint.Lib.N46_1ReadoutArms
import IGBlueprint.Lib.N46_1ReadoutSide
import IGBlueprint.Lib.N46_1ReadoutCodes

/-! Node 46.1, piece 11: the codes of the past are a measurable function of the marked pair. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N46_1

open IGBlueprint IGBlueprint.Lib.N29_8 IGBlueprint.Lib.N34_3

/-- Piece 11. On the sector the marked pair gives the codes of the past. -/
theorem readout (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K) (u : ℂ)
    (harm : ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      (regularArms p x.rep u).1.toInfinity ∧ (regularArms p x.rep u).2.toInfinity ∧
        (regularArms p x.rep u).1.u 0 = u ∧ (regularArms p x.rep u).2.u 0 = u)
    (hband : ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      ∃ G : Region, JordanDisk G ∧ (stripPrefix K p u x.rep).trace = closure G ∧
        frontier G = (regularArms p x.rep u).1.packedArc.trace ∪
          (regularArms p x.rep u).2.packedArc.trace)
    (hmem : Recovers (wpField p.r) (fun x => regularPair p x.rep u)
      (fun x => decide (stripInside p u x.rep)))
    (hpast : ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      pt (-1) ∉ (stripPrefix K p u x.rep).trace)
    (hcont : ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      Continuous (regularArms p x.rep u).1.u ∧ Continuous (regularArms p x.rep u).2.u) :
    Recovers ((wpField p.r).restrict {x | stripInside p u x.rep}) (fun x => regularPair p x.rep u)
      (fun x => stripReadout K p u x.rep) := by
  obtain ⟨haem, f, hf, hae⟩ := hmem
  refine ⟨haem.mono_measure Measure.restrict_le_self, decode u, measurable_decode u, ?_⟩
  have hS : NullMeasurableSet {x | stripInside p u x.rep} (wpField p.r) := by
    refine ((hf.comp_aemeasurable haem).nullMeasurableSet_preimage
      (measurableSet_singleton true)).congr ?_
    refine Filter.eventuallyEq_set.2 ?_
    filter_upwards [hae] with x hx
    show f (regularPair p x.rep u) = true ↔ stripInside p u x.rep
    rw [hx, decide_eq_true_iff]
  rw [ae_restrict_iff'₀ hS]
  filter_upwards [harm, hcont, hband, hpast] with x h1 h2 h3 h4 hx
  obtain ⟨hia, hib, h0a, h0b⟩ := h1 hx
  obtain ⟨hca, hcb⟩ := h2 hx
  obtain ⟨G, hG, htr, hfr⟩ := h3 hx
  obtain ⟨hta, hsa, h1a⟩ := trace_packedArc _ hca hia
  obtain ⟨htb, hsb, -⟩ := trace_packedArc _ hcb hib
  set J : Set ℂ := closure (packedC '' ((regularArms p x.rep u).1.u '' Ici 0)) ∪
    closure (packedC '' ((regularArms p x.rep u).2.u '' Ici 0)) with hJ
  have hw : closure (range (readPts u (regularPair p x.rep u))) = J := by
    show closure (range (Sum.elim (armPts u (regularArms p x.rep u).1.sample)
      (armPts u (regularArms p x.rep u).2.sample))) = J
    rw [Set.Sum.elim_range, closure_union, closure_armPts u _ hca h0a,
      closure_armPts u _ hcb h0b]
  have hJc : IsClosed J := isClosed_closure.union isClosed_closure
  have hfr' : frontier G = pt '' J := by rw [hfr, hta, htb, hJ, image_union]
  obtain ⟨O, hGO, hO, hne, hsub, hiff⟩ :=
    side_of_past hJc (union_subset hsa hsb) hG hfr' (htr ▸ h4 hx)
  have hin : insidePts (readPts u (regularPair p x.rep u)) = fun n => nth n ∈ O := by
    funext n
    refine propext ?_
    unfold insidePts
    rw [hw, hiff, ballChain_iff hJc.isOpen_compl (G := missPts (readPts u (regularPair p x.rep u)))
      (fun b => by rw [missPts_iff, hw])]
  have hcl : closure O ⊆ range packedC ∪ {1} := by
    intro q hq
    have h5 : pt q ∈ closure G := by
      rw [hGO]
      exact image_closure_subset_closure_image continuous_pt ⟨q, hq, rfl⟩
    rw [closure_eq_self_union_frontier, hfr', hGO] at h5
    rcases h5 with ⟨v, hv, e⟩ | ⟨v, hv, e⟩
    · exact Or.inl (hsub (pt_injective e ▸ hv))
    · exact union_subset hsa hsb (pt_injective e ▸ hv)
  have h1O : (1 : ℂ) ∈ closure O := by
    have h6 : pt 1 ∈ closure G := by
      refine frontier_subset_closure ?_
      rw [hfr']
      exact ⟨1, Or.inl h1a, rfl⟩
    rw [closure_eq_self_union_frontier, hfr', hGO] at h6
    rcases h6 with ⟨v, hv, e⟩ | ⟨v, hv, e⟩
    · exact subset_closure (pt_injective e ▸ hv)
    · have h7 : pt 1 ∈ frontier G := by rw [hfr']; exact ⟨1, Or.inl h1a, rfl⟩
      have h8 : pt 1 ∈ closure (pt '' O) := hGO ▸ frontier_subset_closure h7
      have h9 := OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image O
      rw [h9]; exact h8
  unfold decode
  rw [hin, ← codes_of_domain hO hne hsub hcl h1O, ← hGO, ← htr]
  rfl

end IGBlueprint.Lib.N46_1
