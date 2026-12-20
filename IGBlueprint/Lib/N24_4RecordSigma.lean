import IGBlueprint.Lib.N24_4RecordCoordinates

/-! Equality of the completed record and ray sigma fields. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
namespace IGBlueprint.Lib.N24_4
open N21_3 N28_3

theorem record_sigma {p : Seed} {J : Measure (PlanePair p)}
    (hgood : ∀ᵐ x ∂J, x.1 ∈ N24_5.Good)
    (h0 : ∀ᵐ x ∂J, x.1.U 0 = fracTurn (x.1.U 0)) :
    (⨆ n, recordSteps J n) = readSigma J Prod.fst := by
  refine le_antisymm (record_all_le J) ?_
  intro A hA
  obtain ⟨_,⟨B,hB,rfl⟩,he⟩ := known_of_readSigma J Prod.fst hA
  have h := measurable_decodeRay.comp (record_code hgood h0)
  refine event_by_version J (readSigma_le J Prod.fst A hA) (h hB) ?_
  filter_upwards [he,hgood] with x hx hg
  simpa only [Set.mem_preimage,Function.comp_apply,decode_encodeRay hg] using hx

end IGBlueprint.Lib.N24_4
