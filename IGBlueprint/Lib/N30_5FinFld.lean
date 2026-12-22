import IGBlueprint.Lib.N30_5FinAsm
import IGBlueprint.Lib.N30_5FinFldM
import IGBlueprint.Lib.N30_4FinFld

/-!
# Node 30.5: the field is read from the record and the field off the observed set (`FieldFull`)

`fieldFull_of`: the proof of node 30.4 with the mean of the marked kernel for complete rays (`MarkedOn`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_5Fin
open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Fin IGBlueprint.Lib.N30_4FinFld
  IGBlueprint.Lib.N2_3 LQGMetric LQGMetric.MarkovExt LQGMetric.MarkovGerm LQGMetric.MarkovAsm

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω}

/-- **The field is read from the record and the field off the observed set**, from the marked kernel. -/
theorem fieldFull_of (d : Survey n) (m : ℕ) (hK : MarkedOn d m) : FieldFull d m := by
  intro _ Ω _ P r h
  obtain ⟨hs, hall, he⟩ := id h
  have hP : IsProbabilityMeasure P := hs.2.2.2.2.1
  have hR : AEMeasurable r.R P := N25_1Fin.aemeasurable_record_all hall
  have hT : AEMeasurable r.field P := aemeasurable_field hs hall.1
  have ha := N30_2Cpl.measurable_readWin d.b.U d.z
  have hA : ∀ᵐ x ∂P, r.complement x = N30_2Cpl.readWin d.b.U d.z (r.R x) := by
    filter_upwards [(N30_2FinG.ae_rays hs).2, ae_valid hall] with x h1 h2
    exact outside_eq_readWin' .all h2 h1
  have hle : ∀ x, r.complement x ≤ d.b.U := fun x => outside_le _ _ _ _
  rcases seeds_or_positive hall with ⟨s₀, h1, h2⟩ | hpos
  · -- only seeds are observed: the run is compact
    refine field_read d m (by assumption) P r ⟨hs, hall, ?_⟩
    filter_upwards [h2] with x hx j hj
    rw [hx, h1 j] at hj
    exact absurd hj (by simp)
  · have hreg := reg_outside N30_2FinG.h21 N30_2FinG.h22 hs.1 hs.2.2.2 (s := r.s) hpos
    obtain ⟨M, hM⟩ := markedFull hK P r h
    obtain ⟨-, -, -, -, h1, -, h2, -⟩ := hM
    have e : P.restrict r.positive = P := Measure.restrict_eq_self_of_ae_mem hpos
    rw [e] at h1 h2
    exact pos_read hR ha hA (hreg.adm.mono fun x hx => ⟨hle x, hx⟩) hT h2 h1

end IGBlueprint.Lib.N30_5Fin
