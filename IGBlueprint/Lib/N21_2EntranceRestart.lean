import IGBlueprint.S21Entrance
import IGBlueprint.Lib.N21_2PlaneJoinMap
import IGBlueprint.Lib.N21_2Canonical

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_1Pair LQGMetric

/-- The compatible assembly has both frozen marginals, canonicality,
and the full exterior restart clause at every completed plane stop. -/
theorem exists_entrance_restart (p : Seed) (hp : p.good) :
    ∃ J : Measure (PlanePair p),IsProbabilityMeasure J ∧
      Coupling J p.rayLaw (wpField p.r) ∧
      (∀ᵐ x∂J,x.1.canonical) ∧ ExteriorRestart p J := by
  obtain ⟨L,hL,hRat⟩ := exists_diskKernels_rational p.q p.b p.C hp.1
  obtain ⟨Q,hQ,hQs,hQf,hG,hT,hF⟩ := exists_entrance_assembly p hp hL
  letI := hQ
  let I := entranceJoin p
  let J := Q.map I
  have hIm := measurable_entranceJoin p
  have hJ : IsProbabilityMeasure J := (Measure.isProbabilityMeasure_map_iff hIm.aemeasurable).2 inferInstance
  have hJf : J.map Prod.fst=p.rayLaw := by
    rw [show J=Q.map I from rfl,Measure.map_map measurable_fst hIm]
    change Q.map (Prod.fst ∘ sequenceCut 0 ∘ (Prod.fst : EntranceSample→EntranceSequence))=p.rayLaw
    rw [← Measure.map_map measurable_fst ((measurable_sequenceCut 0).comp measurable_fst)]
    exact hQf 0
  have hred : Measurable (reduceField (U:=⊤) p.r) := fun _ h=>h
  have hJs : J.map Prod.snd=wpField p.r := by
    rw [show J=Q.map I from rfl,Measure.map_map measurable_snd hIm]
    change Q.map (reduceField p.r ∘ (Prod.snd : EntranceSample→PlaneField))=wpField p.r
    rw [← Measure.map_map hred measurable_snd,hQs,Measure.map_map hred (measurable_anchorLift _ _)]
    have he : reduceField p.r ∘ anchorLift (seed_r_pos hp) mass_entrancePlaneAnchor=id :=
      funext fun g=>reduce_anchorLift _ _ g
    rw [he,Measure.map_id]
  refine ⟨J,hJ,⟨hJf,hJs⟩,ae_of_ae_map measurable_fst.aemeasurable (hJf.symm ▸ rayLaw_canonical p hp),L,hL,?_⟩
  intro τ hτ
  have hτ' : RecordStop p.rayLaw PlaneRay.past τ := hJf ▸ hτ
  exact given_entranceJoin p hp (hQf 0) hτ'.1 (assembly_restart_on p hp hL hRat hQf hG hT hF hτ')

end IGBlueprint.Lib.N21_2
