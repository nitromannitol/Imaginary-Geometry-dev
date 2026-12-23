import IGBlueprint.S21Entrance
import IGBlueprint.Lib.N21_3FinAll
import IGBlueprint.Lib.N21_3Markless

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! # Node 21.3 from node 21.2

`n21_3_of`: the statement of node 21.3, with the statement of node 21.2 as its only
hypothesis. Node 21.2 is used for the existence of an entrance law, which makes the choice
`entrance p` one.

The recovered ray `kapR e` keeps the driver and the trace of `e` and reads the separator off the
driver. All plane prescriptions give the pair (recovered ray, field) the same law
(`map_joint_eq`). The unmarked pair is a function of it, and for `ρ ≠ 0` or a canonical separator
the recovered ray is the ray itself (`kapR_eq`). -/

namespace IGBlueprint.Lib.N21_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3

/-- **Node 21.3 from node 21.2.** -/
theorem n21_3_of
    (h21_2 : ∀ (p : Seed) (_ : p.good),
      (∃! ν : Measure (WPField p.r), IsWPField ν) ∧ ∃ J, IsEntrance p J)
    (p : Seed) (hp : p.good) (J : Measure (PlanePair p)) (hJ : PlanePrescription p J) :
    J.map (markless p) = (entrance p).map (markless p) ∧
    (p.ρ ≠ 0 ∨ (∀ᵐ x ∂J, x.1.canonical) → J = entrance p) ∧
    (∀ t, Recovers p.rayLaw (fun e => e.unmarked t) (fun e => e.past t)) := by
  have hE : IsEntrance p (entrance p) := Classical.epsilon_spec (h21_2 p hp).2
  obtain ⟨-, hJ', hcan, -⟩ := hE
  have hc : ∀ᵐ x ∂entrance p, kapR x.1 = x.1 := kapR_eq hp hJ' (Or.inr hcan)
  have hjoint := map_joint_eq hp hJ hJ' hc
  have hm : ∀ {K : Measure (PlanePair p)}, PlanePrescription p K →
      AEMeasurable (fun x : PlanePair p => (kapR x.1, x.2)) K := fun hK =>
    (aemeasurable_kapR hp hK).prodMk measurable_snd.aemeasurable
  refine ⟨?_, fun h => ?_, fun t => recovers_past p hp t⟩
  · have h1 : ∀ {K : Measure (PlanePair p)}, PlanePrescription p K →
        K.map (markless p) = (K.map fun x : PlanePair p => (kapR x.1, x.2)).map (markless p) :=
      fun hK => (AEMeasurable.map_map_of_aemeasurable (g := markless p)
        (measurable_markless p).aemeasurable (hm hK)).symm
    rw [h1 hJ, h1 hJ', hjoint]
  · have h1 : ∀ {K : Measure (PlanePair p)}, (∀ᵐ x ∂K, kapR x.1 = x.1) →
        K.map (fun x : PlanePair p => (kapR x.1, x.2)) = K := fun {K} hK => by
      have e : (fun x : PlanePair p => (kapR x.1, x.2)) =ᵐ[K] id := hK.mono fun x hx => by
        show (kapR x.1, x.2) = x
        rw [hx]
      rw [Measure.map_congr e, Measure.map_id]
    rw [← h1 (kapR_eq hp hJ h), ← h1 hc, hjoint]

end IGBlueprint.Lib.N21_3Fin
