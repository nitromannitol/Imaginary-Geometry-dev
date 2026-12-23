import IGBlueprint.Lib.N40_4FinCts
import IGBlueprint.Lib.N40_4FinGap
import IGBlueprint.Lib.N29_9FinCore
import IGBlueprint.Lib.N51_1FinRec
import IGBlueprint.Lib.N29_8Closed

/-!
# Node 40.4: the two walls and the field of the sector as a sample of two rays

`exists_walls_smp`: a sample of two origin rays; the field of the sector is its grounded field and the walls are its two
grounded rays.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Geo IGBlueprint.Lib.N29_8Fin
open IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N40_3Fin (wl exists_wall of_plaw sigma_facts)
open IGBlueprint.Lib.N40_2Rep (sector_q_lt planeVersion_spec)

variable {p : Seed} {K : ℝ}

theorem ray_turned (hp : p.sector K) (θ : ℝ) : ∀ᵐ h ∂wpField p.r, ∀ m : ℤ,
    originRay p θ (shift h.rep (m * p.r)) = (originRay p θ h.rep).addIndex m := by
  filter_upwards [start_turned hp θ] with h h1 m
  exact congrArg HeldRay.e (h1.2 m)

/-- **The walls as a sample.** -/
theorem exists_walls_smp (hp : p.sector K) (β : ℝ) : ∃ (γ : PlaneField → Fin 2 → Ray) (e : PlaneField → Fin 2 → PlaneRay)
    (j : PlaneField → Fin 2 → ℤ), N29_8Fin.Smp (plaw p) p ![π / 2, β] id γ e j ∧ ∀ᵐ h ∂wpField p.r,
      sectorField p h = gr p id j h.rep ∧ (originRay p (π / 2) (sectorField p h)).sequence = (e h.rep 0).sequence ∧
        (originRay p β (sectorField p h)).sequence = (nu e j h.rep).sequence := by
  have hg := hp.2.2.1
  have hk := sector_q_lt hp
  choose S hS using fun α => exists_wall hg hk α
  have := isProb_plaw hg
  have hγ : Measurable fun h : PlaneField => (![S (π / 2) h, S β h] : Fin 2 → Ray) :=
    measurable_pi_iff.2 fun i => by
      fin_cases i
      · exact (hS (π / 2)).1.meas
      · exact (hS β).1.meas
  have hc : conicPair p (plaw p) ![π / 2, β] id fun h => ![S (π / 2) h, S β h] :=
    ⟨fits_conic hg, inferInstance, ⟨aemeasurable_id, Measure.map_id⟩, fun i => by
      fin_cases i
      · exact (hS (π / 2)).1.sample
      · exact (hS β).1.sample, indep_graph measurable_id hγ⟩
  obtain ⟨e, j, Sm⟩ := N29_8Fin.exists_smp hg hk hc
  refine ⟨_, e, j, Sm, ?_⟩
  filter_upwards [of_plaw hg Sm.nice, of_plaw hg Sm.seq, of_plaw hg Sm.frozen, (hS (π / 2)).2, (hS β).2,
    ray_turned hp (π / 2), ray_turned hp β] with h a2 a3 a1 a4 a5 a6 a7
  have s0 : (originRay p (π / 2) h.rep).sequence = ((e h.rep 0).addIndex (j h.rep 0)).sequence := a4 ▸ a3 0
  have s1 : (originRay p β h.rep).sequence = ((e h.rep 1).addIndex (j h.rep 1)).sequence := a5 ▸ a3 1
  have e0 : sectorField p h = gr p id j h.rep := by
    rw [← a1.2.2]
    show (originRay p (π / 2) h.rep).sequence.groundField p h.rep = (S (π / 2) h.rep).groundField p h.rep
    rw [a4]
  have e1 : gr p id j h.rep = shift h.rep (((-(j h.rep 0) : ℤ) : ℝ) * p.r) := by
    show shift h.rep _ = _
    push_cast; rfl
  refine ⟨e0, ?_, ?_⟩
  · rw [e0, e1, a6, ← PlaneTurn.sequence_addIndex, s0, PlaneTurn.sequence_addIndex, PlaneTurn.addIndex_addIndex]
    rw [show j h.rep 0 + -j h.rep 0 = 0 by ring, N26_1Fin.addIndex_zero]
  · rw [e0, e1, a7, ← PlaneTurn.sequence_addIndex, s1, PlaneTurn.sequence_addIndex, PlaneTurn.addIndex_addIndex]
    rfl

end IGBlueprint.Lib.N40_4Fin
