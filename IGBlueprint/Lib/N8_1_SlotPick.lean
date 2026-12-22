import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N8_1_RemRead
import IGBlueprint.Lib.N8_1_LocalChange

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

theorem SlotPick {m : ℕ} {b : Fin m → ℝ} (hm : StrictMono b) {r : ℝ}
    (hr : ∀ j, r ≠ b j) (hp : 0 < r) (hb : ∀ j, 0 < b j) (L : Fin (m+1) → ℝ) :
    ∃ i, Slot8 b i r ∧ (coWall8 b L).val r = L i := by
  obtain ⟨-, -, hfirst, hstep⟩ := coalesceSteps_spec b L hm hb
  set S := Finset.univ.filter fun j => b j < r with hS
  by_cases hne : S.Nonempty
  · set j := S.max' hne with hj
    have hjr : b j < r := (Finset.mem_filter.1 (S.max'_mem hne)).2
    have habove : ∀ k, j < k → r < b k := by
      intro k hk
      refine lt_of_le_of_ne (not_lt.1 fun h => ?_) (hr k)
      have : k ≤ j := S.le_max' k (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      exact absurd this (not_le.2 hk)
    refine ⟨j.succ, ⟨fun k hk => ?_, fun k hk => ?_⟩, ?_⟩
    · have hkj : k ≤ j := by
        rw [Fin.val_succ] at hk
        exact Fin.le_def.2 (by omega)
      exact (hm.monotone hkj).trans_lt hjr
    · rw [Fin.val_succ] at hk
      exact habove k (Fin.lt_def.2 (by omega))
    · exact hstep j r hjr.le habove
  · have hall : ∀ k, r < b k := by
      intro k
      refine lt_of_le_of_ne (not_lt.1 fun h => ?_) (hr k)
      exact hne ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
    refine ⟨0, ⟨fun k hk => ?_, fun k _ => hall k⟩, ?_⟩
    · exact absurd hk (by simp)
    · exact hfirst r hp.le hall

end IGBlueprint.Lib.N8_1StageAlign
