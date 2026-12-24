import IGBlueprint.Lib.N72_8FinRidJnt
import IGBlueprint.Lib.N72_8FinRidAsm
import IGBlueprint.Lib.N72_6FinWlk
import IGBlueprint.Lib.N42_1FinWorks

/-!
# Node 72.8: `RideStep`

`rideStep`: **almost surely a walk with any plan rides on one strand near each time at which it is over the open half-plane**, after the first turns. `ridOfSeen`: the
statement `RidOfSeen` of `N72_8FinRidDefs`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Rid

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N62_8Fin (Sample Rigid)
open IGBlueprint.Lib.N72_6Fin (stg)

variable {k : ℝ} {b : Steps} {u : BoundaryPlan} {h : HField} {C : Set Sample}

/-- **One good walk** rides at all its times over the half-plane after the first turns. -/
theorem good_ride (hk : flowing k) (hu : u.valid) (hC : Rigid k C) (P : Path k b u h) (hS : ∀ n, RodeAt k C u (Outward.atStage k b u h n)) : h ∈ Goi.rideWalk C k b u := by
  intro hR n hn θ hθ c hc hcC v hv hH
  set R := (Outward.result k b u h).state.past with hRd
  have hend := ended_bound hk hu.2.2 P
  have hres := result_eq hk hu.2.2 P
  set N := bound b u with hN
  have hRN : (stg k b u h N).state.past = R := hRd ▸ (congrArg (fun a : Outward => a.state.past) hres).symm
  obtain ⟨n₀, h1, h2⟩ := N72_6Fin.first_end (n := n) hk hu P
  have hc0 : (stg k b u h n₀).state.past = R.part 0 c := by rw [h1]; exact hcC.symm
  have hlate : ∀ m, N ≤ m → (stg k b u h m).state.past = R.part 0 1 := fun m hm => by
    rw [show stg k b u h m = stg k b u h N from atStage_ended hm hend, hRN, N1_1.part_zero_one]
  have W : Run k C b u h R n₀ N θ := by
    refine ⟨hk, hC, P, hS, hR, hlate, fun m i hm hd hi => hθ i ?_⟩
    have hidx : n ≤ (stg k b u h m).index := by
      rcases h2 with h2 | h2
      · exact absurd (by rw [show stg k b u h m = stg k b u h n₀ from atStage_ended hm (Or.inl h2)]; exact Or.inl h2) hd
      · rw [List.length_take, min_eq_left hn.le] at h2
        exact h2.trans (N72_6Fin.index_mono hm)
    refine List.mem_of_getElem? (i := (stg k b u h m).index - n) ?_
    rw [List.getElem?_drop, Nat.add_sub_cancel' hidx]; exact hi
  exact W.rides_all hc hc0 (max n₀ N) (le_max_left _ _) 1 ⟨zero_le_one, le_rfl⟩ (hlate _ (le_max_right _ _)) v ⟨hv.1, hv.2.le⟩ hv.2 hH

/-- **`RideStep`.** -/
theorem rideStep : Goi.RideStep := by
  intro K hK C hC hR _ b u hb hu ha
  have hk := N47_2Fin.dual_flowing hK
  filter_upwards [ae_path hk hb hu ha, ae_rode hk hb hu ha hC] with h h1 h2
  exact good_ride hk hu hR h1 h2

end IGBlueprint.Lib.N72_8Fin.Rid

namespace IGBlueprint.Lib.N72_8Fin

/-- **`RidOfSeen`**, without a hypothesis. -/
theorem ridOfSeen : RidOfSeen := ridOfSeen_of Rid.rideStep

end IGBlueprint.Lib.N72_8Fin
