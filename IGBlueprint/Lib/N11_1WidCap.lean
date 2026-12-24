import IGBlueprint.Lib.N11_1FinCap
import IGBlueprint.Lib.N11_1WidCapEqv
import IGBlueprint.Lib.N11_1WidCapRed

/-! # Node 11.1 for wider gates: `CapDensity`

The laws of the observations in the gates are equivalent (`obs_equiv`), so they differ by a positive finite
density (`exists_pos_density`); this density is also the density of the pairs (`pair_density`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open scoped ENNReal
open IGBlueprint.Lib.N11_1FinDefs hiding CapDensity Finish Row Start Starts Starts.bij Starts.bij'
  Starts.casesOn Starts.cont Starts.gen Starts.map Starts.mk Starts.rec Starts.recOn Starts.wall
  Starts.word Starts.zero exists_lft gp_maps initial joint lf obs pushT slab slab_box
open IGBlueprint.Lib.Wid.N11_1FinDefs

namespace IGBlueprint.Lib.Wid.N11_1FinCap

open IGBlueprint.Lib.N11_1FinCap

variable [Tall]

open IGBlueprint

/-- **The step `CapDensity` of node 11.1.** -/
theorem capDensity : CapDensity := by
  intro k δ B n N _ _ C hC s m h hS
  have hv := hC.2.2.2.1
  have P1 := prob_field (C.A true) k
  have P0 := prob_field (C.A false) k
  have Q1 : IsProbabilityMeasure (((C.A true).d.w.field k).map (obs k (C.A true))) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_obs (hv true)).aemeasurable).2 P1
  have Q0 : IsProbabilityMeasure (((C.A false).d.w.field k).map (obs k (C.A false))) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_obs (hv false)).aemeasurable).2 P0
  have he : Equivalent (((C.A true).d.w.field k).map (obs k (C.A true)))
      (((C.A false).d.w.field k).map (obs k (C.A false))) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have e : ((C.A true).d.w.field k).map (obs k (C.A true)) =
          ((C.A false).d.w.field k).map (obs k (C.A false)) := by
        ext A _
        rcases (Set.subsingleton_of_subsingleton (s := A)).eq_empty_or_singleton with rfl | ⟨a, rfl⟩
        · simp
        · have ha : ({a} : Set (Row 0)) = Set.univ := Set.eq_univ_of_forall fun b => Subsingleton.elim b a
          rw [ha, measure_univ, measure_univ]
      rw [e]
      exact ⟨Measure.AbsolutelyContinuous.rfl, Measure.AbsolutelyContinuous.rfl⟩
    · exact obs_equiv hC h hS hn
  obtain ⟨D, hD, hBD⟩ := exists_pos_density he
  exact ⟨D, hD, pair_density hC h hS hD.1 (fun y => (hD.2 y).2) hBD⟩

end IGBlueprint.Lib.Wid.N11_1FinCap
