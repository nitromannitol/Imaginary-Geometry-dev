import IGBlueprint.Lib.P6bDefs
import IGBlueprint.Lib.N26_3_ReadIndex
import IGBlueprint.Lib.N27_1Lands

/-!
The stops of a line of a domain other than the plane are compact connected sets from the seed which
increase with the level.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.P6b

open IGBlueprint IGBlueprint.Lib LQGMetric

/-- S3.  The stops of a line of a domain are compact connected sets which increase. -/
theorem exitsStmt : ExitsStmt := by
  intro U hU z γ hE hc hg
  set V := around (U) z with hV
  have e : ∀ n, (Ray.geometry (U) z γ n).finiteTrace =
      (fun w => w + z) '' (γ n).trace (Ray.endTime V γ n) :=
    fun n => (N26_3.move_trace (hg n) z).1
  have hsub : ∀ n, (γ n).trace (Ray.endTime V γ n) ⊆ points V := by
    intro n
    have hgeo := hg n
    have hst := (hc n).1
    refine subset_trans ?_ (hE.1 n).1.2.2.2
    rintro w (rfl | ⟨u, hu, rfl⟩)
    · exact subset_closure (hE.1 n).1.1
    · rcases (Set.mem_Iic.1 hu).lt_or_eq with hlt | rfl
      · exact subset_closure (hst.2.1 u hlt)
      · have hlim : Tendsto (γ n).η (𝓝[<] (Ray.endTime V γ n))
            (𝓝 ((γ n).η (Ray.endTime V γ n))) :=
          (hgeo.2.2.1 _ (Set.mem_Iic.2 le_rfl)).mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)
        exact mem_closure_of_tendsto hlim
          (eventually_nhdsWithin_of_forall fun u hu => hst.2.1 u hu)
  refine ⟨fun n => ?_, ?_⟩
  · rw [e n]
    have hm := N26_3.move_trace (hg n) z
    have hadd : Continuous fun w : ℂ => w + z := continuous_add_const z
    refine ⟨hm.2.1.image hadd, ?_, hm.2.2.image _ hadd.continuousOn,
      0, mem_insert _ _, zero_add z⟩
    rintro _ ⟨u, hu, rfl⟩
    have h1 := hsub n hu
    rw [hV] at h1
    unfold around at h1
    rw [ite_eq_right hU] at h1
    exact interior_subset (s := {w : ℂ | w + z ∈ points (U)}) h1
  · obtain ⟨hmono, hstep⟩ := N27_1.mono_step_of_consistent hE hc
    refine monotone_nat_of_le_succ fun n => ?_
    show (Ray.geometry (U) z γ n).finiteTrace ⊆
      (Ray.geometry (U) z γ (n+1)).finiteTrace
    rw [e n, e (n+1)]
    refine image_mono ?_
    have himg : (γ n).η '' Iic (Ray.endTime V γ n) = (γ (n+1)).η '' Iic (Ray.endTime V γ n) :=
      image_congr fun u hu => (hstep n u hu).symm
    unfold PlaneRay.trace
    rw [himg]
    exact insert_subset_insert (image_mono (Iic_subset_Iic.2 (hmono n.le_succ)))

end IGBlueprint.Lib.P6b
