import IGBlueprint.Lib.N28_2RecordGraph
import IGBlueprint.Lib.N6_2Germ
import IGBlueprint.Lib.N4_1Meas
import IGBlueprint.Lib.N1_1LiftCut
import IGBlueprint.Lib.BankTest
import IGBlueprint.Lib.N25_2Harm

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- Cutting a curve at the first exit of a positive-radius cap
preserves every sufficiently early boundary contact. -/
theorem early_through_outerCircle {c : Curve} {r : ℝ} (hr : 0<r) (hc : c.start=pt 0)
    {e : Side} (h : ∀ ε : ℝ,0<ε → ∃ t∈Ioo (0:ℝ) (min 1 ε),c.run t∈e.physicalRay) :
    ∀ ε : ℝ,0<ε → ∃ t∈Ioo (0:ℝ) (min 1 ε),(c.through (outerCircle r)).run t∈e.physicalRay := by
  let E := outerCircle r
  let τ := c.firstTime E
  have hE : IsClosed E := (OnePoint.isOpenMap_coe _ isOpen_ball).isClosed_compl
  have hτ : τ∈unitInterval := ⟨N6_1C.firstTime_nonneg c E,N6_1C.firstTime_le_one c E⟩
  have hτ0 : 0<τ := by
    by_cases hh : ∃ u : unitInterval,c.rep u∈E
    · obtain ⟨u,hu,hm⟩ := N6_1C.exists_first hE c hh
      rw [show τ=(u:ℝ) from hu.symm]
      refine lt_of_le_of_ne u.2.1 fun h0 => ?_
      have hu0 : u=0 := Subtype.ext h0.symm
      rw [hu0,N7_1C.rep_zero,hc] at hm
      exact hm ⟨0,mem_ball_self hr,rfl⟩
    · push_neg at hh
      rw [show τ=1 from N6_1C.firstTime_eq_one hh]
      exact one_pos
  intro ε hε
  obtain ⟨u,hu,hh⟩ := h (τ*min 1 ε) (mul_pos hτ0 (lt_min one_pos hε))
  have hU : u<τ*min 1 ε := hu.2.trans_le (min_le_right _ _)
  let t := u/τ
  have ht0 : 0<t := div_pos hu.1 hτ0
  have ht1 : t<min 1 ε := (div_lt_iff₀ hτ0).2 (by nlinarith only [hU])
  have htI : t∈unitInterval := ⟨ht0.le,ht1.le.trans (min_le_left _ _)⟩
  refine ⟨t,⟨ht0,ht1⟩,?_⟩
  change (c.part 0 τ).run t∈e.physicalRay
  rw [N1_1.part_run c hτ htI,show τ*t=u by dsimp [t]; field_simp]
  exact hh

/-- The exact chordal early-contact theorem 6.2 transfers to the
stopped opening reference of 24.1. It applies on the charged side
at a return with the original below-threshold weight. -/
theorem ae_opening_reference_early {k : ℝ} (hk : flowing k) {o : Opening} {e : Side}
    (hR : 0<o.R) (hw : o.word.ready) (hρ : o.word.cum e 0<avoid k) :
    ∀ᵐ x ∂o.reference k,∀ ε : ℝ,0<ε → ∃ t∈Ioo (0:ℝ) (min 1 ε),x.1.run t∈e.physicalRay := by
  let S := {c : Curve | ∀ ε : ℝ,0<ε → ∃ t∈Ioo (0:ℝ) (min 1 ε),c.run t∈e.physicalRay}
  have hS : MeasurableSet S := N6_2Parts.measurableSet_event e CurveRepMeasurable.measurable_rep
  have hLaw := N4_5ZT.paired_fst hk.1 hw.1
  have hEarly := ae_of_ae_map measurable_fst.aemeasurable (hLaw.symm ▸ N6_2Germ.n6_2_full k o.word e ⟨hk.1,hk.2.le⟩ hw hρ)
  have hGeom := N4_1.ae_paired_geom hk.1 hw.1
  have hCut : ∀ᵐ x ∂paired k o.word,x.1.through (outerCircle o.R)∈S := by
    filter_upwards [hEarly,hGeom] with x hx hy
    exact early_through_outerCircle hR hy.1 hx
  have hClosed : IsClosed (outerCircle o.R) := (OnePoint.isOpenMap_coe _ isOpen_ball).isClosed_compl
  have hCap : hCap (2*o.R)≤hWin := by
    intro z hz
    have h := BankTest.points_hCap (2*o.R)
    exact (h ▸ hz).1
  have hM : Measurable (fun x : Curve × HField =>
      (x.1.through (outerCircle o.R),restrictField (hCap (2*o.R)) x.2)) :=
    ((N6_1C.measurable_through hClosed).comp measurable_fst).prodMk
      ((N25_2.measurable_restrictField hCap).comp measurable_snd)
  exact (ae_map_iff hM.aemeasurable (measurable_fst hS)).2 hCut

end IGBlueprint.Lib.N28_2
