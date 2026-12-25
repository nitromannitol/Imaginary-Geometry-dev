import MoT.S15A21A

/-!
# 15.A21, measurability

`aemeasurable_point`: `x ↦ Q_x` is measurable, by scaling from `Q_1`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A21

open MoT.Sk15 MoT.Anc

attribute [-instance] IGBlueprint.curveTopology

variable {γ w x : ℝ}

/-- The image of a fixed law under a jointly measurable family of maps. -/
theorem measurable_map_family {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] (μ : Measure Y) [SFinite μ]
    {f : X → Y → Z} (hf : Measurable fun q : X × Y => f q.1 q.2) : Measurable fun x => μ.map (f x) := by
  have h1 : ∀ x, Measurable (f x) := fun x => hf.comp (measurable_prodMk_left (x := x))
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp_rw [Measure.map_apply (h1 _) hs]
  exact measurable_measure_prodMk_left (hf hs)

/-- `x ↦ Q_x` is measurable. -/
theorem aemeasurable_point (hγ : γ ∈ Ioo 0 2) :
    AEMeasurable (fun x => chordal (γ ^ 2) (pointWord w x)) (volume.restrict (Ioi 0)) := by
  have hk := flowing_sq hγ
  have ho := point_ordered w one_pos
  have : IsProbabilityMeasure (chordal (γ ^ 2) (pointWord w 1)) := StageLaw.isProbabilityMeasure_chordal hk.1 ho
  let r : ℝ → ℝ := fun x => if 0 < x then x else 1
  have hr : Measurable r := Measurable.ite measurableSet_Ioi measurable_id measurable_const
  have hr0 : ∀ x, 0 < r x := fun x => by
    show 0 < if 0 < x then x else 1
    split_ifs with h
    exacts [h, one_pos]
  have hm : Measurable fun q : ℝ × Curve => q.2.map (dilation (r q.1)) :=
    N72_7Fin.Acs.dil_meas measurable_snd (hr.comp measurable_fst) fun q => hr0 q.1
  refine ⟨fun x => (chordal (γ ^ 2) (pointWord w 1)).map fun c => c.map (dilation (r x)),
    measurable_map_family _ (f := fun (x : ℝ) (c : Curve) => c.map (dilation (r x))) hm, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx : 0 < x := hx
    rw [point_wdil, N61_1.chordal_wdil' hk.1 ho hx, show r x = x from ite_eq_left hx]

end MoT.S15A21
