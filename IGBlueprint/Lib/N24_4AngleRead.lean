import IGBlueprint.Lib.N24_5J
import IGBlueprint.Lib.N21_2

/-! A continuous driver is read from its phase path and its initial real lift. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
namespace IGBlueprint.Lib.N24_4

theorem driver_read {Ω : Type} [MeasurableSpace Ω] (U : Ω → C(ℝ,ℝ))
    (h0 : Measurable fun x => U x 0)
    (hu : ∀ t : ℝ, Measurable fun x => cis (U x t)) : Measurable U := by
  let encode (u : C(ℝ,ℝ)) : ℝ × C(ℝ,ℂ) :=
    (u 0,⟨fun t => cis (u t),N21_2.continuous_cis.comp u.continuous⟩)
  have hm : Measurable encode := by
    refine (ContinuousMap.measurable_eval 0).prodMk (ContinuousMap.measurable_iff_eval.2 ?_)
    exact fun t => N21_2.continuous_cis.measurable.comp (ContinuousMap.measurable_eval t)
  have hi : Function.Injective encode := by
    intro u v h
    have he := N24_5.eq_of_cis_comp u.continuous v.continuous
      (fun t => congrArg (fun x : ℝ × C(ℝ,ℂ) => x.2 t) h) (congrArg Prod.fst h)
    exact ContinuousMap.ext (congrFun he)
  exact (hm.measurableEmbedding hi).measurable_comp_iff.mp
    (h0.prodMk (ContinuousMap.measurable_iff_eval.2 hu))

end IGBlueprint.Lib.N24_4
